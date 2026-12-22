#!/usr/bin/env python3
"""
Created with Claude Opus 5.5
bsky_best_time.py - Find the best time to post on Bluesky, using the activity of
all of an account's followers.

How it works
  1. Pages through every follower of the account (app.bsky.graph.getFollowers).
  2. For each follower, pulls their recent activity timestamps:
       - posts, replies and reposts from the public AppView (getAuthorFeed)
       - optionally (--likes) their likes, read straight from their own PDS
         (com.atproto.repo.listRecords). Likes capture "lurkers" who read but
         rarely post, at the cost of ~2 extra requests per follower.
  3. Bins each follower's activity into day-of-week x time-of-day slots in your
     time zone. By default every active follower carries equal weight, so a few
     heavy posters cannot dominate the result.
  4. Scores each slot by follower activity in that slot plus the following
     hours (decaying), since a post keeps collecting engagement after it's
     published, and reports the top slots.
 
Everything is public data; no login is needed. Results are cached in SQLite,
so an interrupted run resumes where it left off and reruns within
--cache-hours skip refetching.
 
Requirements: Python 3.9+, httpx  (pip install httpx)
 
Examples
  python bsky_best_time.py someone.bsky.social
  python bsky_best_time.py someone.bsky.social --likes --days 28 --tz America/New_York
  python bsky_best_time.py someone.bsky.social --bin-minutes 30 --html report.html
"""
from __future__ import annotations
 
import argparse
import asyncio
import csv
import html
import json
import math
import os
import random
import re
import sqlite3
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from urllib.parse import urlparse
from zoneinfo import ZoneInfo
 
import httpx
 
DEFAULT_APPVIEW = "https://public.api.bsky.app"
DEFAULT_PLC = "https://plc.directory"
DAYS = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]
USER_AGENT = "bsky-best-time/1.0 (+follower activity analysis)"
 
 
# --------------------------------------------------------------------------- #
# Helpers
# --------------------------------------------------------------------------- #
_FRAC_RE = re.compile(r"\.(\d+)")
 
 
def parse_ts(value) -> float | None:
    """Parse an atproto datetime string into a unix timestamp (UTC)."""
    if not isinstance(value, str) or not value:
        return None
    s = value.strip().replace("Z", "+00:00").replace("z", "+00:00")
    # Python < 3.11 only accepts up to 6 fractional digits.
    s = _FRAC_RE.sub(lambda m: "." + m.group(1)[:6].ljust(6, "0"), s, count=1)
    try:
        dt = datetime.fromisoformat(s)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.timestamp()
 
 
def log(msg: str) -> None:
    print(msg, file=sys.stderr, flush=True)
 
 
def fmt_time(minutes: int) -> str:
    h, m = divmod(minutes, 60)
    suffix = "AM" if h < 12 else "PM"
    h12 = h % 12 or 12
    return f"{h12}:{m:02d} {suffix}"
 
 
class XrpcError(Exception):
    def __init__(self, status: int, error: str):
        super().__init__(f"{status} {error}")
        self.status = status
        self.error = error
 
 
class RateLimiter:
    """Spaces requests evenly; can be paused when the server returns 429."""
 
    def __init__(self, per_second: float):
        self.interval = 1.0 / per_second
        self.next_slot = 0.0
        self.lock = asyncio.Lock()
 
    async def wait(self) -> None:
        async with self.lock:
            now = time.monotonic()
            slot = max(now, self.next_slot)
            self.next_slot = slot + self.interval
        if slot > now:
            await asyncio.sleep(slot - now)
 
    def pause(self, seconds: float) -> None:
        self.next_slot = max(self.next_slot, time.monotonic() + seconds)
 
 
# --------------------------------------------------------------------------- #
# Cache
# --------------------------------------------------------------------------- #
class Cache:
    def __init__(self, path: str):
        self.db = sqlite3.connect(path)
        self.db.executescript(
            """
            CREATE TABLE IF NOT EXISTS activity (
                did TEXT, source TEXT, fetched_at REAL, lookback_days INTEGER,
                status TEXT, events TEXT, PRIMARY KEY (did, source));
            CREATE TABLE IF NOT EXISTS pds (
                did TEXT PRIMARY KEY, endpoint TEXT, fetched_at REAL);
            """
        )
        self.pending = 0
 
    def get_activity(self, did, source, max_age_s, lookback_days):
        row = self.db.execute(
            "SELECT fetched_at, lookback_days, status, events FROM activity "
            "WHERE did=? AND source=?",
            (did, source),
        ).fetchone()
        if not row:
            return None
        fetched_at, lb, status, events = row
        if time.time() - fetched_at > max_age_s or lb < lookback_days:
            return None
        return status, [tuple(e) for e in json.loads(events)]
 
    def put_activity(self, did, source, lookback_days, status, events):
        self.db.execute(
            "INSERT OR REPLACE INTO activity VALUES (?,?,?,?,?,?)",
            (did, source, time.time(), lookback_days, status, json.dumps(events)),
        )
        self._maybe_commit()
 
    def get_pds(self, did, max_age_s):
        row = self.db.execute(
            "SELECT endpoint, fetched_at FROM pds WHERE did=?", (did,)
        ).fetchone()
        if row and time.time() - row[1] <= max_age_s:
            return row[0]
        return None
 
    def put_pds(self, did, endpoint):
        self.db.execute(
            "INSERT OR REPLACE INTO pds VALUES (?,?,?)", (did, endpoint, time.time())
        )
        self._maybe_commit()
 
    def _maybe_commit(self):
        self.pending += 1
        if self.pending >= 50:
            self.commit()
 
    def commit(self):
        self.db.commit()
        self.pending = 0
 
    def close(self):
        self.commit()
        self.db.close()
 
 
# --------------------------------------------------------------------------- #
# API client
# --------------------------------------------------------------------------- #
class Api:
    def __init__(self, http: httpx.AsyncClient, args):
        self.http = http
        self.appview = args.appview.rstrip("/")
        self.plc = args.plc.rstrip("/")
        self.appview_limiter = RateLimiter(args.rate)
        self.plc_limiter = RateLimiter(args.plc_rate)
        self.host_rate = args.pds_rate
        self.host_limiters: dict[str, RateLimiter] = {}
        self.retries = 6
 
    def host_limiter(self, url: str) -> RateLimiter:
        host = urlparse(url).netloc
        if host not in self.host_limiters:
            self.host_limiters[host] = RateLimiter(self.host_rate)
        return self.host_limiters[host]
 
    @staticmethod
    def _retry_wait(resp: httpx.Response, attempt: int) -> float:
        ra = resp.headers.get("retry-after")
        if ra and ra.isdigit():
            return min(float(ra), 330)
        reset = resp.headers.get("ratelimit-reset")
        if reset and reset.isdigit():
            return min(max(float(reset) - time.time(), 1.0), 330)
        return min(2 ** attempt * 5, 300)
 
    async def get_json(self, url: str, params: dict | None, limiter: RateLimiter):
        for attempt in range(self.retries):
            await limiter.wait()
            try:
                resp = await self.http.get(url, params=params)
            except httpx.TransportError:
                await asyncio.sleep(2 ** attempt + random.random())
                continue
            if resp.status_code == 200:
                return resp.json()
            if resp.status_code == 429:
                wait = self._retry_wait(resp, attempt)
                log(f"  rate limited by {urlparse(url).netloc}; pausing {wait:.0f}s")
                limiter.pause(wait)
                continue
            if resp.status_code >= 500:
                await asyncio.sleep(2 ** attempt + random.random())
                continue
            try:
                err = resp.json().get("error") or f"HTTP{resp.status_code}"
            except Exception:
                err = f"HTTP{resp.status_code}"
            raise XrpcError(resp.status_code, err)
        raise XrpcError(0, "RetriesExhausted")
 
    async def xrpc_appview(self, method: str, params: dict):
        return await self.get_json(
            f"{self.appview}/xrpc/{method}", params, self.appview_limiter
        )
 
    # --- followers -------------------------------------------------------- #
    async def get_followers(self, actor: str, limit: int | None):
        followers, seen, cursor, pages = [], set(), None, 0
        while True:
            params = {"actor": actor, "limit": 100}
            if cursor:
                params["cursor"] = cursor
            data = await self.xrpc_appview("app.bsky.graph.getFollowers", params)
            for f in data.get("followers", []):
                if f["did"] not in seen:
                    seen.add(f["did"])
                    followers.append({"did": f["did"], "handle": f.get("handle")})
            pages += 1
            if pages % 10 == 0:
                log(f"  followers fetched: {len(followers):,}")
            # Keep going while there is a new cursor: a page can come back short or even
            # empty (hidden/suspended accounts are filtered out) without being the last.
            new_cursor = data.get("cursor")
            if not new_cursor or new_cursor == cursor:
                break
            cursor = new_cursor
            if limit and len(followers) >= limit:
                break
        return followers[:limit] if limit else followers
 
    # --- posts / replies / reposts ------------------------------------------ #
    async def fetch_feed_events(self, did: str, cutoff: float, max_pages: int):
        events, cursor, now = [], None, time.time()
        for _ in range(max_pages):
            params = {"actor": did, "limit": 100, "filter": "posts_with_replies"}
            if cursor:
                params["cursor"] = cursor
            data = await self.xrpc_appview("app.bsky.feed.getAuthorFeed", params)
            feed = data.get("feed", [])
            oldest = None
            for item in feed:
                post = item.get("post", {})
                reason = item.get("reason") or {}
                rtype = reason.get("$type", "")
                if rtype.endswith("#reasonRepost"):
                    sort_ts = parse_ts(reason.get("indexedAt"))
                    ev = None
                    if reason.get("by", {}).get("did") == did and sort_ts:
                        ev = (sort_ts, "repost")
                elif reason:  # pins or other reasons: not new activity
                    continue
                else:
                    sort_ts = parse_ts(post.get("indexedAt"))
                    ev = None
                    if post.get("author", {}).get("did") == did:
                        rec = post.get("record", {})
                        created = parse_ts(rec.get("createdAt"))
                        # Skip backdated / imported posts (createdAt far from indexedAt).
                        if created and (sort_ts is None or abs(created - sort_ts) < 86400):
                            ev = (created, "reply" if rec.get("reply") else "post")
                if sort_ts is not None:
                    oldest = sort_ts if oldest is None else min(oldest, sort_ts)
                if ev and cutoff <= ev[0] <= now + 300:
                    events.append(ev)
            cursor = data.get("cursor")
            if not cursor or not feed or (oldest is not None and oldest < cutoff):
                break
        return events
 
    # --- likes (from the follower's own PDS) -------------------------------- #
    async def resolve_pds(self, did: str, cache: Cache, max_age_s: float) -> str:
        cached = cache.get_pds(did, max_age_s)
        if cached:
            return cached
        if did.startswith("did:plc:"):
            doc = await self.get_json(f"{self.plc}/{did}", None, self.plc_limiter)
        elif did.startswith("did:web:"):
            host = did[len("did:web:"):].replace("%3A", ":")
            url = f"https://{host}/.well-known/did.json"
            doc = await self.get_json(url, None, self.host_limiter(url))
        else:
            raise XrpcError(0, "UnsupportedDidMethod")
        for svc in doc.get("service", []) or []:
            if svc.get("id") in ("#atproto_pds", f"{did}#atproto_pds"):
                endpoint = str(svc.get("serviceEndpoint", "")).rstrip("/")
                if endpoint.startswith("https://") or endpoint.startswith("http://"):
                    cache.put_pds(did, endpoint)
                    return endpoint
        raise XrpcError(0, "NoPdsInDidDoc")
 
    async def fetch_like_events(self, did, cutoff, max_pages, cache, max_age_s):
        pds = await self.resolve_pds(did, cache, max_age_s)
        url = f"{pds}/xrpc/com.atproto.repo.listRecords"
        limiter = self.host_limiter(url)
        events, cursor, now = [], None, time.time()
        for _ in range(max_pages):
            params = {"repo": did, "collection": "app.bsky.feed.like", "limit": 100}
            if cursor:
                params["cursor"] = cursor
            data = await self.get_json(url, params, limiter)
            records = data.get("records", [])
            oldest = None
            for rec in records:
                ts = parse_ts((rec.get("value") or {}).get("createdAt"))
                if ts is None or ts > now + 300:
                    continue
                oldest = ts if oldest is None else min(oldest, ts)
                if ts >= cutoff:
                    events.append((ts, "like"))
            cursor = data.get("cursor")
            if not cursor or not records or (oldest is not None and oldest < cutoff):
                break
        return events
 
 
# --------------------------------------------------------------------------- #
# Collection
# --------------------------------------------------------------------------- #
async def collect(api: Api, cache: Cache, followers, args):
    cutoff = time.time() - args.days * 86400
    max_age = args.cache_hours * 3600 if not args.refresh else -1
    sources = ["feed"] + (["likes"] if args.likes else [])
 
    results: dict[str, list] = {f["did"]: [] for f in followers}
    statuses: Counter = Counter()
    jobs = []
    for f in followers:
        for src in sources:
            hit = cache.get_activity(f["did"], src, max_age, args.days)
            if hit:
                status, events = hit
                statuses[(src, status)] += 1
                results[f["did"]].extend(events)
            else:
                jobs.append((f["did"], src))
 
    total = len(jobs)
    cached = len(followers) * len(sources) - total
    log(f"Cached: {cached:,}   To fetch: {total:,}")
    if total:
        feed_jobs = sum(1 for _, s in jobs if s == "feed")
        log(f"Feed fetches alone need at least ~{feed_jobs / args.rate / 60:.0f} min at "
            f"{args.rate:g} req/s. Results are cached as they arrive; "
            "safe to interrupt and rerun.")
 
    queue: asyncio.Queue = asyncio.Queue()
    for j in jobs:
        queue.put_nowait(j)
    done = 0
    start = time.monotonic()
 
    async def worker():
        nonlocal done
        while True:
            try:
                did, src = queue.get_nowait()
            except asyncio.QueueEmpty:
                return
            try:
                if src == "feed":
                    events = await api.fetch_feed_events(did, cutoff, args.max_pages)
                else:
                    events = await api.fetch_like_events(
                        did, cutoff, args.max_like_pages, cache, args.cache_hours * 3600
                    )
                status = "ok"
            except XrpcError as e:
                events, status = [], e.error
            except Exception as e:  # malformed responses etc.
                events, status = [], type(e).__name__
            if status != "RetriesExhausted":
                cache.put_activity(did, src, args.days, status, events)
            statuses[(src, status)] += 1
            results[did].extend(events)
            done += 1
 
    async def progress():
        while done < total:
            await asyncio.sleep(5)
            el = time.monotonic() - start
            rate = done / el if el else 0
            eta = (total - done) / rate / 60 if rate else float("nan")
            log(f"  progress: {done:,}/{total:,}  ({rate:.1f}/s, ETA {eta:.0f} min)")
 
    prog = asyncio.create_task(progress())
    try:
        await asyncio.gather(*(worker() for _ in range(args.concurrency)))
    finally:
        prog.cancel()
        cache.commit()
    return results, statuses
 
 
# --------------------------------------------------------------------------- #
# Analysis
# --------------------------------------------------------------------------- #
def aggregate(results, tz, bin_minutes, cutoff, min_events, normalize):
    bins_per_day = 1440 // bin_minutes
    nbins = 7 * bins_per_day
    share = [0.0] * nbins   # follower-weighted activity
    reach = [0] * nbins     # distinct followers active in slot
    raw = [0] * nbins       # raw event counts
    active = 0
    for events in results.values():
        counts: Counter = Counter()
        for ts, _kind in events:
            if ts < cutoff:
                continue
            dt = datetime.fromtimestamp(ts, tz)
            counts[dt.weekday() * bins_per_day + (dt.hour * 60 + dt.minute) // bin_minutes] += 1
        n = sum(counts.values())
        if n < min_events:
            continue
        active += 1
        for b, c in counts.items():
            share[b] += c / n if normalize else c
            reach[b] += 1
            raw[b] += c
    return share, reach, raw, active
 
 
def score_slots(share, bin_minutes, horizon_hours, half_life_hours):
    """Score = activity in the slot plus the following hours, exponentially decayed."""
    n = len(share)
    steps = max(1, math.ceil(horizon_hours * 60 / bin_minutes))
    weights = [0.5 ** ((k * bin_minutes / 60) / half_life_hours) for k in range(steps)]
    scores = [sum(w * share[(i + k) % n] for k, w in enumerate(weights)) for i in range(n)]
    top = max(scores) or 1.0
    return [100 * s / top for s in scores]
 
 
def slot_label(i, bin_minutes):
    bpd = 1440 // bin_minutes
    day, b = divmod(i, bpd)
    return DAYS[day], fmt_time(b * bin_minutes)
 
 
def hourly(values, bin_minutes):
    per_hour = 60 // bin_minutes
    return [sum(values[i:i + per_hour]) for i in range(0, len(values), per_hour)]
 
 
def print_report(share, reach, raw, scores, active, args, statuses, n_followers):
    out = sys.stdout
    total_share = sum(share) or 1.0
    print(f"\nAccount: {args.actor}   Time zone: {args.tz}   Lookback: {args.days} days", file=out)
    print(f"Followers checked: {n_followers:,}   Active in window "
          f"(>= {args.min_events} events): {active:,}   "
          f"No activity in window: {n_followers - active:,}", file=out)
    if not args.likes:
        print("  (Only posts, replies and reposts were counted. Add --likes to also count "
              "followers who only like posts.)", file=out)
    problems = Counter()
    for (src, st), c in statuses.items():
        if st != "ok":
            problems[f"{src}:{st}"] += c
    if problems:
        print("Unavailable: " + ", ".join(f"{k} x{v:,}" for k, v in problems.most_common()), file=out)
 
    order = sorted(range(len(scores)), key=lambda i: scores[i], reverse=True)
    print(f"\nTop {args.top} times to post (score includes the next {args.horizon:g}h of activity):",
          file=out)
    print(f"  {'#':>2}  {'Day':<10} {'Time':>8}  {'Score':>5}  {'Activity':>8}  {'Followers':>9}",
          file=out)
    for rank, i in enumerate(order[: args.top], 1):
        day, t = slot_label(i, args.bin_minutes)
        print(f"  {rank:>2}  {day:<10} {t:>8}  {scores[i]:5.1f}  "
              f"{100 * share[i] / total_share:7.2f}%  {reach[i]:9,}", file=out)
 
    print("\nBest time each day:", file=out)
    bpd = 1440 // args.bin_minutes
    for d in range(7):
        seg = scores[d * bpd:(d + 1) * bpd]
        b = max(range(bpd), key=lambda k: seg[k])
        print(f"  {DAYS[d]:<10} {fmt_time(b * args.bin_minutes):>8}  (score {seg[b]:.1f})", file=out)
 
    # Hourly heatmap of follower activity, in the same 5-step palette as the HTML report
    hs = hourly(share, args.bin_minutes)
    ranked = sorted(hs)
    cap = ranked[int(0.95 * (len(ranked) - 1))] or max(hs) or 1.0
    levels = [min(4, int(v / cap * 4.999)) for v in hs]
    color = out.isatty() and not os.environ.get("NO_COLOR")
    rgb = [tuple(int(c[k:k + 2], 16) for k in (1, 3, 5)) for c in HEAT]
 
    def cell(lvl):
        if color:
            r, g, b = rgb[lvl]
            return f"\x1b[48;2;{r};{g};{b}m  \x1b[0m "
        return " .:+#"[lvl] * 2 + " "
 
    print("\nWeekly follower activity (hour of day):", file=out)
    print("      " + "".join(f"{h:<3}" for h in range(24)), file=out)
    for d in range(7):
        print(f"  {DAYS[d][:3]} " + "".join(cell(levels[d * 24 + h]) for h in range(24)), file=out)
    print("  Low " + "".join(cell(k) for k in range(5)) + "High", file=out)
 
 
def write_csv(path, share, reach, raw, scores, bin_minutes):
    total = sum(share) or 1.0
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["day", "start_time", "activity_share_pct", "active_followers",
                    "raw_events", "score"])
        for i in range(len(share)):
            day, t = slot_label(i, bin_minutes)
            w.writerow([day, t, round(100 * share[i] / total, 4), reach[i], raw[i],
                        round(scores[i], 2)])
 
 
BAR_BLUE = "#4f8ff0"
BAR_BEST = "#1f6fe0"
HEAT = ["#edf3fd", "#d5e5fb", "#b2d0f8", "#8ab8f4", "#5f9ef0"]  # low -> high
 
 
def _nice_step(x: float) -> float:
    """Round a raw tick step up to 1, 2, 2.5 or 5 x 10^n."""
    if x <= 0:
        return 1.0
    exp = 10 ** math.floor(math.log10(x))
    for m in (1, 2, 2.5, 5, 10):
        if m * exp >= x:
            return m * exp
    return 10 * exp
 
 
def _fmt_pct(v: float) -> str:
    return f"{v:g}%" if abs(v - round(v, 2)) < 1e-9 else f"{v:.2f}%"
 
 
def _bar_chart_svg(values_pct, best_hour) -> str:
    """Hourly bar chart (0-23) as inline SVG, values in percent."""
    W, H = 860, 360
    left, right, top, bottom = 48, 8, 12, 36
    pw, ph = W - left - right, H - top - bottom
    step = _nice_step(max(values_pct) * 1.05 / 4)
    ymax = step * 4
    parts = [f'<svg viewBox="0 0 {W} {H}" class="bars" role="img" '
             f'aria-label="Follower activity by hour of day">']
    for k in range(5):
        v = round(step * k, 6)
        y = top + ph - ph * k / 4
        parts.append(f'<line x1="{left}" x2="{W - right}" y1="{y:.1f}" y2="{y:.1f}" class="grid"/>')
        parts.append(f'<text x="{left - 10}" y="{y + 4:.1f}" class="ytick">{_fmt_pct(v)}</text>')
    slot = pw / 24
    bw = slot * 0.74
    for h, v in enumerate(values_pct):
        bh = ph * v / ymax
        x = left + h * slot + (slot - bw) / 2
        y = top + ph - bh
        fill = BAR_BEST if h == best_hour else BAR_BLUE
        r = min(5, bh / 2)
        # rectangle with rounded top corners only
        d = (f"M{x:.1f},{top + ph:.1f} V{y + r:.1f} Q{x:.1f},{y:.1f} {x + r:.1f},{y:.1f} "
             f"H{x + bw - r:.1f} Q{x + bw:.1f},{y:.1f} {x + bw:.1f},{y + r:.1f} V{top + ph:.1f} Z")
        parts.append(f'<path d="{d}" fill="{fill}"><title>{fmt_time(h * 60)}: '
                     f'{v:.2f}% of activity</title></path>')
        parts.append(f'<text x="{left + h * slot + slot / 2:.1f}" y="{H - 12}" '
                     f'class="xtick">{h}</text>')
    parts.append("</svg>")
    return "".join(parts)
 
 
def write_html(path, share, reach, raw, scores, args, active, profile, n_followers, statuses):
    bin_m = args.bin_minutes
    total = sum(share) or 1.0
    tz = html.escape(args.tz)
 
    # Hourly aggregates (always shown by hour, whatever the slot size)
    hs = hourly(share, bin_m)                      # 168 values
    hourly_pct = [100 * v / total for v in hs]
    daily_pct = [sum(hourly_pct[d * 24 + h] for d in range(7)) for h in range(24)]
    hscores = score_slots(hs, 60, args.horizon, args.half_life)
    best_hour = max(range(24), key=lambda h: daily_pct[h])
 
    order = sorted(range(len(scores)), key=lambda i: scores[i], reverse=True)[: args.top]
    bpd = 1440 // bin_m
    top_cells = {(i // bpd) * 24 + ((i % bpd) * bin_m) // 60 for i in order}
 
    # Heatmap
    # Colour against the 95th percentile so one spike can't wash out the rest
    ranked = sorted(hourly_pct)
    mx = ranked[int(0.95 * (len(ranked) - 1))] or max(hourly_pct) or 1.0
    head = "".join(f"<div class='hl'>{h}</div>" for h in range(24))
    rows = []
    for d in range(7):
        cells = []
        for h in range(24):
            i = d * 24 + h
            v = hourly_pct[i]
            lvl = min(4, int(v / mx * 4.999))
            cls = "cell top" if i in top_cells else "cell"
            cells.append(f"<div class='{cls}' style='background:{HEAT[lvl]}' "
                         f"title='{DAYS[d]} {fmt_time(h * 60)}: {v:.2f}% of activity, "
                         f"score {hscores[i]:.0f}'></div>")
        rows.append(f"<div class='dl'>{DAYS[d][:3]}</div>{''.join(cells)}")
    legend = "".join(f"<span class='sw' style='background:{c}'></span>" for c in HEAT)
 
    # Best times list
    best_items = []
    for rank, i in enumerate(order, 1):
        day, t = slot_label(i, bin_m)
        best_items.append(
            f"<li><span class='rank'>{rank}</span><span class='when'>{day} "
            f"<b>{t}</b></span><span class='meter'><span style='width:{scores[i]:.0f}%'></span>"
            f"</span><span class='sc'>{scores[i]:.0f}</span></li>")
    per_day = []
    for d in range(7):
        seg = scores[d * bpd:(d + 1) * bpd]
        b = max(range(bpd), key=lambda k: seg[k])
        per_day.append(f"<div class='pd'><div class='pdd'>{DAYS[d][:3]}</div>"
                       f"<div class='pdt'>{fmt_time(b * bin_m)}</div></div>")
 
    handle = html.escape(profile.get("handle") or args.actor)
    sources = "posts, replies, reposts" + (" and likes" if args.likes else "")
    meta = (f"{n_followers:,} followers checked &middot; {active:,} active &middot; "
            f"{sources} from the last {args.days} days &middot; {tz}")
 
    doc = f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Best time to post: @{handle}</title>
<style>
:root{{--bg:#f8fafc;--card:#fff;--line:#e5e7eb;--ink:#111827;--muted:#6b7280;--blue:#4f8ff0}}
*{{box-sizing:border-box}}
body{{margin:0;background:var(--bg);color:var(--ink);
  font-family:Inter,ui-sans-serif,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}}
.wrap{{max-width:910px;margin:0 auto;padding:32px 20px 48px}}
h1{{font-size:20px;margin:0 0 4px}}
.meta{{color:var(--muted);font-size:14px;margin:0 0 20px}}
.card{{background:var(--card);border:1px solid var(--line);border-radius:14px;
  box-shadow:0 1px 3px rgba(0,0,0,.06);padding:28px;margin-bottom:24px}}
.card h2{{font-size:17px;margin:0 0 4px}}
.card .desc{{color:var(--muted);margin:0 0 22px;font-size:14px}}
.foot{{text-align:right;color:var(--muted);font-size:13px;margin-top:10px}}
.bars{{width:100%;height:auto;display:block}}
.bars .grid{{stroke:#eceef1;stroke-width:1}}
.bars .ytick{{fill:var(--muted);font-size:13px;text-anchor:end}}
.bars .xtick{{fill:var(--muted);font-size:13px;text-anchor:middle}}
.heat{{display:grid;grid-template-columns:44px repeat(24,1fr);gap:5px;align-items:center}}
.heat .dl{{font-size:14px;color:#374151}}
.heat .hl{{font-size:13px;color:var(--muted);text-align:center;padding-top:6px}}
.cell{{height:26px;border-radius:6px}}
.cell.top{{box-shadow:inset 0 0 0 2px #f08c3c}}
.legend{{display:flex;justify-content:space-between;align-items:center;margin-top:22px;
  color:var(--muted);font-size:14px}}
.legend .scale{{display:flex;align-items:center;gap:6px}}
.sw{{width:18px;height:18px;border-radius:5px;display:inline-block}}
.topkey{{display:inline-block;width:14px;height:14px;border-radius:4px;
  box-shadow:inset 0 0 0 2px #f08c3c;vertical-align:-2px;margin-right:4px}}
ol.best{{list-style:none;margin:0;padding:0}}
ol.best li{{display:grid;grid-template-columns:28px 210px 1fr 36px;align-items:center;gap:12px;
  padding:9px 0;border-bottom:1px solid #f1f2f4;font-size:15px}}
ol.best li:last-child{{border-bottom:0}}
.rank{{color:var(--muted);font-variant-numeric:tabular-nums}}
.meter{{height:8px;background:#eef2f7;border-radius:99px;overflow:hidden}}
.meter span{{display:block;height:100%;background:var(--blue);border-radius:99px}}
.sc{{text-align:right;color:var(--muted);font-variant-numeric:tabular-nums}}
.perday{{display:grid;grid-template-columns:repeat(7,1fr);gap:10px;margin-top:22px}}
.pd{{background:#f5f8fe;border-radius:10px;padding:10px 6px;text-align:center}}
.pdd{{font-size:13px;color:var(--muted)}} .pdt{{font-weight:600;font-size:15px;margin-top:2px}}
@media (max-width:640px){{.heat{{gap:2px}} .cell{{height:16px;border-radius:3px}}
  .heat .hl{{font-size:9px}} ol.best li{{grid-template-columns:24px 1fr 60px 30px}}
  .perday{{grid-template-columns:repeat(4,1fr)}}}}
</style></head>
<body><div class="wrap">
<h1>@{handle}: best times to post</h1>
<p class="meta">{meta}</p>
 
<div class="card">
  <h2>Weekly Follower Activity</h2>
  <p class="desc">Activity patterns across the week</p>
  <div class="heat"><div></div>{head}{''.join(rows)}</div>
  <div class="legend">
    <div class="scale">Low {legend} High
      <span style="margin-left:18px"><span class="topkey"></span>Top {args.top} slot</span></div>
    <div>Times are in {tz} timezone.</div>
  </div>
</div>
 
<div class="card">
  <h2>Best Times to Post</h2>
  <p class="desc">Ranked by follower activity in the slot and the {args.horizon:g} hours after it</p>
  <ol class="best">{''.join(best_items)}</ol>
  <div class="perday">{''.join(per_day)}</div>
  <div class="foot">Best slot for each day. Times are in {tz} timezone.</div>
</div>
 
<div class="card">
  <h2>Daily Follower Activity</h2>
  <p class="desc">Follower activity levels throughout the day</p>
  {_bar_chart_svg(daily_pct, best_hour)}
  <div class="foot">Times are in {tz} timezone.</div>
</div>
</div></body></html>"""
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(doc)
 
 
# --------------------------------------------------------------------------- #
# Main
# --------------------------------------------------------------------------- #
def parse_args(argv=None):
    p = argparse.ArgumentParser(
        description="Find the best time to post on Bluesky from ALL followers' activity.")
    p.add_argument("actor", help="Handle or DID of the account, e.g. alice.bsky.social")
    p.add_argument("--tz", default="America/New_York", help="IANA time zone for results")
    p.add_argument("--days", type=int, default=30, help="Lookback window in days (default 30)")
    p.add_argument("--likes", action="store_true",
                   help="Also count likes (read from each follower's PDS); slower, catches lurkers")
    p.add_argument("--bin-minutes", type=int, default=60, choices=[15, 30, 60],
                   help="Slot size (default 60)")
    p.add_argument("--horizon", type=float, default=2.0,
                   help="Hours after posting that count toward a slot's score (default 2)")
    p.add_argument("--half-life", type=float, default=1.0,
                   help="Half-life in hours for the horizon weighting (default 1)")
    p.add_argument("--min-events", type=int, default=1,
                   help="Minimum events in the window for a follower to count (default 1)")
    p.add_argument("--raw", action="store_true",
                   help="Weight by raw event counts instead of one vote per follower")
    p.add_argument("--top", type=int, default=10, help="How many top slots to list")
    p.add_argument("--max-followers", type=int, default=None, help="Cap followers (for testing)")
    p.add_argument("--max-pages", type=int, default=5,
                   help="Max author-feed pages (100 items each) per follower (default 5)")
    p.add_argument("--max-like-pages", type=int, default=5,
                   help="Max like pages (100 likes each) per follower (default 5)")
    p.add_argument("--rate", type=float, default=8.0,
                   help="AppView requests per second (default 8; documented limit ~10/s)")
    p.add_argument("--plc-rate", type=float, default=5.0, help="plc.directory requests/sec")
    p.add_argument("--pds-rate", type=float, default=8.0, help="Requests/sec per PDS host")
    p.add_argument("--concurrency", type=int, default=16, help="Parallel workers")
    p.add_argument("--cache", default="bsky_best_time_cache.sqlite", help="SQLite cache path")
    p.add_argument("--cache-hours", type=float, default=24, help="Reuse cached data this fresh")
    p.add_argument("--refresh", action="store_true", help="Ignore the cache and refetch")
    p.add_argument("--csv", default="best_times.csv", help="CSV output path ('' to skip)")
    p.add_argument("--html", default="best_times.html", help="HTML heatmap path ('' to skip)")
    p.add_argument("--appview", default=DEFAULT_APPVIEW, help=argparse.SUPPRESS)
    p.add_argument("--plc", default=DEFAULT_PLC, help=argparse.SUPPRESS)
    args = p.parse_args(argv)
    ZoneInfo(args.tz)  # validate early
    return args
 
 
async def main_async(args):
    tz = ZoneInfo(args.tz)
    limits = httpx.Limits(max_connections=args.concurrency * 2,
                          max_keepalive_connections=args.concurrency)
    async with httpx.AsyncClient(timeout=30, limits=limits,
                                 headers={"User-Agent": USER_AGENT},
                                 follow_redirects=True) as http:
        api = Api(http, args)
        try:
            profile = await api.xrpc_appview("app.bsky.actor.getProfile", {"actor": args.actor})
        except XrpcError as e:
            log(f"Could not load profile for {args.actor}: {e}")
            return 1
        log(f"{profile.get('handle')} has {profile.get('followersCount', 0):,} followers. "
            "Fetching follower list...")
        followers = await api.get_followers(profile["did"], args.max_followers)
        listed = profile.get("followersCount", 0)
        log(f"  follower list complete: {len(followers):,} returned "
            f"(profile shows {listed:,})")
        if not args.max_followers and len(followers) < listed:
            log("  A gap usually means accounts Bluesky leaves out of follower lists "
                "(deleted, deactivated or suspended).")
 
        cache = Cache(args.cache)
        try:
            results, statuses = await collect(api, cache, followers, args)
        finally:
            cache.close()
 
    cutoff = time.time() - args.days * 86400
    share, reach, raw, active = aggregate(results, tz, args.bin_minutes, cutoff,
                                          args.min_events, not args.raw)
    if active == 0:
        log("No follower activity found in the window.")
        return 1
    scores = score_slots(share, args.bin_minutes, args.horizon, args.half_life)
    print_report(share, reach, raw, scores, active, args, statuses, len(followers))
    if args.csv:
        write_csv(args.csv, share, reach, raw, scores, args.bin_minutes)
        log(f"\nWrote {args.csv}")
    if args.html:
        write_html(args.html, share, reach, raw, scores, args, active, profile,
                   len(followers), statuses)
        log(f"Wrote {args.html}")
    return 0
 
 
def main():
    args = parse_args()
    try:
        sys.exit(asyncio.run(main_async(args)))
    except KeyboardInterrupt:
        log("\nInterrupted. Progress is cached; rerun the same command to resume.")
        sys.exit(130)
 
 
if __name__ == "__main__":
    main()
 
