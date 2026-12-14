#!/usr/bin/env python3
"""
Norway Indian Cinema Box-Office & Advance-Booking Tracker
(+ GitHub private-repo sync, + null-gross estimation, + precision-tier merge)

Sources:
  • Filmweb GraphQL (315+ cinemas, schedule)
  • ODEON Kino live seatstatussummary + NOK pricing (GitHub proxy pool)
  • NFkino live /reserve_seats + NOK pricing (GitHub proxy pool)
  • Filmgrail live seatmap + NOK pricing
  • DX/eBillett live seatmap JSON + NOK pricing (verifyCategoryCount fallback)

GH sync (optional):
  Env: GH_TOKEN, GH_REPO, GH_BRANCH (default main)
  Explicit --output disables sync.
  Exit codes: 0 ok · 1 no data · 2 push failed · 3 auth pre-check failed
"""

from __future__ import annotations
import argparse, base64, concurrent.futures, csv, datetime as dt, json, os, re, select, shutil, socket, socketserver, ssl, sys, tempfile, threading, time, urllib.parse
from dataclasses import asdict, dataclass
from http.server import BaseHTTPRequestHandler
from pathlib import Path
from typing import Any, Optional
from zoneinfo import ZoneInfo

import requests, urllib3
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
try: from curl_cffi import requests as cffi_requests  # type: ignore
except ImportError: cffi_requests = None
try: import cloudscraper  # type: ignore
except ImportError: cloudscraper = None

USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
FILMWEB_GQL = "https://movieinfoqs.filmweb.no/graphql"
AVG_NORWAY_TICKET_NOK = 155.0
OSLO_TZ = ZoneInfo("Europe/Oslo")

# ─── GH sync + behavior config ─────────────────────────────────────────
GH_TOKEN_ENV = "GH_TOKEN"; GH_REPO_ENV = "GH_REPO"; GH_BRANCH_ENV = "GH_BRANCH"; GH_DEFAULT_BRANCH = "main"
MODE_LABEL = os.environ.get("MODE_LABEL", "advance").strip() or "advance"
ENABLE_ADVANCE_SEED = os.environ.get("ENABLE_ADVANCE_SEED", "true").lower() in ("1", "true", "yes")
ESTIMATED_ATP_NOK = float(os.environ.get("ESTIMATED_ATP_NOK", str(AVG_NORWAY_TICKET_NOK)))

INDIAN_LANGUAGES = {"hindi","tamil","tamili","telugu","malayalam","malajalam","punjabi","panjabi","pandžabi","pundžabi","kannada","bengali","marathi","gujarati","urdu","bhojpuri","odia","assamese","hi","ta","te","ml","pa","kn"}
KNOWN_INDIAN_TITLES = ["eetha","dhurandhar","drishyam","maatrubhumi","manmadhan","ramayana","awarapan","parasakthi","bhoot bhangla","border 2","mirzapur","hanuman ansh","operation mole","cocktail 2","welcome to the jungle","bethlehem kudumba unit","o romeo","toxic","carry on jatta","dhamaal 4","raja shivaji","aadu 3","rab da radio","jailer 2","jana nayagan","chhaava","coolie","saiyaara","kantara","empuraan","sitaare zameen par","thudarum","housefull 5","sikandar","thug life","good bad ugly","vidaamuyarchi","game changer","mardaani 3","peddi","sardar 2","udta teer","athiradi","pallichattambi"]

_PRECISION_RANK = {"schedule_only": 0, "capacity_only": 1, "live_sales_count": 2, "live_seatmap": 2, "sold_out": 2}


def is_indian_movie(title="", original_title="", nationalities=None, languages=None, countries_str=""):
    nats = [n.lower().strip() for n in (nationalities or [])]
    langs = [l.lower().strip() for l in (languages or [])]
    combo = f"{title or ''} {original_title or ''}".lower()
    c_tokens = [c.strip() for c in re.split(r"[\s/,;]+", (countries_str or "").lower()) if c.strip()]
    if any(n in ("india","in") for n in nats): return True
    if any(c in ("india","in") for c in c_tokens):
        if c_tokens and c_tokens[0] in ("india","in"): return True
        if any(l in INDIAN_LANGUAGES for l in langs): return True
    if any(l in INDIAN_LANGUAGES for l in langs): return True
    if any(kw in combo for kw in KNOWN_INDIAN_TITLES): return True
    return False


@dataclass
class ShowtimeRecord:
    date: str; time_local: str; country: str; currency: str; chain: str
    theater_name: str; city: str; screen_name: str; movie_id: str; movie_title: str
    languages: list[str]; nationalities: list[str]; is_indian: bool
    telemetry_status: str; telemetry_note: str
    total_seats: Optional[int]; available_seats: Optional[int]; sold_seats: Optional[int]
    occupancy_pct: Optional[float]; ticket_price: Optional[float]; gross_local: Optional[float]
    ticket_url: str; show_start: str


def _derive_status(ts: str, occ: Optional[float], avail: Optional[int]) -> str:
    if ts == "sold_out": return "sold_out"
    if ts in ("live_seatmap", "live_sales_count"):
        if avail == 0: return "sold_out"
        if occ is not None and occ >= 75: return "almost_full"
        return "available"
    return "scheduled"


def _record_to_dict(rec: ShowtimeRecord) -> dict[str, Any]:
    return {
        "chain": rec.chain, "movie_title": rec.movie_title,
        "language": rec.languages[0] if rec.languages else "OV",
        "languages": rec.languages, "cinema": rec.theater_name, "city": rec.city,
        "date": rec.date, "start_time": rec.time_local, "end_time": "",
        "screen": rec.screen_name, "data_precision": rec.telemetry_status,
        "retrieval_method": rec.telemetry_note,
        "total_seats": rec.total_seats, "tickets_sold": rec.sold_seats, "reserved_seats": None,
        "available_seats": rec.available_seats, "occupancy_pct": rec.occupancy_pct,
        "gross_local": rec.gross_local, "avg_ticket_price_local": rec.ticket_price,
        "ticket_price_range": None,
        "status": _derive_status(rec.telemetry_status, rec.occupancy_pct, rec.available_seats),
        "booking_url": rec.ticket_url, "movie_id": rec.movie_id, "is_indian": rec.is_indian,
    }


def _norm_title_key(title: str) -> str:
    cleaned = re.sub(r"\((?:ov|nl|hindi|tamil|telugu|malayalam|punjabi|marathi|kannada|bengali|gujarati|2d|3d|imax|4dx|nordic|sub|dub)[^)]*\)", "", title.lower(), flags=re.I)
    return re.sub(r"[^a-z0-9]+", " ", cleaned).strip()


# ─── HTTP + Proxy pool (unchanged from original) ─────────────────────────
SESSION = requests.Session()
SESSION.headers.update({"User-Agent": USER_AGENT})


def make_session():
    s = requests.Session(); s.headers.update({"User-Agent": USER_AGENT}); return s


GITHUB_PROXY_JSON_SOURCES = [
    "https://cdn.jsdelivr.net/gh/proxifly/free-proxy-list@main/proxies/countries/NO/data.json",
    "https://cdn.jsdelivr.net/gh/proxifly/free-proxy-list@main/proxies/countries/SE/data.json",
    "https://cdn.jsdelivr.net/gh/proxifly/free-proxy-list@main/proxies/countries/DE/data.json",
]
GITHUB_PROXY_TXT_FALLBACKS = [
    "https://raw.githubusercontent.com/proxifly/free-proxy-list/main/proxies/countries/NO/data.txt",
    "https://raw.githubusercontent.com/proxifly/free-proxy-list/main/proxies/countries/SE/data.txt",
    "https://raw.githubusercontent.com/proxifly/free-proxy-list/main/proxies/countries/DE/data.txt",
]
LANE_PROBES = {
    "odeon": {"url": "https://mobile.odeonkino.no/api/service-api/show/stripped/no/1/1?Channel=App", "check": lambda st, b: st == 200 and '"items"' in b},
    "nfkino": {"url": "https://www.nfkino.no/", "check": lambda st, b: st == 200 and "nfkino" in b},
}

_PROXY_LOCK = threading.Lock()
_RAW_CANDIDATES_CACHE: Optional[tuple[float, list[str]]] = None
_LANE_PROXY_CACHE: dict[str, tuple[float, list[str]]] = {}


def _http_via_proxy(url, proxy_url, method="GET", headers=None, data=None, json_body=None, timeout=8):
    proxies = {"http": proxy_url, "https": proxy_url}
    if cffi_requests is not None:
        if method == "POST": r = cffi_requests.post(url, impersonate="chrome", proxies=proxies, headers=headers, data=data, json=json_body, verify=False, timeout=timeout)
        else: r = cffi_requests.get(url, impersonate="chrome", proxies=proxies, headers=headers, verify=False, timeout=timeout)
        return r.status_code, str(r.url), r.text
    if method == "POST": r = SESSION.post(url, proxies=proxies, headers=headers, data=data, json=json_body, verify=False, timeout=timeout)
    else: r = SESSION.get(url, proxies=proxies, headers=headers, verify=False, timeout=timeout)
    return r.status_code, str(r.url), r.text


def get_github_proxy_candidates():
    global _RAW_CANDIDATES_CACHE
    with _PROXY_LOCK:
        if _RAW_CANDIDATES_CACHE and time.time() < _RAW_CANDIDATES_CACHE[0]:
            return list(_RAW_CANDIDATES_CACHE[1])
    ordered, seen = [], set()
    def add(p):
        c = (p or "").strip()
        if c and c not in seen: seen.add(c); ordered.append(c)
    env_p = os.environ.get("NORDIC_PROXY_URL", "").strip()
    if env_p: add(env_p)
    def fetch_bucket(u):
        try:
            r = SESSION.get(u, timeout=6)
            if not r.ok: return []
            items = r.json()
            http_first = [x["proxy"] for x in items if str(x.get("proxy", "")).startswith(("https://", "http://"))]
            socks_list = [x["proxy"] for x in items if str(x.get("proxy", "")).startswith("socks5://")]
            return http_first + socks_list
        except Exception: return []
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        buckets = list(pool.map(fetch_bucket, GITHUB_PROXY_JSON_SOURCES))
    max_len = max((len(b) for b in buckets), default=0)
    for i in range(max_len):
        for bucket in buckets:
            if i < len(bucket): add(bucket[i])
    if len(ordered) < 5:
        for u in GITHUB_PROXY_TXT_FALLBACKS:
            try:
                r = SESSION.get(u, timeout=6)
                if r.ok:
                    for line in r.text.splitlines():
                        if line.startswith(("https://", "http://", "socks5://")): add(line)
            except Exception: continue
    with _PROXY_LOCK: _RAW_CANDIDATES_CACHE = (time.time() + 900, ordered)
    return ordered


def get_lane_proxies(lane):
    with _PROXY_LOCK:
        hit = _LANE_PROXY_CACHE.get(lane)
        if hit and time.time() < hit[0] and hit[1]: return list(hit[1])
    candidates = get_github_proxy_candidates()[:32]
    probe = LANE_PROBES[lane]
    def test_one(px):
        try:
            st, _, body = _http_via_proxy(probe["url"], px, timeout=5)
            return px if probe["check"](st, body) else None
        except Exception: return None
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        healthy = [p for p in pool.map(test_one, candidates) if p]
    ttl = 720 if healthy else 60
    with _PROXY_LOCK: _LANE_PROXY_CACHE[lane] = (time.time() + ttl, healthy)
    return healthy


def demote_lane_proxy(lane, bad_proxy):
    with _PROXY_LOCK:
        hit = _LANE_PROXY_CACHE.get(lane)
        if hit: _LANE_PROXY_CACHE[lane] = (hit[0], [p for p in hit[1] if p != bad_proxy])


def fetch_via_lane(lane, url, method="GET", headers=None, data=None, json_body=None, timeout=9):
    proxies = get_lane_proxies(lane)
    if not proxies: raise RuntimeError(f"No live GitHub {lane} proxy reachable")
    last_exc = None
    for px in proxies[:3]:
        try:
            st, _, text = _http_via_proxy(url, px, method=method, headers=headers, data=data, json_body=json_body, timeout=timeout)
            if st == 407 or (st == 403 and "Attention Required" in text):
                demote_lane_proxy(lane, px); last_exc = RuntimeError(f"Proxy {px} HTTP {st}"); continue
            return st, px, text
        except Exception as exc:
            if any(k in str(exc).lower() for k in ("proxy","connect","timeout","407")): demote_lane_proxy(lane, px)
            last_exc = exc
    raise last_exc or RuntimeError(f"All {lane} proxies failed")


# ─── Norway data fetchers (same as original) ────────────────────────────
def filmweb_query(query, variables=None):
    resp = SESSION.post(FILMWEB_GQL, json={"query": query, "variables": variables or {}},
                        headers={"Content-Type": "application/json", "Accept": "application/json"}, timeout=15)
    resp.raise_for_status()
    payload = resp.json()
    if payload.get("errors") and not payload.get("data"):
        raise RuntimeError(payload["errors"][0].get("message", "GraphQL error"))
    return payload.get("data") or {}


def is_filmgrail_url(url):
    if not url or "/showtime/" not in url: return False
    if "odeonkino.no" in url or "nfkino.no" in url or "checkout.ebillett.no" in url: return False
    return True


def probe_filmgrail_show(ticket_url):
    out = {"status": "schedule_only", "note": "Filmgrail ticket categories unavailable", "total_seats": None, "available_seats": None, "sold_seats": None, "occupancy_pct": None, "ticket_price": None}
    try:
        parsed = urllib.parse.urlparse(ticket_url); origin = f"{parsed.scheme}://{parsed.netloc}"
        with make_session() as fg_sess:
            r = fg_sess.get(ticket_url, timeout=8)
            if not r.ok: out["note"] = f"Filmgrail HTTP {r.status_code}"; return out
            tickets_block = None
            for m in re.finditer(r'decodeURIComponent\("([^"]+)"\)', r.text):
                try:
                    decoded = urllib.parse.unquote(m.group(1))
                    if '"_blockName":"TicketsCategories"' in decoded: tickets_block = json.loads(decoded); break
                except Exception: continue
            if not tickets_block or not tickets_block.get("tickets"): return out
            tickets = tickets_block["tickets"]
            adult = next((t for t in tickets if re.search(r"voksen|ordinær|standard|adult", t.get("title", ""), re.I)), tickets[0])
            base_price = float(adult["price"]) if isinstance(adult.get("price"), (int, float)) else None
            out["ticket_price"] = base_price
            set_res = fg_sess.post(f"{origin}/api/ExecuteApiMethod?blockName=TicketsCategories&methodName=setTickets",
                                   json={"blockData": tickets_block, "methodData": [[adult], []]}, headers={"Origin": origin, "Referer": ticket_url}, timeout=8)
            if not set_res.ok: out["note"] = f"Filmgrail pricing fetched ({base_price} NOK) · seat map closed"; return out
            set_json = set_res.json(); tx_id = set_json.get("transactionId"); next_step = set_json.get("nextStep", "")
            try:
                if "seatmap" in next_step:
                    seat_res = fg_sess.get(f"{origin}{next_step}", timeout=8)
                    if seat_res.ok:
                        for m in re.finditer(r'decodeURIComponent\("([^"]+)"\)', seat_res.text):
                            try:
                                decoded = urllib.parse.unquote(m.group(1))
                                if '"_blockName":"Seatmap"' in decoded:
                                    seat_obj = json.loads(decoded)
                                    raw_list = seat_obj.get("seats", {}).get("seatmap", [])
                                    real = [s for s in raw_list if s.get("type") != "empty" and s.get("state") != "empty"]
                                    avail = sum(1 for s in real if s.get("state") == "available")
                                    total = len(real); sold = max(0, total - avail)
                                    occ = round((sold / total) * 100.0, 1) if total > 0 else None
                                    out.update({"status": "sold_out" if (total > 0 and avail == 0) else "live_seatmap",
                                                "note": "Live seat-map JSON via Filmgrail checkout probe",
                                                "total_seats": total, "available_seats": avail, "sold_seats": sold, "occupancy_pct": occ})
                                    return out
                            except Exception: continue
            finally:
                if tx_id:
                    try: fg_sess.post(f"{origin}/api/ExecuteApiMethod?blockName=TicketsCategories&methodName=cancel", json={"blockData": tickets_block, "methodData": [tx_id]}, timeout=5)
                    except Exception: pass
    except Exception as exc: out["note"] = f"Filmgrail fallback: {exc}"
    return out


def tally_ebillett_seatplan(seatplan):
    total = avail = sold = 0
    for row in seatplan:
        for raw in (row.get("seats") or "").split(":"):
            sd = raw.split(",")
            if not sd[0]: continue
            try: t = int(sd[0])
            except ValueError: continue
            if t in (4, 5): continue
            total += 1
            if t == 3: sold += 1
            elif t in (1, 2, 10, 11, 20, 21): avail += 1
    return total, avail, sold


def probe_ebillett_show(ticket_url):
    out = {"status": "schedule_only", "note": "eBillett probe fallback", "total_seats": None, "available_seats": None, "sold_seats": None, "occupancy_pct": None, "ticket_price": None}
    m = re.search(r"checkout\.ebillett\.no/(\d+)/events/(\d+)", ticket_url)
    if not m: return out
    partner_id, event_id = m.group(1), m.group(2)
    try:
        with make_session() as eb_sess:
            r = eb_sess.get(ticket_url, timeout=8)
            if not r.ok: out["note"] = f"eBillett HTTP {r.status_code}"; return out
            categories = []
            for cm in re.finditer(r'this\.categories\.set\((\d+),\s*\{[^}]*?navn:\s*"([^"]+)"[^}]*?pris:\s*"([^"]*)"', r.text):
                cat_id, name, pris_str = cm.group(1), cm.group(2), cm.group(3)
                try:
                    pv = float(pris_str.replace(",", "."))
                    if pv > 0: categories.append((cat_id, name, pv))
                except ValueError: pass
            if categories:
                adult = next((c for c in categories if re.search(r"voksen|ordinær|adult", c[1], re.I)), categories[0])
                out["ticket_price"] = adult[2]; first_cat_id = categories[0][0]
            else: first_cat_id = "1"
            frs_m = re.search(r'name="frs_id"\s+value="([^"]+)"', r.text)
            movie_m = re.search(r'name="movie_id"\s+value="([^"]+)"', r.text)
            cinema_m = re.search(r'name="cinema_id"\s+value="([^"]+)"', r.text)
            if frs_m and movie_m and cinema_m:
                try:
                    setup_res = eb_sess.post(f"https://checkout.ebillett.no/{partner_id}/events/{event_id}/purchase/setup",
                                             data={"action": "continue", "frs_id": frs_m.group(1), "arrnr": event_id, "p_id": partner_id,
                                                   "movie_id": movie_m.group(1), "cinema_id": cinema_m.group(1), "return_url": "",
                                                   "sb_receipt_id": "", "campaign_id": "", "categories[0]": first_cat_id, "antall[0]": "1", "events[0]": event_id},
                                             headers={"Origin": "https://checkout.ebillett.no", "Referer": ticket_url}, timeout=8)
                    if setup_res.ok:
                        route_m = re.search(r'seatmapRoute\s*=\s*"([^"]+)"', setup_res.text)
                        if route_m:
                            seatmap_route = route_m.group(1)
                            ebr_id = seatmap_route.split("/")[-2] if len(seatmap_route.split("/")) >= 2 else ""
                            try:
                                sm_res = eb_sess.get(f"https://checkout.ebillett.no{seatmap_route}", params={"a": "select", "e": ebr_id, "c": "0"}, timeout=7)
                                if sm_res.ok:
                                    sm_json = sm_res.json()
                                    if sm_json.get("type") == "seatmap" and sm_json.get("seatplan"):
                                        total, avail, sold = tally_ebillett_seatplan(sm_json["seatplan"])
                                        if total > 0:
                                            out.update({"status": "sold_out" if avail == 0 else "live_seatmap", "note": "Live seat-map JSON via DX/eBillett seating engine",
                                                        "total_seats": total, "available_seats": avail, "sold_seats": sold, "occupancy_pct": round((sold / total) * 100.0, 1)})
                                            return out
                                    elif sm_json.get("type") == "sections" and sm_json.get("sections"):
                                        total = avail = sold = 0
                                        for sec in sm_json["sections"][:4]:
                                            sec_id = sec.get("id")
                                            if not sec_id: continue
                                            sec_res = eb_sess.get(f"https://checkout.ebillett.no{seatmap_route}", params={"a": "select", "e": ebr_id, "c": sec_id}, timeout=6)
                                            if sec_res.ok:
                                                sec_json = sec_res.json()
                                                if sec_json.get("seatplan"):
                                                    t, a, s = tally_ebillett_seatplan(sec_json["seatplan"]); total += t; avail += a; sold += s
                                        if total > 0:
                                            out.update({"status": "sold_out" if avail == 0 else "live_seatmap", "note": "Live multi-section seat-map JSON via DX/eBillett",
                                                        "total_seats": total, "available_seats": avail, "sold_seats": sold, "occupancy_pct": round((sold / total) * 100.0, 1)})
                                            return out
                            finally:
                                try: eb_sess.get(f"https://checkout.ebillett.no{seatmap_route}", params={"a": "abort", "e": ebr_id, "c": "0"}, timeout=4)
                                except Exception: pass
                except Exception: pass
            verify_url = f"https://checkout.ebillett.no/{partner_id}/api/v1/events/{event_id}/verifyCategoryCount/{first_cat_id}"
            vr = eb_sess.get(verify_url, timeout=6)
            if vr.ok:
                vj = vr.json()
                if vj.get("status") == "OK" and isinstance(vj.get("solgt"), int):
                    out["status"] = "live_sales_count"
                    out["sold_seats"] = int(vj["solgt"]) + int(vj.get("reservert") or 0)
                    out["note"] = "Live tickets-sold count via eBillett verifyCategoryCount (unnumbered/direct)"
                    return out
            out["note"] = "eBillett pricing loaded · sales counter unavailable"
    except Exception as exc: out["note"] = f"eBillett error: {exc}"
    return out


def fetch_odeon_details_and_batch(show_ids, detail_ids):
    summary_by_id, detail_by_id = {}, {}
    if not show_ids: return summary_by_id, detail_by_id
    batches = [show_ids[i:i+40] for i in range(0, len(show_ids), 40)]
    def fetch_batch(batch):
        try:
            st, _, text = fetch_via_lane("odeon", "https://mobile.odeonkino.no/api/service-api/show/seatstatussummary/Sys99-NO/no",
                                         method="POST", headers={"Content-Type": "application/json", "Accept": "application/json"},
                                         json_body={"showIds": batch}, timeout=9)
            if st == 200:
                for item in json.loads(text):
                    sid = item.get("showId")
                    if not sid: continue
                    status_obj = item.get("status") or {}
                    free = item.get("freeSeatsCount")
                    if not isinstance(free, int): free = status_obj.get("Free") if isinstance(status_obj.get("Free"), int) else None
                    sold = status_obj.get("Sold") if isinstance(status_obj.get("Sold"), int) else None
                    summary_by_id[sid] = {"sold": sold, "free": free}
        except Exception: pass
    def fetch_detail(sid):
        try:
            st, _, text = fetch_via_lane("odeon", f"https://mobile.odeonkino.no/api/service-api/show/Sys99-NO/{sid}/no", headers={"Accept": "application/json"}, timeout=8)
            if st == 200:
                j = json.loads(text)
                cats = [{"name": c["displayName"], "price": float(c["price"])} for c in (j.get("customerTypes") or []) if isinstance(c.get("price"), (int, float)) and c["price"] > 0 and c.get("displayName")]
                base = j.get("lowestPrice")
                if not isinstance(base, (int, float)) or base <= 0: base = j.get("movieVersionPrice")
                if not isinstance(base, (int, float)) or base <= 0: base = cats[0]["price"] if cats else None
                seat_count = (j.get("screen") or {}).get("seatCount")
                detail_by_id[sid] = {"seat_count": int(seat_count) if isinstance(seat_count, int) else None, "price": float(base) if isinstance(base, (int, float)) else None}
        except Exception: pass
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        futs = [pool.submit(fetch_batch, b) for b in batches] + [pool.submit(fetch_detail, sid) for sid in detail_ids]
        concurrent.futures.wait(futs)
    return summary_by_id, detail_by_id


def probe_nfkino_show(ticket_url):
    out = {"status": "schedule_only", "note": "NFkino booking closed or past showtime", "total_seats": None, "available_seats": None, "sold_seats": None, "occupancy_pct": None, "ticket_price": None}
    order_id = None; seat_page_url = None
    try:
        _, final_url, _ = fetch_via_lane("nfkino", ticket_url, timeout=9)
        om = re.search(r"/order/([0-9a-f-]+)/", final_url, re.I)
        if not om: return out
        order_id = om.group(1); seat_page_url = final_url
        st, _, text = fetch_via_lane("nfkino", f"https://www.nfkino.no/order/{order_id}/reserve_seats",
                                     headers={"Accept": "application/json", "X-Requested-With": "XMLHttpRequest", "Referer": final_url}, timeout=9)
        if st != 200: out["note"] = f"NFkino seat-map HTTP {st}"; return out
        j = json.loads(text); seats_html = j.get("seats_selector") or ""; tickets_html = j.get("tickets_selector") or ""
        free_count = sold_count = 0
        for m in re.finditer(r'class="([^"]*seating-row-seat[^"]*)"', seats_html):
            cls = m.group(1)
            if "empty-space" in cls or "original-status-special" in cls: continue
            if re.search(r"\bsold\b", cls): sold_count += 1
            elif re.search(r"\bfree\b", cls): free_count += 1
        cats = []
        for tm in re.finditer(r'<div class="type">\s*([^<]+?)\s*</div>[\s\S]{0,160}?<div class="price-range">\s*([\d,.]+)\s*kr', tickets_html, re.I):
            try:
                p = float(tm.group(2).replace(",", "."))
                if p > 0: cats.append((tm.group(1).strip(), p))
            except ValueError: pass
        if cats:
            std = next((c for c in cats if re.search(r"standard|ordinær|voksen|adult", c[0], re.I)), cats[0])
            out["ticket_price"] = std[1]
        total = free_count + sold_count
        if total > 0:
            out.update({"status": "sold_out" if free_count == 0 else "live_seatmap",
                        "note": "Live seat-map JSON via NFkino /reserve_seats (GitHub proxy)",
                        "total_seats": total, "available_seats": free_count, "sold_seats": sold_count,
                        "occupancy_pct": round((sold_count / total) * 100.0, 1)})
        else: out["note"] = "NFkino pricing loaded · unnumbered or closed seating"
    except Exception as exc: out["note"] = f"NFkino seat-map fallback: {exc}"
    finally:
        if order_id:
            try:
                headers = {"X-Requested-With": "XMLHttpRequest"}
                if seat_page_url: headers["Referer"] = seat_page_url
                fetch_via_lane("nfkino", f"https://www.nfkino.no/order/{order_id}/abandon", method="POST", headers=headers, timeout=5)
            except Exception: pass
    return out


def fetch_norway_shows(date, scope, movie_filter):
    data = filmweb_query(
        """query ($date: String) {
             movieQuery { getCurrentMovies(removePastShows: false) { mainVersionId title titleOriginal nationalities languages premiere }
                          getUpcomingMovies(includeIndependent: true) { mainVersionId title titleOriginal nationalities languages premiere } }
             showQuery { getShows(date: $date, removePastShows: false) { id movieMainVersionId movieVersionId movieTitle location firmName theaterName screenName showStart ticketSaleUrl } }
           }""",
        {"date": date})
    movies_all = (data.get("movieQuery", {}).get("getCurrentMovies") or []) + (data.get("movieQuery", {}).get("getUpcomingMovies") or [])
    by_id = {m["mainVersionId"]: m for m in movies_all if m.get("mainVersionId")}
    by_title = {m["title"].lower(): m for m in movies_all if m.get("title")}
    raw_shows = data.get("showQuery", {}).get("getShows") or []
    matched = []
    for s in raw_shows:
        meta = by_id.get(s.get("movieMainVersionId")) or by_title.get((s.get("movieTitle") or "").lower(), {})
        indian = is_indian_movie(title=s.get("movieTitle", ""), original_title=meta.get("titleOriginal", ""), nationalities=meta.get("nationalities"), languages=meta.get("languages"))
        if scope == "indian" and not indian: continue
        if movie_filter and movie_filter.lower() not in (s.get("movieTitle") or "").lower(): continue
        matched.append((s, meta, indian))
    fg = [it for it in matched if is_filmgrail_url(it[0].get("ticketSaleUrl") or "")]
    eb = [it for it in matched if "checkout.ebillett.no" in (it[0].get("ticketSaleUrl") or "")]
    od = [it for it in matched if "odeonkino.no" in (it[0].get("ticketSaleUrl") or "")]
    nf = [it for it in matched if "nfkino.no" in (it[0].get("ticketSaleUrl") or "")]
    other = [it for it in matched if not is_filmgrail_url(it[0].get("ticketSaleUrl") or "") and not any(k in (it[0].get("ticketSaleUrl") or "") for k in ("checkout.ebillett.no","odeonkino.no","nfkino.no"))]
    to_process = fg + eb + od + nf + other if scope == "indian" else fg[:8] + eb[:8] + od[:12] + nf[:8] + other[:10]
    odeon_ids_all = [sid for sid in [(it[0].get("ticketSaleUrl") or "").split("/")[-1] for it in to_process if "odeonkino.no" in (it[0].get("ticketSaleUrl") or "")] if sid]
    od_summary, od_detail = fetch_odeon_details_and_batch(odeon_ids_all, odeon_ids_all if scope == "indian" else odeon_ids_all[:12])
    def process_one(item):
        s, meta, indian = item; url = s.get("ticketSaleUrl") or ""
        status = "schedule_only"; note = "Showtime verified via Filmweb GraphQL"
        total_seats = available_seats = sold_seats = occupancy_pct = ticket_price = None
        if is_filmgrail_url(url):
            fg_r = probe_filmgrail_show(url)
            status, note, total_seats, available_seats, sold_seats, occupancy_pct, ticket_price = fg_r["status"], fg_r["note"], fg_r["total_seats"], fg_r["available_seats"], fg_r["sold_seats"], fg_r["occupancy_pct"], fg_r["ticket_price"]
        elif "checkout.ebillett.no" in url:
            eb_r = probe_ebillett_show(url)
            status, note, total_seats, available_seats, sold_seats, occupancy_pct, ticket_price = eb_r["status"], eb_r["note"], eb_r["total_seats"], eb_r["available_seats"], eb_r["sold_seats"], eb_r["occupancy_pct"], eb_r["ticket_price"]
        elif "odeonkino.no" in url:
            sid = url.split("/")[-1]; sm = od_summary.get(sid); dt_i = od_detail.get(sid) or {}
            ticket_price = dt_i.get("price")
            if sm:
                free = sm.get("free"); cap = dt_i.get("seat_count")
                sold = sm.get("sold") if sm.get("sold") is not None else (max(0, cap - free) if (cap is not None and free is not None) else None)
                total = cap if cap is not None else ((sold + free) if (sold is not None and free is not None) else None)
                if total is not None and sold is not None and free is not None:
                    total_seats, available_seats, sold_seats = total, free, sold
                    occupancy_pct = round((sold / total) * 100.0, 1) if total > 0 else None
                    status = "sold_out" if free == 0 else "live_seatmap"
                    note = "Live seat counts & NOK pricing via ODEON Service API (GitHub proxy)"
                elif free is not None:
                    available_seats = free; note = "Live free seats via ODEON Service API · auditorium detail pending"
            else: note = "Schedule verified via Filmweb · ODEON Service API proxy busy"
        elif "nfkino.no" in url:
            nf_r = probe_nfkino_show(url)
            status, note, total_seats, available_seats, sold_seats, occupancy_pct, ticket_price = nf_r["status"], nf_r["note"], nf_r["total_seats"], nf_r["available_seats"], nf_r["sold_seats"], nf_r["occupancy_pct"], nf_r["ticket_price"]
        gross = round(sold_seats * ticket_price, 2) if (sold_seats is not None and ticket_price is not None) else None
        firm = s.get("firmName") or ""
        chain = "ODEON Kino" if firm.startswith("ODEON") else ("NFkino" if firm.startswith("NFKino") else firm)
        return ShowtimeRecord(date=date, time_local=(s.get("showStart") or "")[11:16] or "00:00", country="Norway", currency="NOK",
                              chain=chain, theater_name=s.get("theaterName") or "", city=s.get("location") or "",
                              screen_name=s.get("screenName") or "Main Hall", movie_id=s.get("movieMainVersionId") or "",
                              movie_title=s.get("movieTitle") or "", languages=meta.get("languages") or [],
                              nationalities=meta.get("nationalities") or [], is_indian=indian,
                              telemetry_status=status, telemetry_note=note, total_seats=total_seats, available_seats=available_seats,
                              sold_seats=sold_seats, occupancy_pct=occupancy_pct, ticket_price=ticket_price, gross_local=gross,
                              ticket_url=url, show_start=s.get("showStart") or "")
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        records = list(pool.map(process_one, to_process))
    return [ _record_to_dict(r) for r in records ], {"raw_norway_shows": len(raw_shows), "matched_norway_shows": len(matched)}


# ─── Merge / estimate / aggregate (FIXED) ───────────────────────────────
def date_to_filename(date_str):
    y, m, d = date_str.split("-")
    return f"{d}{m}{y}.json"


def mode_subdir(mode_label):
    return "boxoffice" if mode_label == "boxoffice" else "advance"


def _show_key(s):
    return "|".join([str(s.get("chain","")), str(s.get("cinema","")), str(s.get("date","")), str(s.get("start_time","")), _norm_title_key(str(s.get("movie_title","")))])


def _merge_show(old, new):
    """Precision-tier aware merge. Never returns None if old exists."""
    if not old: return new
    if not new: return old
    o_r = _PRECISION_RANK.get(old.get("data_precision") or "schedule_only", 0)
    n_r = _PRECISION_RANK.get(new.get("data_precision") or "schedule_only", 0)
    if n_r > o_r: return new
    if o_r > n_r: return old
    o_s, n_s = old.get("tickets_sold"), new.get("tickets_sold")
    if o_s is None and n_s is None: return new
    if o_s is None: return new
    if n_s is None: return old
    return new if n_s >= o_s else old


def _fill_estimated_gross(rows, fallback_atp):
    live_rows = [r for r in rows if r.get("gross_local") is not None and r.get("tickets_sold")]
    if live_rows:
        tt = sum(r["tickets_sold"] for r in live_rows); tg = sum(r["gross_local"] for r in live_rows)
        ref_atp = round(tg / tt, 2) if tt > 0 else fallback_atp
    else:
        ref_atp = fallback_atp
    for r in rows:
        sold = r.get("tickets_sold"); gross = r.get("gross_local")
        if gross is not None:
            r["estimated_gross_local"] = gross
            r["estimated_atp_local"] = r.get("avg_ticket_price_local")
            r["gross_source"] = "live"
        elif sold is not None and sold > 0:
            r["estimated_gross_local"] = round(sold * ref_atp, 2)
            r["estimated_atp_local"] = ref_atp
            r["gross_source"] = "estimated"
        else:
            r["estimated_gross_local"] = None
            r["estimated_atp_local"] = None
            r["gross_source"] = "unknown"
    return ref_atp


def compute_summary_and_chains(rows, currency):
    ref_atp = _fill_estimated_gross(rows, ESTIMATED_ATP_NOK)
    total_sold = sum(r.get("tickets_sold") or 0 for r in rows)
    total_gross_live = round(sum(r.get("gross_local") or 0.0 for r in rows), 2)
    total_gross_est = round(sum(r.get("estimated_gross_local") or 0.0 for r in rows), 2)
    live_sold_with_gross = sum(r.get("tickets_sold") or 0 for r in rows if r.get("gross_local") is not None and r.get("tickets_sold") is not None)
    avg_live = round(total_gross_live / live_sold_with_gross, 2) if live_sold_with_gross > 0 else None
    avg_est = round(total_gross_est / total_sold, 2) if total_sold > 0 else None
    live_seats = sum(r.get("total_seats") or 0 for r in rows if r.get("data_precision") == "live_seatmap")
    sold_tracked_seats = sum(r.get("total_seats") or 0 for r in rows if r.get("tickets_sold") is not None and r.get("total_seats") is not None)
    total_cap = sum(r.get("total_seats") or 0 for r in rows)
    chain_summary = {}
    for r in rows:
        ch = r.get("chain", "Unknown")
        b = chain_summary.setdefault(ch, {"showtimes": 0, "cinemas": set(), "tickets_sold": 0, "gross_live": 0.0, "gross_est": 0.0, "live_sold_with_gross": 0, "sold_est": 0, "sold_tracked_seats": 0, "retrieval_methods": set()})
        b["showtimes"] += 1; b["cinemas"].add(r.get("cinema", ""))
        if r.get("tickets_sold") is not None:
            b["tickets_sold"] += r["tickets_sold"]; b["sold_est"] += r["tickets_sold"]
            if r.get("total_seats") is not None: b["sold_tracked_seats"] += r["total_seats"]
        if r.get("gross_local") is not None:
            b["gross_live"] += r["gross_local"]
            if r.get("tickets_sold") is not None: b["live_sold_with_gross"] += r["tickets_sold"]
        if r.get("estimated_gross_local") is not None: b["gross_est"] += r["estimated_gross_local"]
        if r.get("retrieval_method"): b["retrieval_methods"].add(r["retrieval_method"])
    chains_out = []
    for ch_name, b in chain_summary.items():
        g_live = round(b["gross_live"], 2); g_est = round(b["gross_est"], 2)
        atp_live = round(g_live / b["live_sold_with_gross"], 2) if b["live_sold_with_gross"] > 0 else None
        atp_est = round(g_est / b["sold_est"], 2) if b["sold_est"] > 0 else None
        occ = round((b["tickets_sold"] / b["sold_tracked_seats"]) * 100.0, 1) if b["sold_tracked_seats"] > 0 else None
        chains_out.append({"chain": ch_name, "cinemas_active": len(b["cinemas"]), "showtimes": b["showtimes"], "tickets_sold": b["tickets_sold"],
                          "gross_local": g_live, "estimated_gross_local": g_est, "avg_ticket_price_local": atp_live,
                          "estimated_avg_ticket_price_local": atp_est, "occupancy_pct": occ,
                          "retrieval_methods": sorted(b["retrieval_methods"])})
    summary = {"showtimes": len(rows), "live_tickets_sold": total_sold, "live_gross_local": total_gross_live, "gross_sold_tickets": live_sold_with_gross,
               "avg_ticket_price_local": avg_live, "estimated_gross_local": total_gross_est, "estimated_avg_ticket_price_local": avg_est,
               "reference_atp_local": ref_atp, "live_seatmap_capacity": live_seats, "sold_tracked_capacity": sold_tracked_seats,
               "total_tracked_capacity": total_cap, "avg_live_occupancy_pct": round((total_sold / sold_tracked_seats) * 100.0, 1) if sold_tracked_seats else None}
    return summary, chains_out


def _load_prior_showtimes(path):
    if not path.exists(): return []
    try: return json.loads(path.read_text()).get("showtimes", []) or []
    except Exception as e: print(f"  ⚠ load {path}: {e}"); return []


def _resolve_final_showtimes(fresh_rows, base, mode_label, target_date):
    merged = {}; fname = date_to_filename(target_date)
    if mode_label == "boxoffice" and ENABLE_ADVANCE_SEED:
        adv = _load_prior_showtimes(base / "advance" / fname)
        if adv:
            print(f"  ✓ Seeding from advance: {len(adv)} prior show(s)")
            for s in adv: merged[_show_key(s)] = s
    prior = _load_prior_showtimes(base / mode_subdir(mode_label) / fname)
    if prior:
        print(f"  ✓ Merging {len(prior)} prior {mode_label} show(s)")
        for s in prior: merged[_show_key(s)] = _merge_show(merged.get(_show_key(s)), s)
    for s in fresh_rows: merged[_show_key(s)] = _merge_show(merged.get(_show_key(s)), s)
    result = list(merged.values()); result.sort(key=lambda r: (r.get("start_time", ""), r.get("cinema", "")))
    print(f"  ✓ Final merged: {len(result)} show(s)")
    return result


# ─── GitHub sync ────────────────────────────────────────────────────────
def gh_config():
    tok = os.environ.get(GH_TOKEN_ENV, "").strip(); repo = os.environ.get(GH_REPO_ENV, "").strip()
    if not tok or not repo: return None
    branch = os.environ.get(GH_BRANCH_ENV, GH_DEFAULT_BRANCH).strip() or GH_DEFAULT_BRANCH
    return {"token": tok, "repo": repo, "branch": branch}


def _gh_api(method, path, token, **kwargs):
    headers = {"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"}
    try: return requests.request(method, f"https://api.github.com{path}", headers=headers, timeout=30, **kwargs)
    except Exception as exc: print(f"  ⚠ GitHub API {method} {path}: {exc}", file=sys.stderr); return None


def gh_verify_access(cfg):
    r = _gh_api("GET", f"/repos/{cfg['repo']}", cfg["token"])
    if not r: print("✗ GitHub API unreachable", file=sys.stderr); return False
    if r.status_code == 401: print("✗ GitHub token invalid/expired (401)", file=sys.stderr); return False
    if r.status_code == 404: print(f"✗ Repo {cfg['repo']} not found/no access (404)", file=sys.stderr); return False
    if not r.ok: print(f"✗ Auth check HTTP {r.status_code}", file=sys.stderr); return False
    return True


def _gh_download(cfg, repo_path, dest):
    r = _gh_api("GET", f"/repos/{cfg['repo']}/contents/{repo_path}?ref={cfg['branch']}", cfg["token"])
    if not r or r.status_code == 404: return False
    if not r.ok: print(f"  ⚠ download {repo_path}: HTTP {r.status_code}", file=sys.stderr); return False
    try:
        p = r.json()
        if p.get("encoding") != "base64": return False
        dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(base64.b64decode(p["content"])); return True
    except Exception as exc: print(f"  ⚠ download {repo_path}: {exc}", file=sys.stderr); return False


def _gh_upload(cfg, local, repo_path, msg):
    try: content_b64 = base64.b64encode(local.read_bytes()).decode("ascii")
    except Exception as exc: print(f"  ⚠ read {local}: {exc}", file=sys.stderr); return False
    sha = None
    r = _gh_api("GET", f"/repos/{cfg['repo']}/contents/{repo_path}?ref={cfg['branch']}", cfg["token"])
    if r and r.ok:
        try: sha = r.json().get("sha")
        except Exception: pass
    payload = {"message": msg, "content": content_b64, "branch": cfg["branch"]}
    if sha: payload["sha"] = sha
    up = _gh_api("PUT", f"/repos/{cfg['repo']}/contents/{repo_path}", cfg["token"], json=payload)
    if up and up.ok: return True
    if up: print(f"  ⚠ upload {repo_path}: HTTP {up.status_code} {(up.text or '')[:200]}", file=sys.stderr)
    return False


def gh_sync_down(cfg, out_dir, target_date):
    fname = date_to_filename(target_date); files = [f"advance/{fname}", f"boxoffice/{fname}", "advance/index.json", "boxoffice/index.json"]; n = 0
    for f in files:
        if _gh_download(cfg, f, out_dir / f): print(f"  ↓ {f}"); n += 1
    return n


def gh_sync_up(cfg, out_dir, target_date, mode_label):
    fname = date_to_filename(target_date); subdir = mode_subdir(mode_label)
    files = [f"{subdir}/{fname}", f"{subdir}/index.json"]; msg = f"Update NO {target_date} ({mode_label})"; ok = fail = 0
    for f in files:
        local = out_dir / f
        if not local.exists(): continue
        if _gh_upload(cfg, local, f, msg): print(f"  ↑ {f}"); ok += 1
        else: fail += 1
    return ok, fail


def _write_payload(base_out, mode_label, target_date, showtimes, scope, currency):
    summary, chains = compute_summary_and_chains(showtimes, currency)
    payload = {"date": target_date, "mode": mode_label, "scope": scope, "country": "Norway", "currency": currency,
               "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
               "summary": summary, "chains": chains, "showtimes": showtimes}
    subdir = mode_subdir(mode_label); out_dir = base_out / subdir; out_dir.mkdir(parents=True, exist_ok=True)
    fname = date_to_filename(target_date); out_path = out_dir / fname
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    index_path = out_dir / "index.json"; dates = {}
    if index_path.exists():
        try:
            for d in json.loads(index_path.read_text()).get("dates", []):
                if isinstance(d, dict) and "date" in d: dates[d["date"]] = d
        except Exception: dates = {}
    dates[target_date] = {"date": target_date, "file": fname, "showtimes": len(showtimes),
                         "live_tickets_sold": summary.get("live_tickets_sold"), "live_gross_local": summary.get("live_gross_local"),
                         "estimated_gross_local": summary.get("estimated_gross_local")}
    index_path.write_text(json.dumps({"schema_version": 1, "country": "NO", "currency": currency, "mode": mode_label,
                                     "updated_at": dt.datetime.now(dt.timezone.utc).isoformat(),
                                     "dates": sorted(dates.values(), key=lambda d: d["date"])}, indent=2))
    print(f"  → {out_path} written ({len(showtimes)} showtimes)")
    return out_path


# ─── Main ───────────────────────────────────────────────────────────────
def main() -> int:
    env_date = os.environ.get("TARGET_DATE", "").strip()
    default_date = env_date if env_date else dt.datetime.now(OSLO_TZ).date().isoformat()
    parser = argparse.ArgumentParser(description="Norway Box-Office Tracker")
    parser.add_argument("--date", default=default_date)
    parser.add_argument("--scope", choices=["indian", "all"], default="indian")
    parser.add_argument("--movie", default="")
    parser.add_argument("--output", default=None, help="Explicit value disables GitHub sync")
    parser.add_argument("--mode-label", default=MODE_LABEL, choices=["advance", "boxoffice", "custom", "full"])
    args = parser.parse_args()
    explicit_output = args.output is not None
    gh_cfg = None if explicit_output else gh_config()
    sync_enabled = gh_cfg is not None
    temp_dir = None
    if sync_enabled:
        print(f"▸ GitHub sync enabled → {gh_cfg['repo']}@{gh_cfg['branch']}")
        if not gh_verify_access(gh_cfg): return 3
        temp_dir = Path(tempfile.mkdtemp(prefix="no-gh-")); base_out = temp_dir
        n = gh_sync_down(gh_cfg, temp_dir, args.date); print(f"  ↓ Synced {n} prior file(s)")
    else:
        base_out = Path(args.output or "reports"); base_out.mkdir(parents=True, exist_ok=True)
    print(f"▸ NO Scraper · date={args.date} · scope={args.scope} · mode={args.mode_label} · base={base_out} · seed={ENABLE_ADVANCE_SEED}")
    try:
        fresh, stats = fetch_norway_shows(args.date, args.scope, args.movie)
        print(f"  ✓ Fresh scrape: {len(fresh)} showtime(s) (raw={stats['raw_norway_shows']}, matched={stats['matched_norway_shows']})")
        merged = _resolve_final_showtimes(fresh, base_out, args.mode_label, args.date)
        if not merged:
            print("  ⚠ No data"); return 1 if sync_enabled else 0
        _write_payload(base_out, args.mode_label, args.date, merged, args.scope, "NOK")
        summary, _ = compute_summary_and_chains(merged, "NOK")
        atp = f"NOK {summary['avg_ticket_price_local']:.2f}" if summary["avg_ticket_price_local"] is not None else "N/A"
        est = f"NOK {summary['estimated_gross_local']:.2f}" if summary["estimated_gross_local"] is not None else "N/A"
        print(f"[{args.date}] Shows={summary['showtimes']} | LiveSold={summary['live_tickets_sold']} | LiveGross=NOK {summary['live_gross_local']:.2f} | EstGross={est} | ATP={atp}")
        if sync_enabled:
            print(f"\n▸ Uploading to {gh_cfg['repo']} …")
            ok, fail = gh_sync_up(gh_cfg, base_out, args.date, args.mode_label)
            print(f"  ↑ Pushed {ok} file(s), {fail} failed")
            if fail > 0: return 2
    finally:
        if temp_dir and temp_dir.exists(): shutil.rmtree(temp_dir, ignore_errors=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
