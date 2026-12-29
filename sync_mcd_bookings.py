"""
sync_mcd_bookings.py — Automated MCD Delhi Property Booking / Demolition Sync Engine

Pulls all 12 MCD Zones from https://mcdonline.nic.in/portal/bookingUnbookingList
(no server-side CAPTCHA required), parses every booked & unbooked unauthorised
construction record, pre-normalizes addresses & plot tokens for fast credit dedupe,
and writes:
  - data/mcd_bookings.parquet   (compact ~5-10 MB compressed dataset for Streamlit Cloud)
  - data/mcd_sync_meta.json     (IST timestamp, record counts, per-zone breakdown, data hash)

Usage:
  # Quick 1-zone test (~5 seconds):
  python sync_mcd_bookings.py --test-one

  # Full sync across all 12 MCD zones (~30-60 seconds):
  python sync_mcd_bookings.py --workers 3
"""

import argparse
import hashlib
import html as html_lib
import json
import os
import re
import time
import urllib3
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from typing import Dict, List, Optional, Tuple

import pandas as pd
import requests

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(BASE_DIR, "data")
os.makedirs(DATA_DIR, exist_ok=True)

PARQUET_OUT = os.path.join(DATA_DIR, "mcd_bookings.parquet")
META_OUT = os.path.join(DATA_DIR, "mcd_sync_meta.json")

MCD_FORM_URL = "https://mcdonline.nic.in/portal/fetchBookingUnbookingList"
MCD_POST_URL = "https://mcdonline.nic.in/portal/bookingUnbookingList"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": MCD_FORM_URL,
}

# Verified 12 MCD Zones (auto-refreshed from live portal on every run, used as fallback)
DEFAULT_MCD_ZONES: List[Tuple[str, str]] = [
    ("52db43e5-48f7-4dc3-a2b6-fcd91a3afdce", "CENTRAL ZONE"),
    ("06bf604c-a677-42ed-be8d-d9f7b7904d0f", "CITY S.P. ZONE"),
    ("03e863f9-a61b-4594-bbc7-24869c2addc1", "CIVIL LINE ZONE"),
    ("4b1ed2cd-5f0d-4bb9-9880-3b771ec3ce8e", "KAROL BAGH ZONE"),
    ("b1db8ee6-0014-4ff0-b7fc-19d77b809ef1", "KESHAVPURAM ZONE"),
    ("ea957092-5254-48dc-9174-543df5954efc", "NAJAFGARH ZONE"),
    ("4b421c65-9d34-44b8-b1be-30a2dc56180d", "NARELA ZONE"),
    ("148065e0-d1d2-4075-8f33-25325ab20b55", "ROHINI ZONE"),
    ("04ac2578-2b4a-4566-8465-6353824b412d", "SHAHDARA NORTH ZONE"),
    ("2561e57e-7bde-4bd6-8842-d888bcdbdff6", "SHAHDARA SOUTH ZONE"),
    ("77107bec-25e6-406a-9710-cad530be35cb", "SOUTH ZONE"),
    ("872fe807-1b5d-43dd-b22a-3458860d66dc", "WEST ZONE"),
]

# Pre-compiled regexes for ultra-fast HTML table parsing (18k+ rows in <0.2s)
RE_TABLE = re.compile(r"<table[^>]*>(.*?)</table>", re.IGNORECASE | re.DOTALL)
RE_TR = re.compile(r"<tr[^>]*>(.*?)</tr>", re.IGNORECASE | re.DOTALL)
RE_TD = re.compile(r"<td[^>]*>(.*?)</td>", re.IGNORECASE | re.DOTALL)
RE_TAGS = re.compile(r"<[^>]+>")
RE_WS = re.compile(r"\s+")
RE_DATE = re.compile(r"^\d{1,2}[-/]\d{1,2}[-/]\d{2,4}$|^\d{4}[-/]\d{1,2}[-/]\d{1,2}$")
RE_DOC_CALL = re.compile(
    r"callMultipleDocument\(\s*['\"]([^'\"]*)['\"]\s*,\s*['\"]([^'\"]*)['\"]\s*,\s*['\"]([^'\"]*)['\"]\s*,\s*['\"]([^'\"]*)['\"]",
    re.IGNORECASE,
)
RE_MAP_LINK = re.compile(r"(https?://(?:www\.)?(?:google\.com/maps|maps\.google\.com)[^'\"\s<>]+)", re.IGNORECASE)

# Address normalization synonyms for Delhi credit dedupe
ADDR_SYNONYMS = [
    (r"\bhouse\s*no\.?\b|\bh\.?\s*no\.?\b|\bhno\b", " hno "),
    (r"\bplot\s*no\.?\b|\bp\.?\s*no\.?\b|\bpno\b", " plot "),
    (r"\bproperty\s*no\.?\b|\bprop\.?\s*no\.?\b", " prop "),
    (r"\bflat\s*no\.?\b|\bfl\.?\s*no\.?\b", " flat "),
    (r"\bshop\s*no\.?\b", " shop "),
    (r"\bkhasra\s*no\.?\b|\bkh\.?\s*no\.?\b|\bkh\b", " khasra "),
    (r"\bgali\s*no\.?\b|\bstreet\s*no\.?\b|\bst\.?\s*no\.?\b", " gali "),
    (r"\bsector\b|\bsec\.?\b", " sector "),
    (r"\bblock\b|\bblk\.?\b", " block "),
    (r"\bphase\b|\bph\.?\b", " phase "),
    (r"\bextension\b|\bextn\.?\b|\bext\.?\b", " extn "),
    (r"\bapartments?\b|\bappartment\b|\baptts?\.?\b|\bapt\.?\b", " apartment "),
    (r"\benclave\b|\bencl\.?\b", " enclave "),
    (r"\bvihar\b|\bvhr\.?\b", " vihar "),
    (r"\bnagar\b|\bngr\.?\b", " nagar "),
    (r"\bmarket\b|\bmkt\.?\b", " market "),
    (r"\broad\b|\brd\.?\b", " road "),
    (r"\bground\s*floor\b|\bg\.?\s*f\.?\b", " gf "),
    (r"\bfirst\s*floor\b|\b1st\s*fl(?:r|oor)?\.?\b|\bf\.?\s*f\.?\b", " 1f "),
    (r"\bsecond\s*floor\b|\b2nd\s*fl(?:r|oor)?\.?\b|\biind\s*fl(?:r|oor)?\.?\b|\bs\.?\s*f\.?\b", " 2f "),
    (r"\bthird\s*floor\b|\b3rd\s*fl(?:r|oor)?\.?\b|\biiird\s*fl(?:r|oor)?\.?\b|\bt\.?\s*f\.?\b", " 3f "),
    (r"\bfourth\s*floor\b|\b4th\s*fl(?:r|oor)?\.?\b", " 4f "),
    (r"\bbasement\b|\bbsmt\.?\b", " basement "),
    (r"\bnew\s+delhi\b|\bdelhi\b|\b110\d{3}\b", " "),
]
COMPILED_SYNONYMS = [(re.compile(pat, re.IGNORECASE), repl) for pat, repl in ADDR_SYNONYMS]


def ist_now_str() -> str:
    ist = timezone(timedelta(hours=5, minutes=30))
    return datetime.now(ist).strftime("%d-%b-%Y %I:%M %p IST")


def _clean_cell(raw_html: str) -> str:
    txt = html_lib.unescape(RE_TAGS.sub(" ", raw_html))
    return RE_WS.sub(" ", txt).strip()


def normalize_text_for_search(text: str) -> str:
    s = (text or "").lower()
    for pat, repl in COMPILED_SYNONYMS:
        s = pat.sub(repl, s)
    s = re.sub(r"[^a-z0-9/.\-]+", " ", s)
    return RE_WS.sub(" ", s).strip()


def parse_date_to_iso(raw_date: str) -> str:
    s = (raw_date or "").strip()
    if not s:
        return ""
    for fmt in ("%d-%m-%Y", "%d/%m/%Y", "%Y-%m-%d", "%d-%m-%y", "%d/%m/%y"):
        try:
            return datetime.strptime(s, fmt).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return ""


def fetch_live_zones(session: requests.Session) -> List[Tuple[str, str]]:
    """Fetches current MCD Zone UUIDs dynamically from MCD portal (falls back to verified 12 zones)."""
    try:
        r = session.get(MCD_FORM_URL, headers=HEADERS, timeout=(10, 25), verify=False)
        if r.status_code == 200:
            m_sel = re.search(r'<select[^>]*id=["\']zoneName["\'][^>]*>(.*?)</select>', r.text, re.IGNORECASE | re.DOTALL)
            if m_sel:
                opts = re.findall(r'<option[^>]*value=["\']([^"\']*)["\'][^>]*>(.*?)</option>', m_sel.group(1), re.IGNORECASE | re.DOTALL)
                zones = [
                    (v.strip(), RE_WS.sub(" ", html_lib.unescape(lbl)).strip())
                    for v, lbl in opts
                    if v.strip() and len(v.strip()) > 5
                ]
                if len(zones) >= 10:
                    return zones
    except Exception as e:
        print(f"[WARN] Live zone list fetch failed ({e}); using verified 12 MCD zones.")
    return DEFAULT_MCD_ZONES


def parse_mcd_zone_html(html_text: str, zone_name: str, zone_id: str) -> List[Dict[str, str]]:
    """
    Parses the largest booking table returned by POST /portal/bookingUnbookingList.
    Handles both 7-column and 8-10 column layouts cleanly without column drift.
    """
    tables = RE_TABLE.findall(html_text)
    if not tables:
        return []

    # Pick the table with the most <tr> rows (typically Table 0 with 5,000-25,000 rows)
    best_table = max(tables, key=lambda t: t.count("<tr"))
    trs = RE_TR.findall(best_table)
    if len(trs) < 2:
        return []

    records: List[Dict[str, str]] = []
    for tr in trs:
        tds_raw = RE_TD.findall(tr)
        if len(tds_raw) < 5:
            continue

        cells = [_clean_cell(c) for c in tds_raw]

        # Extract optional metadata embedded in JS onclick / map links
        # callMultipleDocument(regNumber, requestInfoGuid, fileNumber, isBooked)
        portal_status = ""
        doc_reg = ""
        request_info_guid = ""
        tr_unesc = html_lib.unescape(tr)
        m_doc = RE_DOC_CALL.search(tr_unesc)
        if m_doc:
            doc_reg = m_doc.group(1).strip()
            request_info_guid = m_doc.group(2).strip()
            portal_status = m_doc.group(4).strip()

        m_map = RE_MAP_LINK.search(tr)
        map_url = m_map.group(1).strip() if m_map else ""

        # Standard 7-col layout observed on MCD:
        # [0]=S.no, [1]=Booking Id, [2]=Booking File Number, [3]=Owner Name, [4]=Address, [5]=Booking Date, [6]=Unbooking Date
        booking_id = cells[1] if len(cells) > 1 else ""
        if not booking_id and doc_reg:
            booking_id = doc_reg
        file_no = cells[2] if len(cells) > 2 else ""
        owner_name = cells[3] if len(cells) > 3 else ""
        address = cells[4] if len(cells) > 4 else ""

        # Dynamically detect Booking Date & Unbooking Date from remaining cells (handles 7-col and 10-col layouts)
        tail = cells[5:]
        booking_date = ""
        unbooking_date = ""
        explicit_status = portal_status

        if len(cells) == 7:
            booking_date = cells[5]
            unbooking_date = cells[6]
        else:
            date_vals = []
            for c in tail:
                cl = c.lower()
                if RE_DATE.match(c):
                    date_vals.append(c)
                elif cl in ("booked", "unbooked", "active", "un-booked", "cancelled", "regularized", "regularised"):
                    explicit_status = c
            if date_vals:
                booking_date = date_vals[0]
            if len(date_vals) >= 2:
                unbooking_date = date_vals[1]

        # Skip header-like or empty rows
        if not (booking_id or file_no or address):
            continue
        if booking_id.lower() in ("booking id", "s.no") or file_no.lower() == "booking file number":
            continue

        # Determine clean credit status
        exp_low = explicit_status.lower()
        if unbooking_date or "unbook" in exp_low or "cancel" in exp_low:
            status = "UNBOOKED"
        else:
            status = "ACTIVE BOOKING"

        records.append({
            "booking_id": booking_id,
            "request_info_guid": request_info_guid,
            "file_no": file_no,
            "owner_name": owner_name,
            "address": address,
            "zone": zone_name,
            "zone_id": zone_id,
            "booking_date": booking_date,
            "booking_date_iso": parse_date_to_iso(booking_date),
            "unbooking_date": unbooking_date,
            "status": status,
            "map_url": map_url,
            "norm_address": normalize_text_for_search(address),
            "norm_owner": normalize_text_for_search(owner_name),
        })

    return records


def fetch_one_zone(zone_id: str, zone_name: str, retries: int = 3) -> Tuple[str, List[Dict[str, str]], Optional[str]]:
    sess = requests.Session()
    last_err = None
    for attempt in range(1, retries + 1):
        try:
            t0 = time.time()
            r = sess.post(
                MCD_POST_URL,
                data={"zoneName": zone_id, "colonyName": ""},
                headers=HEADERS,
                timeout=(15, 75),
                verify=False,
            )
            if r.status_code != 200:
                last_err = f"HTTP {r.status_code}"
                time.sleep(2 * attempt)
                continue
            rows = parse_mcd_zone_html(r.text, zone_name, zone_id)
            elapsed = time.time() - t0
            print(f"  [OK] {zone_name:22s} | {len(rows):6,d} records | {len(r.text)/1048576:5.1f} MB | {elapsed:.1f}s", flush=True)
            return zone_name, rows, None
        except Exception as e:
            last_err = f"{type(e).__name__}: {e}"
            print(f"  [RETRY {attempt}/{retries}] {zone_name}: {last_err}", flush=True)
            time.sleep(2.5 * attempt)
    return zone_name, [], last_err


def run_sync(workers: int = 3, test_one: bool = False) -> int:
    t_start = time.time()
    print("=== MCD DELHI PROPERTY BOOKING / DEMOLITION SYNC ===")
    sess = requests.Session()
    zones = fetch_live_zones(sess)
    if test_one:
        zones = zones[:1]
    print(f"Target MCD Zones: {len(zones)} | Workers: {workers}", flush=True)

    all_rows: List[Dict[str, str]] = []
    zone_counts: Dict[str, int] = {}
    failed_zones: Dict[str, str] = {}

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = {pool.submit(fetch_one_zone, zid, zname): zname for zid, zname in zones}
        for fut in as_completed(futs):
            zname, rows, err = fut.result()
            if err:
                failed_zones[zname] = err
            else:
                zone_counts[zname] = len(rows)
                all_rows.extend(rows)

    if not all_rows:
        print("[ERROR] Zero records fetched from MCD portal. Aborting without overwriting existing data.")
        return 1

    # Safety guard: on full sync, refuse to overwrite existing dataset if >2 zones failed
    if not test_one and len(failed_zones) > 2:
        print(f"[ERROR] {len(failed_zones)} zones failed ({list(failed_zones.keys())}). Preserving previous dataset.")
        return 1

    df = pd.DataFrame(all_rows)

    # Deduplicate by booking_id (keeping latest entry) while preserving rows with empty booking_id
    has_id = df["booking_id"].astype(str).str.strip() != ""
    df_with_id = df[has_id].drop_duplicates(subset=["booking_id"], keep="last")
    df_no_id = df[~has_id].drop_duplicates(subset=["file_no", "address", "booking_date"], keep="last")
    df = pd.concat([df_with_id, df_no_id], ignore_index=True)

    # Guard against future-date typos in MCD's raw records (e.g., 22-02-2054 instead of 22-02-2024):
    # Keep ALL rows searchable in dedupe, but push future-date typos below valid recent dates!
    ist_today_iso = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime("%Y-%m-%d")
    df["_valid_sort_date"] = df["booking_date_iso"].where(
        (df["booking_date_iso"] >= "1990-01-01") & (df["booking_date_iso"] <= ist_today_iso),
        "",
    )
    future_typo_cnt = int((df["booking_date_iso"] > ist_today_iso).sum())
    df = (
        df.sort_values(by=["_valid_sort_date", "booking_id"], ascending=[False, False], na_position="last")
        .drop(columns=["_valid_sort_date"])
        .reset_index(drop=True)
    )

    # Compute deterministic fingerprint so GitHub Actions only commits when MCD actually changes
    sig_str = f"{len(df)}|{df['booking_id'].head(50).str.cat(sep=',')}|{(df['status'] == 'ACTIVE BOOKING').sum()}"
    data_hash = hashlib.sha256(sig_str.encode("utf-8")).hexdigest()[:16]

    prev_hash = ""
    prev_total = 0
    if os.path.isfile(META_OUT):
        try:
            with open(META_OUT, "r", encoding="utf-8") as f:
                prev_meta = json.load(f)
                prev_hash = prev_meta.get("data_hash", "")
                prev_total = int(prev_meta.get("total_records", 0))
        except Exception:
            pass

    tmp_pq = PARQUET_OUT + ".tmp"
    df.to_parquet(tmp_pq, index=False, compression="zstd")
    os.replace(tmp_pq, PARQUET_OUT)

    active_cnt = int((df["status"] == "ACTIVE BOOKING").sum())
    unbooked_cnt = int((df["status"] == "UNBOOKED").sum())
    valid_mask = (df["booking_date_iso"] >= "1990-01-01") & (df["booking_date_iso"] <= ist_today_iso)
    latest_date = df.loc[valid_mask, "booking_date"].head(1).tolist()
    latest_date_str = latest_date[0] if latest_date else "N/A"
    size_mb = os.path.getsize(PARQUET_OUT) / (1024 * 1024)

    meta = {
        "last_synced_ist": ist_now_str(),
        "source_url": MCD_FORM_URL,
        "total_records": len(df),
        "active_bookings": active_cnt,
        "unbooked_records": unbooked_cnt,
        "delta_since_prev": len(df) - prev_total if prev_total else 0,
        "latest_booking_date": latest_date_str,
        "mcd_future_date_typos": future_typo_cnt,
        "zones_synced": len(zone_counts),
        "failed_zones": failed_zones,
        "zone_counts": dict(sorted(zone_counts.items())),
        "parquet_size_mb": round(size_mb, 2),
        "data_hash": data_hash,
        "changed": data_hash != prev_hash,
    }

    tmp_meta = META_OUT + ".tmp"
    with open(tmp_meta, "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
    os.replace(tmp_meta, META_OUT)

    elapsed_all = time.time() - t_start
    print(f"\n=== SYNC COMPLETE in {elapsed_all:.1f}s ===")
    print(f"Total Records : {len(df):,} (Active: {active_cnt:,} | Unbooked: {unbooked_cnt:,})")
    guid_cnt = int((df["request_info_guid"].astype(str).str.strip() != "").sum())
    print(f"Latest Booking: {latest_date_str} | PDF GUIDs captured: {guid_cnt:,}/{len(df):,}")
    print(f"Parquet File  : {PARQUET_OUT} ({size_mb:.2f} MB)")
    if failed_zones:
        print(f"Failed Zones  : {failed_zones}")
    return 0


def main():
    parser = argparse.ArgumentParser(description="Sync MCD Delhi Property Booking/Unbooking Database")
    parser.add_argument("--workers", type=int, default=3, help="Parallel zone requests (default: 3)")
    parser.add_argument("--test-one", action="store_true", help="Test sync on 1 zone only")
    args = parser.parse_args()
    raise SystemExit(run_sync(workers=args.workers, test_one=args.test_one))


if __name__ == "__main__":
    main()