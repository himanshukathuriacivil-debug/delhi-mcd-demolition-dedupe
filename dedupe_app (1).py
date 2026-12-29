"""
dedupe_app.py — Dilligenz | Delhi MCD Demolition & Unauthorised Construction Dedupe Portal

Standalone Credit & Valuation Dedupe App for MCD's 1,29,000+ Online Booked / Unbooked Properties.
Supports:
  - Tab 1: Single Property Dedupe (Address + Colony + Owner Name + Booking File No. / ID)
           with 3-tier Credit Risk Verdict (RED / AMBER / GREEN), Live MCD Order PDF lookup,
           copyable Credit Remark, and 1-click Dedupe Audit Certificate (.JPG).
  - Tab 2: Batch Excel / CSV Dedupe (Credit Login Sheets — 10 to 1,000+ cases in seconds).
  - Tab 3: Live MCD Sync Coverage, Zone-wise Counts & Latest Bookings Feed.

Run locally:
    streamlit run dedupe_app.py

Deploy on Streamlit Community Cloud (separate GitHub repo):
    Main file path: dedupe_app.py
"""

import hmac
import html as html_lib
import io
import json
import os
import re
import time
import urllib.parse
import urllib3
from array import array
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from typing import Any, Dict, List, Optional, Set, Tuple

import pandas as pd
import requests
import streamlit as st
import streamlit.components.v1 as components
from PIL import Image, ImageDraw, ImageFont

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# --- CONFIGURATION ---
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PARQUET_CANDIDATES = [
    os.path.join(BASE_DIR, "data", "mcd_bookings.parquet"),
    os.path.join(BASE_DIR, "mcd_bookings.parquet"),
]
META_CANDIDATES = [
    os.path.join(BASE_DIR, "data", "mcd_sync_meta.json"),
    os.path.join(BASE_DIR, "mcd_sync_meta.json"),
]
MCD_PORTAL_URL = "https://mcdonline.nic.in/portal/fetchBookingUnbookingList"
MCD_DOCS_API = "https://mcdonline.nic.in/portal/getbkubkdocuments"
MCD_VIEW_PDF = "https://mcdonline.nic.in/portal/ViewPdf"

st.set_page_config(
    page_title="Dilligenz | Delhi MCD Demolition & Booking Dedupe Portal",
    layout="wide",
    initial_sidebar_state="collapsed",
)

# --- NORMALIZATION & TOKENIZATION ---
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

STOP_WORDS = {
    "the", "and", "of", "in", "at", "to", "for", "on", "by", "with", "from", "near", "opp", "opposite",
    "behind", "back", "front", "side", "right", "left", "portion", "part", "area", "zone", "ward",
    "south", "north", "east", "west", "central", "new", "delhi", "india", "hno", "plot", "prop",
    "flat", "shop", "no", "number", "floor", "flr", "road", "marg", "main", "colony", "village",
    "khasra", "gali", "lane", "street", "block", "sector", "phase", "extn", "pocket", "pkt",
    "gf", "1f", "2f", "3f", "4f", "basement", "upper", "lower", "ground", "first", "second", "third",
}

GENERIC_OWNER_WORDS = {
    "owner", "builder", "occupier", "ownerbuilder", "owneroccupier", "unknown", "self", "na", "nil",
    "none", "shri", "sh", "smt", "mr", "mrs", "ms", "md", "mohd", "mohammad", "developer", "thru",
    "through", "and", "others", "ors", "co", "pvt", "ltd", "m/s", "ms",
}

FLOOR_TOKENS = {"gf", "1f", "2f", "3f", "4f", "basement"}


def _esc(val: Any) -> str:
    return html_lib.escape(str(val or ""))


def ist_now_str() -> str:
    ist = timezone(timedelta(hours=5, minutes=30))
    return datetime.now(ist).strftime("%d-%b-%Y %I:%M %p IST")


def ist_today_iso() -> str:
    ist = timezone(timedelta(hours=5, minutes=30))
    return datetime.now(ist).strftime("%Y-%m-%d")


def normalize_text(text: str) -> str:
    s = (text or "").lower()
    for pat, repl in COMPILED_SYNONYMS:
        s = pat.sub(repl, s)
    s = re.sub(r"[^a-z0-9/.\-]+", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def extract_structured_tokens(norm_str: str) -> Tuple[Set[str], Set[str], Set[str]]:
    """
    Splits a normalized Delhi address into three distinct sets for high-precision credit dedupe:
      1. id_tokens:       House/Plot/Block/Khasra identifiers containing digits (e.g., 'b2b/10', 'b2b', '10', 'rz42a')
      2. locality_tokens: Meaningful locality/colony/street words >= 3 chars (e.g., 'kiran', 'garden', 'uttam')
      3. floor_tokens:    Normalized floor markers ('gf', '1f', '2f', '3f', '4f', 'basement')
    """
    id_tokens: Set[str] = set()
    locality_tokens: Set[str] = set()
    floor_tokens: Set[str] = set()

    if not norm_str:
        return id_tokens, locality_tokens, floor_tokens

    raw_parts = norm_str.split()
    for tok in raw_parts:
        clean_tok = tok.strip(".-/")
        if not clean_tok:
            continue
        if clean_tok in FLOOR_TOKENS:
            floor_tokens.add(clean_tok)
            continue

        # Any token containing a digit is a potential Plot / House / Block / Gali / Khasra identifier
        if any(ch.isdigit() for ch in clean_tok):
            # Ignore 6-digit Indian pincodes if any slipped through
            if clean_tok.isdigit() and len(clean_tok) == 6 and clean_tok.startswith("11"):
                continue
            compact = re.sub(r"[^a-z0-9]", "", clean_tok)
            if compact:
                id_tokens.add(compact)
            if "/" in clean_tok or "-" in clean_tok:
                # Split on / first so "b-2b/10" yields "b2b" and "10" (matching "b2b-10" -> "b2b", "10")
                for part_slash in clean_tok.split("/"):
                    ps_c = re.sub(r"[^a-z0-9]", "", part_slash)
                    if ps_c and any(ch.isdigit() for ch in ps_c):
                        id_tokens.add(ps_c)
                for sub in re.split(r"[/\-]+", clean_tok):
                    sub_c = sub.strip()
                    if sub_c and any(ch.isdigit() for ch in sub_c):
                        id_tokens.add(sub_c)
        else:
            alpha = re.sub(r"[^a-z]", "", clean_tok)
            if len(alpha) >= 3 and alpha not in STOP_WORDS:
                locality_tokens.add(alpha)

    # Also fuse adjacent single-letter block + number pairs like "b 25" -> "b25", "rz 42" -> "rz42"
    for i in range(len(raw_parts) - 1):
        a = re.sub(r"[^a-z]", "", raw_parts[i])
        b = re.sub(r"[^a-z0-9]", "", raw_parts[i + 1])
        if 1 <= len(a) <= 2 and b and b[0].isdigit() and a not in ("no", "st", "rd", "ph", "kh", "fl", "in", "at", "of", "to"):
            id_tokens.add(a + b)

    return id_tokens, locality_tokens, floor_tokens


def extract_owner_tokens(owner_str: str) -> Set[str]:
    s = re.sub(r"[^a-z0-9]+", " ", (owner_str or "").lower()).strip()
    out = set()
    for tok in s.split():
        if len(tok) >= 3 and tok not in GENERIC_OWNER_WORDS:
            out.add(tok)
    return out


def is_generic_mcd_owner(owner_str: str) -> bool:
    return len(extract_owner_tokens(owner_str)) == 0


def find_file(candidates: List[str]) -> Optional[str]:
    for p in candidates:
        if os.path.isfile(p) and os.path.getsize(p) > 50:
            return p
    return None


# --- CACHED DATASET & ULTRA-FAST INVERTED TOKEN INDEX ---
@st.cache_resource(show_spinner="Loading MCD Property Booking Database & Building Dedupe Index...")
def load_mcd_database(parquet_path: str, mtime_key: float):
    df = pd.read_parquet(parquet_path).fillna("")
    for col in ("booking_id", "request_info_guid", "file_no", "owner_name", "address", "zone", "booking_date", "booking_date_iso", "unbooking_date", "status", "map_url", "norm_address", "norm_owner"):
        if col not in df.columns:
            df[col] = ""
        df[col] = df[col].astype(str)

    n = len(df)
    # Inverted index using compact 32-bit unsigned int arrays (~15-25 MB RAM for 1.3 lakh rows)
    addr_inv: Dict[str, array] = defaultdict(lambda: array("I"))
    owner_inv: Dict[str, array] = defaultdict(lambda: array("I"))
    by_booking_id: Dict[str, List[int]] = defaultdict(list)
    by_file_no: Dict[str, List[int]] = defaultdict(list)

    norm_addrs = df["norm_address"].tolist()
    norm_owners = df["norm_owner"].tolist()
    bids = df["booking_id"].tolist()
    fnos = df["file_no"].tolist()

    for idx in range(n):
        na = norm_addrs[idx]
        if not na:
            na = normalize_text(df["address"].iat[idx])
        id_toks, loc_toks, _ = extract_structured_tokens(na)
        for t in (id_toks | loc_toks):
            addr_inv[t].append(idx)

        no = norm_owners[idx]
        for ot in extract_owner_tokens(no):
            owner_inv[ot].append(idx)

        b = bids[idx].strip()
        if b:
            by_booking_id[b].append(idx)
        fn_clean = re.sub(r"[^a-z0-9]", "", fnos[idx].lower())
        if fn_clean:
            by_file_no[fn_clean].append(idx)

    # Convert defaultdicts to regular dicts for safe read-only lookups
    return {
        "df": df,
        "addr_inv": dict(addr_inv),
        "owner_inv": dict(owner_inv),
        "by_booking_id": dict(by_booking_id),
        "by_file_no": dict(by_file_no),
        "zones": sorted([z for z in df["zone"].unique().tolist() if z]),
    }


def load_sync_meta(meta_path: Optional[str], df: pd.DataFrame) -> Dict[str, Any]:
    meta: Dict[str, Any] = {}
    if meta_path and os.path.isfile(meta_path):
        try:
            with open(meta_path, "r", encoding="utf-8") as f:
                meta = json.load(f)
        except Exception:
            meta = {}
    if not meta:
        active = int((df["status"] == "ACTIVE BOOKING").sum())
        meta = {
            "last_synced_ist": "Local Dataset",
            "total_records": len(df),
            "active_bookings": active,
            "unbooked_records": len(df) - active,
            "zones_synced": df["zone"].nunique(),
            "latest_booking_date": "N/A",
            "zone_counts": df["zone"].value_counts().to_dict(),
        }
    today_iso = ist_today_iso()
    valid_df = df[(df["booking_date_iso"] >= "1990-01-01") & (df["booking_date_iso"] <= today_iso)]
    if not valid_df.empty:
        top_row = valid_df.sort_values(by=["booking_date_iso", "booking_id"], ascending=[False, False]).iloc[0]
        meta["latest_booking_date"] = str(top_row["booking_date"])
    meta["mcd_future_date_typos"] = int((df["booking_date_iso"] > today_iso).sum())
    return meta


# --- CORE CREDIT DEDUPE MATCHING ENGINE ---
def search_mcd_dedupe(
    db: Dict[str, Any],
    address_query: str = "",
    colony_query: str = "",
    owner_query: str = "",
    file_or_id_query: str = "",
    zone_filter: str = "ALL ZONES",
    top_k: int = 25,
) -> Dict[str, Any]:
    """
    Credit-grade dedupe engine combining exact ID/File lookup + inverted token retrieval
    + weighted Plot/Identifier, Locality, Floor & Owner scoring.
    """
    df = db["df"]
    addr_inv = db["addr_inv"]
    owner_inv = db["owner_inv"]
    total_rows = len(df)
    today_iso = ist_today_iso()

    q_full_addr = " ".join(p for p in [address_query.strip(), colony_query.strip()] if p).strip()
    q_norm_addr = normalize_text(q_full_addr)
    q_id_toks, q_loc_toks, q_floor_toks = extract_structured_tokens(q_norm_addr)
    q_owner_toks = extract_owner_tokens(owner_query)
    q_file_clean = re.sub(r"[^a-z0-9]", "", (file_or_id_query or "").lower())
    q_bid_raw = (file_or_id_query or "").strip()

    if not (q_id_toks or q_loc_toks or q_owner_toks or q_file_clean):
        return {"verdict": "EMPTY", "matches": [], "credit_remark": ""}

    # Stage 1: Exact Booking ID / File Number hits
    candidate_hits: Dict[int, float] = defaultdict(float)
    exact_id_set: Set[int] = set()

    if q_bid_raw and q_bid_raw in db["by_booking_id"]:
        for idx in db["by_booking_id"][q_bid_raw]:
            candidate_hits[idx] += 200.0
            exact_id_set.add(idx)

    if q_file_clean:
        if q_file_clean in db["by_file_no"]:
            for idx in db["by_file_no"][q_file_clean]:
                candidate_hits[idx] += 200.0
                exact_id_set.add(idx)
        elif len(q_file_clean) >= 4:
            # Partial file number substring match (e.g., "469/B/UC")
            for fk, idxs in db["by_file_no"].items():
                if q_file_clean in fk:
                    for idx in idxs:
                        candidate_hits[idx] += 150.0
                        exact_id_set.add(idx)

    # Stage 2: Fast Inverted Index Candidate Retrieval (IDF-weighted so rare colony/plot tokens surface first)
    def _accumulate(tokens: Set[str], inv: Dict[str, array], base_w: float):
        for tok in tokens:
            postings = inv.get(tok)
            if not postings:
                continue
            df_t = len(postings)
            # Skip ultra-common tokens (>18% of entire DB) when we have rarer tokens
            if df_t > max(12000, int(0.18 * total_rows)) and len(tokens) > 1:
                continue
            idf = max(0.4, min(3.5, (total_rows / (df_t + 50.0)) ** 0.35))
            w = base_w * idf
            for idx in postings:
                candidate_hits[idx] += w

    _accumulate(q_id_toks, addr_inv, 2.8)
    _accumulate(q_loc_toks, addr_inv, 1.5)
    _accumulate(q_owner_toks, owner_inv, 2.2)

    if not candidate_hits:
        return _finalize_dedupe_result([], address_query, colony_query, owner_query, zone_filter)

    # Keep top 500 candidates by fast retrieval score before precision re-scoring
    top_cands = sorted(candidate_hits.items(), key=lambda x: x[1], reverse=True)[:500]

    # Stage 3: Credit-Grade Precision Scoring
    scored_matches: List[Dict[str, Any]] = []
    zone_up = (zone_filter or "ALL ZONES").upper()

    for idx, _ in top_cands:
        row_zone = df["zone"].iat[idx]
        if zone_up != "ALL ZONES" and row_zone.upper() != zone_up:
            continue

        row_addr = df["address"].iat[idx]
        row_norm_addr = df["norm_address"].iat[idx]
        row_owner = df["owner_name"].iat[idx]
        row_status = df["status"].iat[idx]
        row_bid = df["booking_id"].iat[idx]
        row_req_guid = df["request_info_guid"].iat[idx]
        row_fno = df["file_no"].iat[idx]
        row_bdate = df["booking_date"].iat[idx]
        row_bdate_iso = df["booking_date_iso"].iat[idx]
        row_udate = df["unbooking_date"].iat[idx]
        row_map = df["map_url"].iat[idx]
        is_legacy = row_bid.upper().startswith("L-")
        date_typo = bool(row_bdate_iso and row_bdate_iso > today_iso)
        record_type = "Legacy (Offline FIR/SCN)" if is_legacy else "Digital Portal"

        # Exact ID/File match gets 100%
        if idx in exact_id_set:
            scored_matches.append({
                "score": 100,
                "risk_tier": "RED" if row_status == "ACTIVE BOOKING" else "AMBER",
                "match_reason": "Exact Booking ID / File No. Match",
                "booking_id": row_bid,
                "request_info_guid": row_req_guid,
                "file_no": row_fno,
                "owner_name": row_owner,
                "address": row_addr,
                "zone": row_zone,
                "booking_date": row_bdate,
                "unbooking_date": row_udate,
                "status": row_status,
                "record_type": record_type,
                "is_legacy": is_legacy,
                "date_typo": date_typo,
                "map_url": row_map,
            })
            continue

        r_id_toks, r_loc_toks, r_floor_toks = extract_structured_tokens(row_norm_addr)
        r_owner_toks = extract_owner_tokens(row_owner)

        # Component A: Plot / House / Block Identifier Match (0..1)
        id_overlap = q_id_toks & r_id_toks
        id_ratio = (len(id_overlap) / len(q_id_toks)) if q_id_toks else 0.0
        # Exact compound alphanumeric hit (e.g., "b2b10" or "rz42a" matching across punctuation styles)
        strong_compound_hit = any(len(t) >= 4 and any(c.isalpha() for c in t) and any(c.isdigit() for c in t) for t in id_overlap)
        if strong_compound_hit:
            id_ratio = max(id_ratio, 0.95)

        # Component B: Locality / Colony / Street Match (0..1)
        loc_overlap = q_loc_toks & r_loc_toks
        loc_ratio = (len(loc_overlap) / len(q_loc_toks)) if q_loc_toks else 0.0
        # Slight fuzzy boost for minor spelling variations (e.g., "uttamnagar" vs "uttam nagar")
        if q_loc_toks and loc_ratio < 1.0:
            missing_loc = q_loc_toks - loc_overlap
            fuzzy_hits = 0.0
            for ml in missing_loc:
                if any(SequenceMatcher(None, ml, rl).ratio() >= 0.85 for rl in r_loc_toks):
                    fuzzy_hits += 0.85
            loc_ratio = min(1.0, (len(loc_overlap) + fuzzy_hits) / len(q_loc_toks))

        # Component C: Owner Name Match (0..1)
        owner_overlap = q_owner_toks & r_owner_toks
        owner_ratio = (len(owner_overlap) / len(q_owner_toks)) if q_owner_toks else 0.0
        generic_owner = is_generic_mcd_owner(row_owner)

        # Component D: Floor Consistency Bonus/Note
        floor_match = bool(q_floor_toks and (q_floor_toks & r_floor_toks))
        floor_diff = bool(q_floor_toks and r_floor_toks and not floor_match)

        # Weighted Score Calculation (adapts gracefully depending on which inputs the user entered)
        reasons = []
        if q_id_toks and q_loc_toks:
            # Standard full-address credit search: BOTH Plot/ID AND Locality matter heavily
            base_score = 52.0 * id_ratio + 43.0 * loc_ratio
            if id_overlap:
                reasons.append(f"Plot/ID: {', '.join(sorted(id_overlap)[:3])}")
            if loc_overlap:
                reasons.append(f"Locality: {', '.join(sorted(loc_overlap)[:3])}")
            # Guardrail: prevent high score when locality matches completely but Plot/ID is totally wrong
            if not id_overlap and loc_ratio >= 0.8 and owner_ratio < 0.5:
                base_score = min(base_score, 44.0)
            if floor_match:
                base_score += 5.0
                reasons.append("Exact Floor")
            elif floor_diff:
                base_score -= 4.0
                reasons.append("Different Floor")
            if q_owner_toks:
                if owner_ratio >= 0.5:
                    base_score += 18.0 * owner_ratio
                    reasons.append(f"Owner Match ({int(owner_ratio*100)}%)")
                elif generic_owner:
                    reasons.append("MCD lists generic 'Owner/Builder'")
        elif q_loc_toks and not q_id_toks:
            # Colony / locality-only search (possibly + Owner)
            if q_owner_toks:
                base_score = 50.0 * loc_ratio + 50.0 * owner_ratio
                if owner_overlap:
                    reasons.append(f"Owner: {', '.join(sorted(owner_overlap)[:3])}")
            else:
                base_score = 68.0 * loc_ratio
                reasons.append("Colony-Level Match (Enter Plot/H.No. to verify unit)")
            if loc_overlap:
                reasons.append(f"Locality: {', '.join(sorted(loc_overlap)[:4])}")
        elif q_id_toks and not q_loc_toks:
            # Plot/ID-only search (possibly + Owner)
            base_score = 70.0 * id_ratio + (30.0 * owner_ratio if q_owner_toks else 15.0 * id_ratio)
            if id_overlap:
                reasons.append(f"Plot/ID: {', '.join(sorted(id_overlap)[:3])}")
        else:
            # Owner-only search
            base_score = 95.0 * owner_ratio
            if owner_overlap:
                reasons.append(f"Owner: {', '.join(sorted(owner_overlap)[:3])}")

        score = int(round(max(0.0, min(100.0, base_score))))
        if score < 46:
            continue

        # Assign per-row Risk Tier
        if row_status == "ACTIVE BOOKING" and score >= 76:
            row_tier = "RED"
        elif score >= 55 or (row_status == "UNBOOKED" and score >= 70):
            row_tier = "AMBER"
        else:
            row_tier = "LOW"

        scored_matches.append({
            "score": score,
            "risk_tier": row_tier,
            "match_reason": " | ".join(reasons) if reasons else "Fuzzy Token Match",
            "booking_id": row_bid,
            "request_info_guid": row_req_guid,
            "file_no": row_fno,
            "owner_name": row_owner,
            "address": row_addr,
            "zone": row_zone,
            "booking_date": row_bdate,
            "unbooking_date": row_udate,
            "status": row_status,
            "record_type": record_type,
            "is_legacy": is_legacy,
            "date_typo": date_typo,
            "map_url": row_map,
        })

    scored_matches.sort(key=lambda m: (m["score"], 1 if m["status"] == "ACTIVE BOOKING" else 0), reverse=True)
    return _finalize_dedupe_result(scored_matches[:top_k], address_query, colony_query, owner_query, zone_filter)


def _finalize_dedupe_result(
    matches: List[Dict[str, Any]],
    address_query: str,
    colony_query: str,
    owner_query: str,
    zone_filter: str,
) -> Dict[str, Any]:
    prop_desc = ", ".join(p for p in [address_query.strip(), colony_query.strip()] if p) or owner_query.strip() or "Subject Property"

    if not matches:
        return {
            "verdict": "GREEN",
            "headline": "NO MATCH IN ONLINE MCD BOOKED / DEMOLITION LIST",
            "subtext": "Checked across all synced MCD online property booking records. No active or historical booking matched the entered address/owner.",
            "top_score": 0,
            "matches": [],
            "credit_remark": (
                f"MCD Demolition / Booking Dedupe Check ({prop_desc}): No matching unauthorised construction booking "
                f"was found in the Municipal Corporation of Delhi (MCD) online booked/unbooked property database as of {ist_now_str()}. "
                "Note: Online verification does not cover offline MCD ward registers, DDA demolition actions, or Sub-Registrar Book-3 entries; "
                "physical site inspection and legal search remain mandatory."
            ),
        }

    top = matches[0]
    active_reds = [m for m in matches if m["risk_tier"] == "RED" and m["status"] == "ACTIVE BOOKING"]
    if active_reds:
        t0 = active_reds[0]
        return {
            "verdict": "RED",
            "headline": f"HIGH RISK — ACTIVE MCD BOOKING MATCH ({t0['score']}% Match)",
            "subtext": (
                f"Active unauthorised construction booking found (File No.: {t0['file_no']} | "
                f"Booking Date: {t0['booking_date']} | No Unbooking Date). Hold funding / verify MCD demolition & sealing status immediately."
            ),
            "top_score": t0["score"],
            "matches": matches,
            "credit_remark": (
                f"HIGH RISK — MCD Booking Dedupe Alert ({prop_desc}): Potential active unauthorised construction booking matched in MCD online database "
                f"(Match: {t0['score']}%, Booking ID: {t0['booking_id']}, File No.: {t0['file_no']}, Booked On: {t0['booking_date']}, "
                f"Zone: {t0['zone']}, Status: ACTIVE BOOKING / No Unbooking Date, MCD Record Address: '{t0['address']}'). "
                "Recommend holding disbursement subject to physical verification, MCD Zonal Building Dept NOC/Unbooking order, and legal clearance."
            ),
        }

    # Otherwise AMBER (Probable/Fuzzy match or Previously Booked & Unbooked)
    if top["status"] == "UNBOOKED" and top["score"] >= 70:
        headline = f"REVIEW REQUIRED — PREVIOUSLY BOOKED & UNBOOKED ({top['score']}% Match)"
        subtext = (
            f"Matched MCD record (File No.: {top['file_no']}) was booked on {top['booking_date']} and marked UNBOOKED on {top['unbooking_date'] or 'portal'}. "
            "Verify official MCD Unbooking Order & regularized sanction plan before funding."
        )
    else:
        headline = f"REVIEW REQUIRED — PROBABLE / NEARBY MCD BOOKING MATCH ({top['score']}% Match)"
        subtext = (
            f"Found {len(matches)} probable/adjacent booking record(s) in the same locality/plot range (Top: {top['file_no']}, {top['status']}). "
            "Compare exact house/plot/floor numbers against the sale deed before clearing dedupe."
        )

    return {
        "verdict": "AMBER",
        "headline": headline,
        "subtext": subtext,
        "top_score": top["score"],
        "matches": matches,
        "credit_remark": (
            f"REVIEW REQUIRED — MCD Booking Dedupe ({prop_desc}): Probable/historical match identified in MCD online database "
            f"(Top Match: {top['score']}%, Booking ID: {top['booking_id']}, File No.: {top['file_no']}, Status: {top['status']}, "
            f"Booked: {top['booking_date']}, Unbooked: {top['unbooking_date'] or 'NA'}, Zone: {top['zone']}). "
            "Credit / valuation team to verify exact unit/floor match and obtain official MCD Unbooking Order / clearance if applicable."
        ),
    }


def fetch_mcd_documents_live(booking_id: str, request_info_guid: str = "") -> Tuple[List[Dict[str, Any]], Optional[str]]:
    """Queries MCD's live /portal/getbkubkdocuments?regNumber=... JSON API and builds official ViewPdf links."""
    bid = (booking_id or "").strip()
    cert_guid = (request_info_guid or "").strip()
    if not bid:
        return [], "Missing Booking ID."
    try:
        r = requests.get(
            MCD_DOCS_API,
            params={"regNumber": bid},
            headers={
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/128.0.0.0 Safari/537.36",
                "Referer": MCD_PORTAL_URL,
            },
            timeout=15,
            verify=False,
        )
        if r.status_code != 200:
            return [], f"MCD Document API returned HTTP {r.status_code}."
        data = r.json()
        if not isinstance(data, list):
            return [], "No downloadable documents returned by MCD portal for this Booking ID."
        docs = []
        for item in data:
            if not isinstance(item, dict):
                continue
            if item.get("docs_uri") and item.get("isActive"):
                doc_guid = str(item.get("docs_submission_info_guid") or "").strip()
                name = str(
                    item.get("docs_name_en")
                    or item.get("docs_name")
                    or item.get("documentType")
                    or "MCD ORDER PDF"
                ).strip().upper()
                issued = str(item.get("issuedDate") or "").strip()
                doc_no = str(item.get("documentNo") or "").strip()
                qs = urllib.parse.urlencode({"docsUri": doc_guid, "certreqinfoguid": cert_guid})
                docs.append({
                    "name": name,
                    "issued_date": issued,
                    "doc_no": doc_no,
                    "doc_guid": doc_guid,
                    "cert_guid": cert_guid,
                    "view_url": f"{MCD_VIEW_PDF}?{qs}" if (doc_guid and cert_guid) else "",
                })
        if docs and not cert_guid:
            return docs, "PDFs found on MCD, but `request_info_guid` is missing in your current parquet. Re-run `python sync_mcd_bookings.py --workers 3` (or wait for nightly auto-sync) to enable PDF links."
        if not docs:
            if bid.upper().startswith("L-"):
                return docs, f"Legacy MCD booking ({bid}): MCD migrated this pre-Sept-2024 register entry without uploading FIR / Show Cause Notice PDFs online — verify the physical file at the concerned MCD Zonal Building Dept."
            return docs, "MCD portal shows 0 uploaded PDF attachments for this Booking ID (all slots are empty on MCD's server)."
        return docs, None
    except Exception as e:
        return [], f"Could not connect to MCD Document API from server ({type(e).__name__}). Use the Verify on MCD Portal button instead."


def fetch_mcd_pdf_bytes_live(doc_guid: str, cert_guid: str) -> Tuple[Optional[bytes], Optional[str]]:
    """Fetches official MCD order PDF bytes server-side with Referer & SSL handling."""
    if not doc_guid or not cert_guid:
        return None, "Missing docsUri or certreqinfoguid."
    try:
        r = requests.get(
            MCD_VIEW_PDF,
            params={"docsUri": doc_guid.strip(), "certreqinfoguid": cert_guid.strip()},
            headers={
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/128.0.0.0 Safari/537.36",
                "Referer": MCD_PORTAL_URL,
                "Accept": "application/pdf,*/*",
            },
            timeout=30,
            verify=False,
        )
        ctype = (r.headers.get("Content-Type") or "").lower()
        if r.status_code == 200 and (r.content[:4] == b"%PDF" or "pdf" in ctype or "octet-stream" in ctype):
            return r.content, None
        return None, f"MCD ViewPdf returned HTTP {r.status_code} ({ctype or 'non-PDF'}). Try the direct MCD Link button instead."
    except Exception as e:
        return None, f"PDF fetch failed ({type(e).__name__}). Try the direct MCD Link button instead."


def _build_remark_card_html(remark_text: str) -> Tuple[str, int]:
    """Builds the dark slate Credit Remark card matching the VS Code Uvicorn UI, with working Copy button."""
    safe_txt = html_lib.escape(remark_text or "")
    # Estimate iframe height cleanly so no text gets clipped and no scrollbar shows
    approx_lines = max(3, (len(remark_text or "") + 118) // 122)
    height_px = max(118, min(260, 56 + approx_lines * 21))
    card_html = f"""<!DOCTYPE html>
<html>
<head>
  <meta charset="utf-8" />
  <style>
    * {{ box-sizing: border-box; margin: 0; padding: 0; }}
    body {{ font-family: system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; background: transparent; padding: 2px 0; }}
    .card {{
      background: #0f172a;
      color: #f1f5f9;
      border-radius: 14px;
      padding: 14px 18px;
      box-shadow: 0 2px 6px rgba(15, 23, 42, 0.14);
    }}
    .hdr {{
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      margin-bottom: 9px;
    }}
    .lbl {{
      font-size: 10.5px;
      font-weight: 800;
      text-transform: uppercase;
      letter-spacing: 0.04em;
      color: #fcd34d;
    }}
    .copy-btn {{
      background: #4f46e5;
      color: #ffffff;
      border: none;
      border-radius: 7px;
      padding: 5px 12px;
      font-size: 11px;
      font-weight: 700;
      cursor: pointer;
      transition: background 0.15s ease;
      white-space: nowrap;
    }}
    .copy-btn:hover {{ background: #6366f1; }}
    .body {{
      font-size: 12.5px;
      line-height: 1.55;
      color: #f1f5f9;
      word-wrap: break-word;
    }}
  </style>
</head>
<body>
  <div class="card">
    <div class="hdr">
      <span class="lbl">Standard Credit / Valuation Dedupe Remark</span>
      <button id="copyBtn" class="copy-btn" onclick="copyRemark()">Copy Remark</button>
    </div>
    <div id="remarkBody" class="body">{safe_txt}</div>
  </div>
  <textarea id="fallbackTa" style="position:fixed;top:-9999px;left:-9999px;opacity:0;" readonly>{safe_txt}</textarea>
  <script>
    function setCopied() {{
      var b = document.getElementById("copyBtn");
      b.textContent = "Copied!";
      b.style.background = "#059669";
      setTimeout(function() {{ b.textContent = "Copy Remark"; b.style.background = "#4f46e5"; }}, 1700);
    }}
    function fallbackCopy(txt) {{
      var ta = document.getElementById("fallbackTa");
      ta.value = txt;
      ta.select();
      ta.setSelectionRange(0, txt.length);
      try {{ document.execCommand("copy"); setCopied(); }} catch (e) {{}}
    }}
    function copyRemark() {{
      var txt = document.getElementById("remarkBody").innerText;
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(txt).then(setCopied).catch(function() {{ fallbackCopy(txt); }});
      }} else {{
        fallbackCopy(txt);
      }}
    }}
  </script>
</body>
</html>"""
    return card_html, height_px


def _keyed_container(key_name: str):
    """Uses st.container(key=...) on Streamlit >= 1.39 for scoped CSS, falling back cleanly on older builds."""
    try:
        return st.container(key=key_name)
    except TypeError:
        return st.container()


def render_dedupe_certificate_jpg(
    query_addr: str,
    query_colony: str,
    query_owner: str,
    query_zone: str,
    case_ref: str,
    res: Dict[str, Any],
    sync_meta: Dict[str, Any],
) -> bytes:
    """Generates a crisp, report-ready JPEG Credit Dedupe Verification Slip."""
    w, h = 1150, 720
    img = Image.new("RGB", (w, h), (255, 255, 255))
    draw = ImageDraw.Draw(img)

    def _fnt(sz, bold=False):
        paths = (
            ["C:/Windows/Fonts/arialbd.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"]
            if bold
            else ["C:/Windows/Fonts/arial.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"]
        )
        for p in paths:
            if os.path.exists(p):
                try:
                    return ImageFont.truetype(p, sz)
                except Exception:
                    pass
        return ImageFont.load_default()

    f_title = _fnt(22, True)
    f_sub = _fnt(13, False)
    f_h2 = _fnt(17, True)
    f_bold = _fnt(14, True)
    f_body = _fnt(13, False)
    f_sm = _fnt(11, False)

    # Dark Navy Header
    draw.rectangle([0, 0, w, 82], fill=(15, 23, 42))
    draw.text((28, 16), "DILLIGENZ — DELHI MCD DEMOLITION & BOOKING DEDUPE CERTIFICATE", fill=(255, 255, 255), font=f_title)
    draw.text(
        (28, 48),
        f"Source: Municipal Corporation of Delhi (MCD Online Booking/Unbooking Database)   |   Total Indexed: {sync_meta.get('total_records', 0):,}   |   MCD Synced: {sync_meta.get('last_synced_ist', 'NA')}",
        fill=(203, 213, 225),
        font=f_sub,
    )

    # Verdict Box
    v = res["verdict"]
    if v == "RED":
        v_bg, v_bd, v_fg = (255, 228, 230), (225, 29, 72), (136, 19, 55)
    elif v == "AMBER":
        v_bg, v_bd, v_fg = (254, 243, 199), (217, 119, 6), (120, 53, 15)
    else:
        v_bg, v_bd, v_fg = (209, 250, 229), (5, 150, 105), (6, 78, 59)

    draw.rounded_rectangle([28, 100, w - 28, 182], radius=10, fill=v_bg, outline=v_bd, width=2)
    draw.text((46, 114), res["headline"][:92], fill=v_fg, font=f_h2)
    draw.text((46, 144), res["subtext"][:135], fill=v_fg, font=f_body)

    # Search Parameters Box
    draw.rounded_rectangle([28, 198, w - 28, 296], radius=10, fill=(248, 250, 252), outline=(203, 213, 225), width=1)
    draw.text((46, 208), f"Case / LAN Ref: {case_ref or 'NA'}     |     Checked On: {ist_now_str()}     |     Zone Filter: {query_zone}", fill=(15, 23, 42), font=f_bold)
    draw.text((46, 236), f"Searched Address : {(query_addr + ' ' + query_colony).strip()[:108] or 'NA'}", fill=(30, 41, 59), font=f_body)
    draw.text((46, 262), f"Borrower / Owner : {query_owner or 'Not Provided'}", fill=(30, 41, 59), font=f_body)

    # Top Matches Table (up to 5 rows)
    y = 316
    draw.text((28, y), "TOP MATCHED MCD BOOKING RECORDS (UP TO 5 SHOWN)", fill=(15, 23, 42), font=f_bold)
    y += 26
    draw.rectangle([28, y, w - 28, y + 28], fill=(30, 41, 59))
    draw.text((38, y + 6), "Score", fill=(255, 255, 255), font=f_sm)
    draw.text((92, y + 6), "Status", fill=(255, 255, 255), font=f_sm)
    draw.text((210, y + 6), "Booking File No. / ID", fill=(255, 255, 255), font=f_sm)
    draw.text((420, y + 6), "Booked / Unbooked", fill=(255, 255, 255), font=f_sm)
    draw.text((575, y + 6), "MCD Owner & Address", fill=(255, 255, 255), font=f_sm)
    y += 32

    if not res["matches"]:
        draw.text((42, y + 12), "No matching unauthorised construction booking records found in MCD online database.", fill=(5, 150, 105), font=f_bold)
        y += 45
    else:
        for m in res["matches"][:5]:
            row_bg = (255, 241, 242) if m["status"] == "ACTIVE BOOKING" else (248, 250, 252)
            draw.rectangle([28, y, w - 28, y + 48], fill=row_bg, outline=(226, 232, 240))
            draw.text((38, y + 14), f"{m['score']}%", fill=(15, 23, 42), font=f_bold)
            st_col = (185, 28, 28) if m["status"] == "ACTIVE BOOKING" else (180, 83, 9)
            draw.text((92, y + 14), m["status"], fill=st_col, font=f_sm)
            draw.text((210, y + 7), m["file_no"][:28], fill=(15, 23, 42), font=f_sm)
            draw.text((210, y + 25), f"ID: {m['booking_id']}", fill=(71, 85, 105), font=f_sm)
            draw.text((420, y + 7), f"B: {m['booking_date'] or 'NA'}", fill=(15, 23, 42), font=f_sm)
            draw.text((420, y + 25), f"U: {m['unbooking_date'] or 'Active'}", fill=(71, 85, 105), font=f_sm)
            draw.text((575, y + 7), f"{m['owner_name'][:34]} ({m['zone']})", fill=(15, 23, 42), font=f_sm)
            draw.text((575, y + 25), m["address"][:72], fill=(51, 65, 85), font=f_sm)
            y += 52

    # Footer Disclaimer
    draw.line([(28, h - 68), (w - 28, h - 68)], fill=(203, 213, 225), width=1)
    draw.text(
        (28, h - 56),
        "Credit & Valuation Disclaimer: Automated dedupe against MCD's public online booking register (mcdonline.nic.in). Does not cover offline",
        fill=(100, 116, 139),
        font=f_sm,
    )
    draw.text(
        (28, h - 38),
        "MCD ward registers, DDA/NDMC/Cantonment Board actions, or Sub-Registrar Book-3 red entries. Independent legal & site verification remains mandatory.",
        fill=(100, 116, 139),
        font=f_sm,
    )

    buf = io.BytesIO()
    img.save(buf, format="JPEG", quality=92)
    return buf.getvalue()


# ================= MODERN STREAMLIT UI =================
st.markdown(
    """
    <style>
      .stApp { background-color: #f1f5f9 !important; }
      header[data-testid="stHeader"] { background: transparent !important; }
      .block-container {
        padding-top: 0.7rem !important;
        padding-bottom: 1.5rem !important;
        padding-left: 1.6rem !important;
        padding-right: 1.6rem !important;
        max-width: 1420px !important;
      }
      .hero-bar {
        background: #0f172a; color: #ffffff; padding: 16px 24px; border-radius: 14px;
        margin-bottom: 14px; display: flex; flex-wrap: wrap; align-items: center;
        justify-content: space-between; gap: 10px; box-shadow: 0 4px 12px rgba(15, 23, 42, 0.14);
      }
      .hero-title { font-size: 19px; font-weight: 800; letter-spacing: -0.01em; margin: 0; }
      .hero-sub { font-size: 12px; color: #cbd5e1; margin-top: 3px; }
      .hero-tag { background: #dc2626; color: #fff; font-size: 11px; font-weight: 800; padding: 6px 13px; border-radius: 10px; }
      .kpi-row { display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; margin-bottom: 14px; }
      .kpi-pill { display: inline-flex; padding: 4px 12px; border-radius: 999px; font-size: 11px; font-weight: 700; }
      .kpi-ok { background: #d1fae5; color: #065f46; border: 1px solid #6ee7b7; }
      .kpi-red { background: #ffe4e6; color: #9f1239; border: 1px solid #fda4af; }
      .kpi-blue { background: #e0e7ff; color: #1e3a8a; border: 1px solid #a5b4fc; }
      div[data-testid="stVerticalBlockBorderWrapper"] {
        background: #ffffff !important; border-radius: 16px !important;
        border: 1px solid #e2e8f0 !important; box-shadow: 0 1px 4px rgba(15, 23, 42, 0.05) !important;
      }
      div[data-testid="stFormSubmitButton"] > button {
        background-color: #0f172a !important; color: #ffffff !important; border: none !important;
        border-radius: 10px !important; font-weight: 700 !important; height: 42px !important;
      }
      div[data-testid="stFormSubmitButton"] > button:hover { background-color: #4338ca !important; }
      div[data-testid="stDownloadButton"] > button {
        background-color: #059669 !important; color: #ffffff !important; border: none !important;
        border-radius: 12px !important; font-weight: 700 !important; font-size: 12.5px !important;
        min-height: 38px !important; height: 38px !important; padding: 0 18px !important;
        white-space: nowrap !important;
      }
      div[data-testid="stDownloadButton"] > button:hover { background-color: #047857 !important; }

      /* Action buttons row: outlined white "Verify on MCD Portal" matching Uvicorn UI */
      .st-key-mcd_action_row div[data-testid="stLinkButton"] > a {
        background-color: #ffffff !important; color: #334155 !important;
        border: 1px solid #cbd5e1 !important; border-radius: 12px !important;
        font-weight: 700 !important; font-size: 12.5px !important;
        min-height: 38px !important; height: 38px !important; padding: 0 18px !important;
        white-space: nowrap !important; text-decoration: none !important;
      }
      .st-key-mcd_action_row div[data-testid="stLinkButton"] > a:hover {
        background-color: #f8fafc !important; border-color: #94a3b8 !important;
      }

      /* Scoped styling for the crisp VS Code-style Matched MCD Records table */
      .st-key-mcd_match_table [data-testid="stVerticalBlock"] {
        gap: 0rem !important;
      }
      .st-key-mcd_match_table [data-testid="stHorizontalBlock"] {
        padding: 9px 4px 8px 4px !important;
        border-bottom: 1px solid #f1f5f9 !important;
        align-items: flex-start !important;
        gap: 0.65rem !important;
      }
      .st-key-mcd_match_table [data-testid="stHorizontalBlock"]:hover {
        background-color: #f8fafc !important;
      }
      .st-key-mcd_match_table .stMarkdown p {
        margin-bottom: 0 !important;
      }
      .st-key-mcd_match_table div.stButton > button {
        background-color: #0f172a !important; color: #ffffff !important;
        border: none !important; border-radius: 9px !important;
        padding: 0 12px !important; min-height: 29px !important; height: 29px !important;
        font-size: 11px !important; font-weight: 700 !important;
        white-space: nowrap !important;
      }
      .st-key-mcd_match_table div.stButton > button:hover {
        background-color: #4f46e5 !important; color: #ffffff !important;
      }
      .mcd-tbl-hdr {
        border-bottom: 2px solid #cbd5e1; padding: 0 4px 7px 4px; margin-top: 4px;
        font-size: 10.5px; font-weight: 800; color: #64748b;
        text-transform: uppercase; letter-spacing: 0.03em;
      }
      .mcd-tbl-cell { font-size: 12px; line-height: 1.4; color: #1e293b; word-wrap: break-word; }
      .mcd-risk-pill {
        display: inline-block; padding: 3px 9px; border-radius: 999px;
        font-size: 10.5px; font-weight: 800; color: #ffffff; white-space: nowrap;
      }
      .mcd-src-tag {
        display: inline-block; margin-top: 3px; padding: 1px 6px; border-radius: 4px;
        font-size: 9px; font-weight: 700; letter-spacing: 0.01em;
      }
    </style>
    """,
    unsafe_allow_html=True,
)

st.markdown(
    """
    <div class="hero-bar">
      <div>
        <div class="hero-title">Delhi MCD Demolition &amp; Property Booking Dedupe Portal</div>
        <div class="hero-sub">Pre-Funding Credit &amp; Valuation Dedupe &bull; Address, Plot/Block, Owner Name &amp; File No. Search &bull; Auto-Synced from MCD Online</div>
      </div>
      <div class="hero-tag">Dilligenz Credit &amp; Risk</div>
    </div>
    """,
    unsafe_allow_html=True,
)


# --- TEAM ACCESS PIN GATE (CONFIGURED VIA STREAMLIT SECRETS: TEAM_PIN) ---
def _get_configured_pins() -> List[str]:
    raw_secret = ""
    try:
        if "TEAM_PIN" in st.secrets:
            raw_secret = str(st.secrets["TEAM_PIN"])
        elif "APP_PASSWORD" in st.secrets:
            raw_secret = str(st.secrets["APP_PASSWORD"])
    except Exception:
        raw_secret = ""
    if not raw_secret:
        raw_secret = os.environ.get("TEAM_PIN", "") or os.environ.get("APP_PASSWORD", "")
    return [p.strip() for p in raw_secret.split(",") if p.strip()]


def _verify_pin_value(entered: str, valid_pins: List[str]) -> bool:
    cand = (entered or "").strip()
    if not cand:
        return False
    return any(hmac.compare_digest(cand, vp) for vp in valid_pins)


def enforce_team_pin_gate() -> bool:
    """
    Locks the public Streamlit Cloud URL behind a Team PIN set in Streamlit Secrets (`TEAM_PIN`).
    If no `TEAM_PIN` secret is configured (e.g., local testing), allows access seamlessly.
    Returns True if PIN protection is active and authenticated, False if running unlocked.
    """
    valid_pins = _get_configured_pins()
    if not valid_pins:
        return False

    if st.session_state.get("team_pin_authed") is True:
        with st.sidebar:
            st.success("Team Access: Unlocked")
            if st.button("🔒 Lock / Sign Out", use_container_width=True):
                st.session_state["team_pin_authed"] = False
                st.session_state.pop("last_single_dedupe", None)
                st.rerun()
        return True

    _, mid_col, _ = st.columns([1.2, 1.4, 1.2])
    with mid_col:
        with st.container(border=True):
            st.markdown("### 🔐 Dilligenz Team Access Required")
            st.caption("Enter your internal Team PIN to access the Delhi MCD Demolition & Booking Dedupe Portal.")
            with st.form("team_pin_login_form", border=False):
                entered_pin = st.text_input(
                    "Team PIN / Password",
                    type="password",
                    placeholder="Enter Team PIN...",
                )
                unlock_clicked = st.form_submit_button("Unlock Portal", use_container_width=True)

            if unlock_clicked:
                if _verify_pin_value(entered_pin, valid_pins):
                    st.session_state["team_pin_authed"] = True
                    st.rerun()
                else:
                    st.error("Incorrect Team PIN. Please check with your team lead and try again.")
    st.stop()


_pin_active = enforce_team_pin_gate()

pq_path = find_file(PARQUET_CANDIDATES)
meta_path = find_file(META_CANDIDATES)

if not pq_path:
    st.error(
        "MCD dataset (`data/mcd_bookings.parquet`) not found yet. "
        "Run `python sync_mcd_bookings.py --workers 3` in your folder first to download all 12 MCD zones."
    )
    st.stop()

db = load_mcd_database(pq_path, os.path.getmtime(pq_path))
meta = load_sync_meta(meta_path, db["df"])

st.markdown(
    f"""
    <div class="kpi-row">
      <span class="kpi-pill kpi-blue">Total MCD Records: {meta.get('total_records', 0):,} ({meta.get('zones_synced', 0)}/12 Zones)</span>
      <span class="kpi-pill kpi-red">Active Bookings: {meta.get('active_bookings', 0):,}</span>
      <span class="kpi-pill kpi-ok">Unbooked: {meta.get('unbooked_records', 0):,}</span>
      <span class="kpi-pill kpi-ok">Last Synced: {_esc(meta.get('last_synced_ist', 'NA'))}</span>
      <span class="kpi-pill kpi-blue">Latest MCD Booking Date: {_esc(meta.get('latest_booking_date', 'NA'))}</span>
    </div>
    """,
    unsafe_allow_html=True,
)

tab_single, tab_batch, tab_stats = st.tabs([
    "🔍 Single Property Dedupe Check",
    "📊 Batch Excel / CSV Dedupe (Credit Login Sheet)",
    "📈 MCD Zone Coverage & Latest Bookings",
])


# --- OFFICIAL MCD ORDER PDF MODAL (MATCHES UVICORN POPUP) ---
def _render_pdf_modal_body(bid: str, fno: str, req_guid: str):
    st.markdown(f"<div style='font-size:12px;color:#475569;margin-bottom:8px;'>Booking ID: <code>{_esc(bid)}</code> &nbsp;&bull;&nbsp; File No.: <code>{_esc(fno)}</code></div>", unsafe_allow_html=True)
    with st.spinner(f"Querying live MCD server for Booking ID {bid}..."):
        docs, err = fetch_mcd_documents_live(bid, req_guid)
    if err and not docs:
        st.warning(err)
        st.link_button("Open Official MCD Portal", MCD_PORTAL_URL, use_container_width=False)
        return
    if err:
        st.warning(err)
    for d_idx, d_item in enumerate(docs):
        meta_parts = []
        if d_item.get("issued_date"):
            meta_parts.append(f"Issued: {_esc(d_item['issued_date'])}")
        if d_item.get("doc_no"):
            meta_parts.append(f"Doc No.: {_esc(d_item['doc_no'])}")
        sub_html = f"<div style='font-size:11px;color:#64748b;margin-top:2px;'>{' &bull; '.join(meta_parts)}</div>" if meta_parts else ""
        with st.container(border=True):
            c_info, c_act1, c_act2 = st.columns([2.6, 1.15, 1.15], vertical_alignment="center")
            with c_info:
                st.markdown(f"<div style='font-size:12.5px;font-weight:800;color:#0f172a;'>{_esc(d_item['name'])}</div>{sub_html}", unsafe_allow_html=True)
            if d_item.get("view_url"):
                with c_act1:
                    st.link_button("Open MCD Link", d_item["view_url"], use_container_width=True)
                with c_act2:
                    if st.button("Fetch PDF", key=f"dlg_fetch_{bid}_{d_idx}", use_container_width=True):
                        with st.spinner("Downloading PDF..."):
                            pdf_bytes, pdf_err = fetch_mcd_pdf_bytes_live(d_item["doc_guid"], d_item["cert_guid"])
                        if pdf_bytes:
                            st.download_button(
                                "Save PDF",
                                data=pdf_bytes,
                                file_name=f"MCD_{re.sub(r'[^A-Za-z0-9_-]', '_', d_item['name'])}_{bid}.pdf",
                                mime="application/pdf",
                                key=f"dlg_save_{bid}_{d_idx}",
                                use_container_width=True,
                            )
                        else:
                            st.error(pdf_err)
            else:
                with c_act1:
                    st.caption("Re-sync needed")


if hasattr(st, "dialog"):
    @st.dialog("Official MCD Booking / Demolition Order PDFs", width="large")
    def show_mcd_pdf_dialog(bid: str, fno: str, req_guid: str):
        _render_pdf_modal_body(bid, fno, req_guid)
else:
    def show_mcd_pdf_dialog(bid: str, fno: str, req_guid: str):
        st.session_state["inline_pdf_modal"] = (bid, fno, req_guid)


# ================= TAB 1: SINGLE PROPERTY DEDUPE =================
with tab_single:
    with st.container(border=True):
        with st.form("single_dedupe_form", border=False):
            r1c1, r1c2, r1c3 = st.columns([2.5, 1.4, 1.3], gap="small")
            with r1c1:
                addr_in = st.text_input(
                    "Property Address (Plot / H.No. / Block / Floor / Street)",
                    placeholder="e.g., H.No. B-2B/10, 2nd Floor, Kiran Garden, Uttam Nagar",
                )
            with r1c2:
                colony_in = st.text_input(
                    "Colony / Locality (Optional)",
                    placeholder="e.g., Uttam Nagar / Jamia Nagar",
                )
            with r1c3:
                zone_in = st.selectbox("MCD Zone Filter", ["ALL ZONES"] + db["zones"], index=0)

            r2c1, r2c2, r2c3, r2c4 = st.columns([1.6, 1.4, 1.1, 1.1], gap="small")
            with r2c1:
                owner_in = st.text_input("Borrower / Owner Name (Optional)", placeholder="e.g., Zeeshan Haider")
            with r2c2:
                file_in = st.text_input("Booking File No. / Booking ID (Optional)", placeholder="e.g., 469/B/UC or 241226...")
            with r2c3:
                lan_in = st.text_input("Case / LAN Ref (For Audit Slip)", placeholder="e.g., LAN-2026-8841")
            with r2c4:
                st.write("")
                st.write("")
                run_single = st.form_submit_button("Run Dedupe Check", use_container_width=True)

        st.caption(
            "Tip: MCD field staff often record Owner Name as 'OWNER / BUILDER'. Always enter the **Plot/House No. + Colony** "
            "for highest accuracy — Owner Name boosts exact hits without hiding address matches."
        )

    if run_single:
        t0 = time.time()
        res = search_mcd_dedupe(
            db=db,
            address_query=addr_in,
            colony_query=colony_in,
            owner_query=owner_in,
            file_or_id_query=file_in,
            zone_filter=zone_in,
            top_k=30,
        )
        res["elapsed_ms"] = int((time.time() - t0) * 1000)
        res["query"] = {
            "addr": addr_in, "colony": colony_in, "owner": owner_in,
            "file": file_in, "zone": zone_in, "lan": lan_in,
        }
        st.session_state["last_single_dedupe"] = res

    res = st.session_state.get("last_single_dedupe")
    if res and res["verdict"] != "EMPTY":
        q = res["query"]
        v = res["verdict"]
        if v == "RED":
            v_bg, v_bd, v_fg = "#ffe4e6", "#e11d48", "#881337"
        elif v == "AMBER":
            v_bg, v_bd, v_fg = "#fef3c7", "#d97706", "#78350f"
        else:
            v_bg, v_bd, v_fg = "#d1fae5", "#059669", "#064e3b"

        with st.container(border=True):
            st.markdown(
                f"""
                <div style="background:{v_bg};border:1.5px solid {v_bd};color:{v_fg};border-radius:12px;padding:15px 18px;margin-bottom:12px;">
                  <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;">
                    <span style="font-size:11px;font-weight:800;text-transform:uppercase;letter-spacing:0.04em;">Credit Dedupe Verdict</span>
                    <span style="font-size:11px;font-weight:700;opacity:0.85;">Searched {meta.get('total_records', 0):,} MCD records in {res['elapsed_ms']} ms</span>
                  </div>
                  <div style="font-size:18px;font-weight:800;margin-top:4px;">{_esc(res['headline'])}</div>
                  <div style="font-size:12.5px;margin-top:5px;line-height:1.45;">{_esc(res['subtext'])}</div>
                </div>
                """,
                unsafe_allow_html=True,
            )

            # Dark Slate Credit Remark Card with working Copy Remark button (exact match to VS Code Uvicorn UI)
            remark_html, remark_h = _build_remark_card_html(res["credit_remark"])
            components.html(remark_html, height=remark_h, scrolling=False)

            cert_bytes = render_dedupe_certificate_jpg(
                query_addr=q["addr"], query_colony=q["colony"], query_owner=q["owner"],
                query_zone=q["zone"], case_ref=q["lan"], res=res, sync_meta=meta,
            )
            safe_lan = re.sub(r"[^A-Za-z0-9_-]", "_", q["lan"] or "Property")

            # Left-aligned Emerald Download Button + Outlined Verify on MCD Portal Button
            with _keyed_container("mcd_action_row"):
                b1, b2, _ = st.columns([1.85, 1.45, 4.7], gap="small")
                with b1:
                    st.download_button(
                        "Download Dedupe Audit Slip (.JPG)",
                        data=cert_bytes,
                        file_name=f"MCD_Dedupe_{safe_lan}_{v}.jpg",
                        mime="image/jpeg",
                        use_container_width=True,
                    )
                with b2:
                    st.link_button("Verify on MCD Portal", MCD_PORTAL_URL, use_container_width=True)

            # Inline fallback PDF box (only used on older Streamlit < 1.37 without st.dialog)
            if not hasattr(st, "dialog") and st.session_state.get("inline_pdf_modal"):
                ib, ifn, ig = st.session_state["inline_pdf_modal"]
                with st.container(border=True):
                    _hc1, _hc2 = st.columns([5, 1])
                    _hc1.markdown("**Official MCD Booking / Demolition Order PDFs**")
                    if _hc2.button("Close", key="close_inline_pdf"):
                        st.session_state.pop("inline_pdf_modal", None)
                        st.rerun()
                    _render_pdf_modal_body(ib, ifn, ig)

            # Matched MCD Records Table — Matching VS Code / Uvicorn 6-Column Layout
            if res["matches"]:
                st.markdown(
                    f'<div style="font-size:12.5px;font-weight:800;text-transform:uppercase;color:#1e293b;'
                    f'letter-spacing:0.03em;margin:14px 0 6px 0;">Matched MCD Records ({len(res["matches"])} found)</div>',
                    unsafe_allow_html=True,
                )

                # Table Column Widths matching Image 2 (no cutoff, full wrapped address, inline Order PDF button)
                COL_SPEC = [0.92, 1.35, 1.98, 1.25, 3.60, 0.90]
                with _keyed_container("mcd_match_table"):
                    hdr_cols = st.columns(COL_SPEC)
                    for hc, htxt, align in zip(
                        hdr_cols,
                        ["RISK", "STATUS & DATE", "FILE NO. / ID", "MCD OWNER", "MCD RECORDED ADDRESS", "DOCS"],
                        ["left", "left", "left", "left", "left", "right"],
                    ):
                        hc.markdown(
                            f'<div class="mcd-tbl-hdr" style="text-align:{align};">{htxt}</div>',
                            unsafe_allow_html=True,
                        )

                    for idx_m, m in enumerate(res["matches"]):
                        rc = st.columns(COL_SPEC)
                        tier = m["risk_tier"]
                        pill_bg = "#e11d48" if tier == "RED" else ("#f59e0b" if tier == "AMBER" else "#64748b")
                        is_active = m["status"] == "ACTIVE BOOKING"
                        st_col = "#be123c" if is_active else "#047857"
                        typo_html = ' <span style="color:#b45309;font-weight:700;">(MCD date typo)</span>' if m.get("date_typo") else ""
                        ub_html = f'<br>U: {_esc(m["unbooking_date"])}' if m.get("unbooking_date") else ""
                        is_leg = m.get("is_legacy", str(m.get("booking_id", "")).upper().startswith("L-"))
                        src_badge = (
                            '<span class="mcd-src-tag" style="background:#e2e8f0;color:#475569;">LEGACY (Offline FIR/SCN)</span>'
                            if is_leg
                            else '<span class="mcd-src-tag" style="background:#e0f2fe;color:#0369a1;">DIGITAL PORTAL</span>'
                        )

                        # Col 1: Risk Pill
                        rc[0].markdown(
                            f'<span class="mcd-risk-pill" style="background:{pill_bg};">{_esc(tier)} {m["score"]}%</span>',
                            unsafe_allow_html=True,
                        )
                        # Col 2: Status & Dates
                        rc[1].markdown(
                            f'<div class="mcd-tbl-cell">'
                            f'<div style="font-weight:800;color:{st_col};font-size:11.5px;">{_esc(m["status"])}</div>'
                            f'<div style="font-size:10.5px;color:#64748b;margin-top:1px;">B: {_esc(m["booking_date"] or "NA")}{typo_html}{ub_html}</div>'
                            f'</div>',
                            unsafe_allow_html=True,
                        )
                        # Col 3: File No. / ID + Legacy vs Digital Badge
                        rc[2].markdown(
                            f'<div class="mcd-tbl-cell" style="font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;">'
                            f'<div style="font-weight:700;color:#0f172a;font-size:11px;">{_esc(m["file_no"])}</div>'
                            f'<div style="font-size:10px;color:#64748b;margin-top:1px;">ID: {_esc(m["booking_id"])}</div>'
                            f'{src_badge}'
                            f'</div>',
                            unsafe_allow_html=True,
                        )
                        # Col 4: Owner Name
                        rc[3].markdown(
                            f'<div class="mcd-tbl-cell" style="font-weight:700;color:#1e293b;font-size:11.5px;">{_esc(m["owner_name"])}</div>',
                            unsafe_allow_html=True,
                        )
                        # Col 5: Full Wrapped Address + Indigo Zone/Match Basis subtitle
                        rc[4].markdown(
                            f'<div class="mcd-tbl-cell">'
                            f'<div style="color:#334155;font-size:12px;">{_esc(m["address"])}</div>'
                            f'<div style="font-size:10.5px;color:#4338ca;font-weight:600;margin-top:2px;">{_esc(m["zone"])} &bull; {_esc(m["match_reason"])}</div>'
                            f'</div>',
                            unsafe_allow_html=True,
                        )
                        # Col 6: Inline Dark Navy Order PDF Button
                        with rc[5]:
                            if st.button("Order PDF", key=f"pdf_btn_{idx_m}_{m['booking_id']}", use_container_width=True):
                                show_mcd_pdf_dialog(m["booking_id"], m["file_no"], m.get("request_info_guid", ""))
            else:
                st.success("Clean check — zero matching unauthorised construction records found in the synced MCD online database.")
    elif res and res["verdict"] == "EMPTY":
        st.warning("Enter at least an Address, Colony, Owner Name, or Booking File Number to run dedupe.")

# ================= TAB 2: BATCH EXCEL / CSV DEDUPE =================
with tab_batch:
    with st.container(border=True):
        st.subheader("Bulk Credit Login Sheet Dedupe (Upload Excel / CSV)")
        st.caption(
            "Upload your daily case tracker (.xlsx or .csv). The engine checks every case against all "
            f"{meta.get('total_records', 0):,} MCD bookings and returns an annotated Excel sheet with RED / AMBER / GREEN risk flags."
        )
        up_file = st.file_uploader("Upload Excel (.xlsx) or CSV (.csv)", type=["xlsx", "csv"])
        if up_file is not None:
            try:
                batch_df = pd.read_csv(up_file) if up_file.name.lower().endswith(".csv") else pd.read_excel(up_file)
            except Exception as e:
                st.error(f"Could not read file: {e}")
                batch_df = None

            if batch_df is not None and not batch_df.empty:
                st.info(f"Loaded **{len(batch_df):,}** rows and **{len(batch_df.columns)}** columns.")
                cols_list = ["(None)"] + list(batch_df.columns)

                def _guess_col(keywords):
                    for idx_c, c in enumerate(cols_list):
                        if any(k in str(c).lower() for k in keywords):
                            return idx_c
                    return 0

                mc1, mc2, mc3, mc4 = st.columns(4)
                addr_col = mc1.selectbox("Address Column *", cols_list, index=_guess_col(["address", "property", "location", "site"]))
                col_col = mc2.selectbox("Colony / Locality Column (Optional)", cols_list, index=_guess_col(["colony", "locality", "area"]))
                own_col = mc3.selectbox("Borrower / Owner Column (Optional)", cols_list, index=_guess_col(["owner", "borrower", "applicant", "customer", "name"]))
                zn_col = mc4.selectbox("MCD Zone Column (Optional)", cols_list, index=_guess_col(["zone"]))

                if st.button("Run Bulk Dedupe on All Rows", type="primary"):
                    if addr_col == "(None)" and own_col == "(None)":
                        st.error("Select at least an Address column or Owner Name column.")
                    else:
                        prog = st.progress(0, text="Running MCD dedupe...")
                        out_rows = []
                        total_b = len(batch_df)
                        for i, (_, r) in enumerate(batch_df.iterrows()):
                            a_v = str(r[addr_col]) if addr_col != "(None)" and pd.notna(r[addr_col]) else ""
                            c_v = str(r[col_col]) if col_col != "(None)" and pd.notna(r[col_col]) else ""
                            o_v = str(r[own_col]) if own_col != "(None)" and pd.notna(r[own_col]) else ""
                            z_v = str(r[zn_col]) if zn_col != "(None)" and pd.notna(r[zn_col]) else "ALL ZONES"
                            if z_v.upper() not in [z.upper() for z in db["zones"]]:
                                z_v = "ALL ZONES"

                            res_i = search_mcd_dedupe(db, a_v, c_v, o_v, "", z_v, top_k=3)
                            top_m = res_i["matches"][0] if res_i["matches"] else {}
                            out_rows.append({
                                "MCD_Risk_Verdict": res_i["verdict"],
                                "Match_Score_Pct": res_i.get("top_score", 0),
                                "Booking_Status": top_m.get("status", "CLEAN"),
                                "Booking_ID": top_m.get("booking_id", ""),
                                "Booking_File_No": top_m.get("file_no", ""),
                                "Booking_Date": top_m.get("booking_date", ""),
                                "Unbooking_Date": top_m.get("unbooking_date", ""),
                                "MCD_Owner_Name": top_m.get("owner_name", ""),
                                "Matched_MCD_Address": top_m.get("address", ""),
                                "MCD_Zone": top_m.get("zone", ""),
                                "Credit_Dedupe_Remark": res_i.get("credit_remark", ""),
                            })
                            if (i + 1) % 10 == 0 or (i + 1) == total_b:
                                prog.progress((i + 1) / total_b, text=f"Checked {i + 1}/{total_b} properties...")

                        res_df = pd.concat([batch_df.reset_index(drop=True), pd.DataFrame(out_rows)], axis=1)
                        k1, k2, k3 = st.columns(3)
                        k1.metric("🔴 HIGH RISK (Active Booking)", int((res_df["MCD_Risk_Verdict"] == "RED").sum()))
                        k2.metric("🟠 REVIEW REQUIRED (Probable/Unbooked)", int((res_df["MCD_Risk_Verdict"] == "AMBER").sum()))
                        k3.metric("🟢 CLEAN (No Online Match)", int((res_df["MCD_Risk_Verdict"] == "GREEN").sum()))

                        xl_buf = io.BytesIO()
                        with pd.ExcelWriter(xl_buf, engine="openpyxl") as writer:
                            res_df.to_excel(writer, index=False, sheet_name="MCD_Dedupe_Results")
                        st.download_button(
                            "⬇️ Download Annotated Excel Report (.xlsx)",
                            data=xl_buf.getvalue(),
                            file_name=f"MCD_Batch_Dedupe_{datetime.now().strftime('%Y%m%d_%H%M')}.xlsx",
                            mime="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                            use_container_width=True,
                        )
                        st.dataframe(res_df, use_container_width=True, hide_index=True)

# ================= TAB 3: ZONE COVERAGE & LATEST BOOKINGS =================
with tab_stats:
    c_left, c_right = st.columns([4, 6], gap="medium")
    with c_left:
        with st.container(border=True):
            st.subheader("MCD Zone-Wise Coverage")
            z_df = (
                db["df"]
                .groupby("zone")
                .agg(
                    Total=("booking_id", "count"),
                    Active=("status", lambda s: int((s == "ACTIVE BOOKING").sum())),
                    Unbooked=("status", lambda s: int((s == "UNBOOKED").sum())),
                )
                .reset_index()
                .rename(columns={"zone": "MCD Zone"})
                .sort_values("Total", ascending=False)
            )
            st.dataframe(z_df, use_container_width=True, hide_index=True)
            st.caption(f"Last synced from MCD Online: **{meta.get('last_synced_ist', 'NA')}**")

    with c_right:
        with st.container(border=True):
            st.subheader("Latest MCD Bookings (Most Recent 100)")
            sel_z_view = st.selectbox("Filter Zone:", ["ALL ZONES"] + db["zones"], key="latest_zone_filter")
            ist_today_iso = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime("%Y-%m-%d")
            sub_df = db["df"] if sel_z_view == "ALL ZONES" else db["df"][db["df"]["zone"] == sel_z_view]
            valid_sub = sub_df[(sub_df["booking_date_iso"] >= "1990-01-01") & (sub_df["booking_date_iso"] <= ist_today_iso)]
            if not valid_sub.empty:
                sub_df = valid_sub.sort_values(by=["booking_date_iso", "booking_id"], ascending=[False, False])
            st.dataframe(
                sub_df[["booking_date", "status", "file_no", "owner_name", "address", "zone"]].head(100),
                use_container_width=True,
                hide_index=True,
            )
