#!/usr/bin/env python3
"""
10-Inch Leg Opening Baggy Jeans Tracker + Full Fynd Suite + Reverse Image Finder
--------------------------------------------------------------------------------
Concurrently scans:
  - eBay (Men's Jeans + Sold/Completed Comps + full listing description inspection)
  - Grailed (auto-discovers public Algolia search keys from Grailed's web bundle)
  - Depop (search API + product detail inspection)
  - Poshmark (Men's Jeans category + listing descriptions)
  - Mercari US (search listings)
  - Shopify Brand Stores (/products.json full-catalog scan)
  - Reddit Brand Discovery (r/streetwear, r/ThrowingFits, r/malefashionadvice)

Fynd + Advanced Reverse Image Features:
  - For You / Curated Feeds (Streetwear, Archive, Vintage, Goods, Bags)
  - Deals (Steals 25%+ under, Good Prices 15-24% under)
  - Favorites (save/unsave across 10" Matches, Fynd Feed & Similar Listings)
  - Price Check (auto-grabs item from URL or manual input, fetches live sold/active
    comps by exact item & condition, calculates market avg + exact $/% deal or loss)
  - Similar Listings / Advanced Reverse Image Search (Google Lens / SerpAPI +
    Bing Visual Search + Yandex + Perceptual dHash image matching + multi-marketplace
    exact-copy & same-size scan + sold price range & upcharge check; auto-adds
    verified exact copies to the website)
  - Size Check, Alerts, Monitors, JP Auctions, Seller Check, 43 Stores & 41 Designers
"""

import hashlib
import io
import json
import os
import re
import statistics
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path
from urllib.parse import quote_plus, urlparse

import requests
from bs4 import BeautifulSoup
from flask import Flask, jsonify, render_template, request

try:
    from PIL import Image
    PIL_AVAILABLE = True
except Exception:
    PIL_AVAILABLE = False

BASE_DIR = Path(__file__).resolve().parent
STORE_PATH = BASE_DIR / "data" / "store.json"
STORE_LOCK = threading.Lock()

WAIST_MIN = 29.0
WAIST_MAX = 31.0
TARGET_LEG_OPENING_FLAT = 10.0
MAX_WORKERS = 12

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "en-US,en;q=0.9",
}

WOMENS_EXCLUDED_WORDS = (
    "women", "woman", "womens", "women's", "ladies", "girl", "girls",
    "juniors", "maternity", "petite", "curvy", "female", "femme",
    "skirt", "dress", "blouse", "heels",
)

EXCLUDED_WORDS = WOMENS_EXCLUDED_WORDS + (
    "skinny", "jegging", "slim fit", "flare", "flared",
    "bootcut", "boot cut", "bell bottom",
)

BAGGY_REQUIRED_WORDS = (
    "baggy", "wide", "wide-leg", "wide leg", "loose", "skater",
    "jnco", "rave", "oversized", "relaxed",
    "straight", "straight leg", "straight-leg",
)


def has_womens_keyword(text: str) -> bool:
    t = (text or "").lower()
    return any(bad in t for bad in WOMENS_EXCLUDED_WORDS)


LOW_QUALITY_BRANDS = (
    "shein", "romwe", "temu", "aliexpress", "ali express", "wish",
    "fashion nova", "fashionnova", "boohoo", "boohooman", "prettylittlething",
    "zaful", "cider", "forever 21", "forever21", "h&m", "bershka",
    "pull&bear", "pull & bear", "stradivarius", "primark", "rue21",
    "old navy", "faded glory", "no boundaries", "asos design", "missguided",
    "nasty gal", "goodfellow", "arizona jean", "route 66",
)

SCAM_KEYWORDS = (
    "replica", "rep ", "reps ", "1:1", "ua ", "unauthorized", "pandabuy",
    "dhgate", "hacoo", "superbuy", "sugargoo", "cssbuy", "fake",
    "inspired", "lookalike", "dm before buying", "message before buying",
    "cashapp", "zelle only", "venmo only", "friends and family", "whatsapp",
    "empty box", "photo only", "read bio no refunds",
)

PREMIUM_BRAND_MIN_PRICES = {
    "balenciaga": 120.0,
    "rick owens": 100.0,
    "chrome hearts": 150.0,
    "vetements": 120.0,
    "raf simons": 100.0,
    "visvim": 100.0,
    "maison margiela": 85.0,
    "yohji yamamoto": 80.0,
    "kapital": 80.0,
    "number (n)ine": 60.0,
    "number nine": 60.0,
    "undercover": 60.0,
    "acne studios": 60.0,
    "jnco": 45.0,
    "evisu": 45.0,
    "supreme": 40.0,
    "valabasas": 35.0,
    "true religion": 30.0,
    "polar": 30.0,
    "carhartt wip": 30.0,
    "no faith studios": 55.0,
}

_SEEN_IMAGE_HASHES: dict[int, str] = {}


def verify_listing_authenticity(cand: dict) -> tuple[bool, str]:
    """
    Scan photo, price, brand quality, and description for scams/fakes/crap brands:
    - Rejects fast-fashion / low-quality brands
    - Rejects replica / off-platform scam keywords
    - Rejects too-good-to-be-true scam prices (e.g., $10 Balenciaga/JNCO)
    - Scans product image via Pillow to ensure it's a real, non-tiny, non-placeholder photo
    """
    title = cand.get("title", "")
    text = f"{title} {cand.get('text', '')} {cand.get('source', '')}".lower()

    for bad_brand in LOW_QUALITY_BRANDS:
        if bad_brand in text:
            return False, f"Blocked low-quality brand: {bad_brand}"

    for scam_kw in SCAM_KEYWORDS:
        if scam_kw in text:
            return False, f"Blocked scam/replica keyword: {scam_kw.strip()}"

    price_num = parse_price_number(cand.get("price"))
    if price_num is not None:
        if price_num < 15.0:
            return False, f"Blocked suspiciously low price (${price_num:.2f})"
        for brand_kw, min_p in PREMIUM_BRAND_MIN_PRICES.items():
            if brand_kw in text and price_num < min_p:
                return False, f"Blocked likely scam price (${price_num:.2f} for {brand_kw}, min ${min_p:.0f})"

    img_url = (cand.get("image_url") or "").strip()
    if cand.get("require_image", False) and not img_url:
        return False, "Blocked listing with no product photo"

    if img_url and PIL_AVAILABLE and img_url.startswith("http"):
        try:
            resp = requests.get(img_url, headers=HEADERS, timeout=8)
            if resp.status_code != 200 or len(resp.content) < 1200:
                return False, "Blocked broken or tiny placeholder image"
            img = Image.open(io.BytesIO(resp.content))
            w, h = img.size
            if w < 150 or h < 150:
                return False, f"Blocked low-res thumbnail ({w}x{h})"
            # Compute dHash to catch duplicate/reused scam photos across different listings
            gray = img.convert("L").resize((9, 8), Image.Resampling.LANCZOS)
            px = list(gray.getdata())
            dh = 0
            for r in range(8):
                rs = r * 9
                for c_idx in range(8):
                    dh = (dh << 1) | (1 if px[rs + c_idx] > px[rs + c_idx + 1] else 0)
            prev_url = _SEEN_IMAGE_HASHES.get(dh)
            if prev_url and prev_url != cand.get("url") and not cand.get("allow_duplicate_photo"):
                return False, "Blocked reused/duplicate photo across different listings"
            _SEEN_IMAGE_HASHES[dh] = cand.get("url", "")
        except Exception:
            pass

    return True, "OK"

CONDITION_MULTIPLIERS = {
    "new": 1.00,
    "like_new": 0.85,
    "used": 0.72,
    "fair": 0.58,
}

CONDITION_LABELS = {
    "new": "New with Tags / Deadstock",
    "like_new": "Like New / Gently Used",
    "used": "Used / Good",
    "fair": "Fair / Heavily Worn",
}

app = Flask(__name__)

SCAN_STATE = {
    "running": False,
    "last_scan": None,
    "last_new_count": 0,
    "last_checked": 0,
    "last_error": None,
    "total_scans": 0,
    "grailed_keys_ready": False,
    "rejected_count": 0,
    "rejected_log": [],
}

_GRAILED_CACHE = {"app_id": None, "api_key": None}


def load_store() -> dict:
    with STORE_LOCK:
        if not STORE_PATH.exists():
            return {
                "listings": [], "brands": [], "shopify_stores": [],
                "queries": [], "settings": {}, "fynd_feed": [],
                "fynd_stores": {}, "fynd_designers": [],
                "fynd_alerts": [], "fynd_monitors": [],
                "similar_listings": [],
            }
        data = json.loads(STORE_PATH.read_text(encoding="utf-8"))
        data.setdefault("similar_listings", [])
        return data


def save_store(data: dict) -> None:
    with STORE_LOCK:
        STORE_PATH.parent.mkdir(parents=True, exist_ok=True)
        STORE_PATH.write_text(json.dumps(data, indent=2), encoding="utf-8")


def is_mens_baggy(text: str) -> bool:
    t = text.lower()
    if any(bad in t for bad in EXCLUDED_WORDS):
        return False
    return any(good in t for good in BAGGY_REQUIRED_WORDS)


def normalize_condition(raw: str | None) -> str:
    t = (raw or "").lower()
    if any(k in t for k in ("new with tag", "nwt", "bnwt", "deadstock", "brand new", "new without tag", "nwot")):
        return "new"
    if any(k in t for k in ("like new", "gently", "mint", "excellent", "worn once", "9/10")):
        return "like_new"
    if any(k in t for k in ("fair", "worn", "heavy", "flaw", "hole", "stain", "trashed", "beat")):
        return "fair"
    return "used"


def parse_price_number(raw) -> float | None:
    if raw is None:
        return None
    if isinstance(raw, (int, float)):
        return float(raw) if raw > 0 else None
    s = str(raw).replace(",", "")
    m = re.search(r"(\d+(?:\.\d{1,2})?)", s)
    if m:
        val = float(m.group(1))
        return val if val > 0 else None
    return None


def parse_measurements(text: str) -> tuple[float | None, float | None]:
    """Extract Men's waist (29-31") and strict flat leg opening (10.0" / 20" / 25.4 cm)."""
    t = text.lower()
    waist = None
    leg_opening = None

    lo_patterns = [
        r'leg\s*opening\s*[:\-]?\s*(\d+(?:\.\d+)?)\s*(?:"|in|inch|inches|cm)?',
        r'(\d+(?:\.\d+)?)\s*(?:"|in|inch|inches|cm)\s*leg\s*opening',
        r'hem\s*[:\-]?\s*(\d+(?:\.\d+)?)\s*(?:"|in|inch|inches|cm)?',
    ]
    for pat in lo_patterns:
        m = re.search(pat, t)
        if m:
            val = float(m.group(1))
            ctx = t[m.start():m.end() + 10]
            if 25.0 <= val <= 25.8 and "cm" in ctx:
                leg_opening = TARGET_LEG_OPENING_FLAT
                break
            if 19.8 <= val <= 20.2 or 9.95 <= val <= 10.05:
                leg_opening = TARGET_LEG_OPENING_FLAT
                break

    w_patterns = [
        r"\b(\d{2})\s*x\s*\d{2}\b",
        r"\bw\s*(\d{2})\b",
        r'waist\s*[:\-]?\s*(\d+(?:\.\d+)?)\s*(?:"|in|inch|inches)?',
        r"size\s*[:\-]?\s*(\d{2})\b",
    ]
    for pat in w_patterns:
        m = re.search(pat, t)
        if m:
            val = float(m.group(1))
            if 14.0 <= val <= 16.0:
                val *= 2.0
            if WAIST_MIN <= val <= WAIST_MAX:
                waist = val
                break

    return waist, leg_opening


def compute_dhash(image_url: str, hash_size: int = 8) -> int | None:
    """Download an image and compute a 64-bit perceptual difference hash (dHash)."""
    if not PIL_AVAILABLE or not image_url or not image_url.startswith("http"):
        return None
    try:
        resp = requests.get(image_url, headers=HEADERS, timeout=8)
        if resp.status_code != 200 or len(resp.content) < 500:
            return None
        img = Image.open(io.BytesIO(resp.content)).convert("L").resize(
            (hash_size + 1, hash_size), Image.Resampling.LANCZOS
        )
        pixels = list(img.getdata())
        diff_hash = 0
        for row in range(hash_size):
            row_start = row * (hash_size + 1)
            for col in range(hash_size):
                left = pixels[row_start + col]
                right = pixels[row_start + col + 1]
                diff_hash = (diff_hash << 1) | (1 if left > right else 0)
        return diff_hash
    except Exception:
        return None


def dhash_similarity(h1: int | None, h2: int | None) -> float | None:
    if h1 is None or h2 is None:
        return None
    dist = (h1 ^ h2).bit_count()
    return round((1.0 - dist / 64.0) * 100.0, 1)


def get_grailed_algolia_keys() -> tuple[str | None, str | None]:
    """Auto-discover Grailed's public read-only Algolia keys from their homepage/bundles."""
    if _GRAILED_CACHE["app_id"] and _GRAILED_CACHE["api_key"]:
        return _GRAILED_CACHE["app_id"], _GRAILED_CACHE["api_key"]

    env_id = os.getenv("GRAILED_ALGOLIA_APP_ID", "").strip()
    env_key = os.getenv("GRAILED_ALGOLIA_API_KEY", "").strip()
    if env_id and env_key:
        _GRAILED_CACHE["app_id"] = env_id
        _GRAILED_CACHE["api_key"] = env_key
        return env_id, env_key

    try:
        resp = requests.get("https://www.grailed.com/shop", headers=HEADERS, timeout=12)
        m_id = re.search(r'"algoliaAppId"\s*:\s*"([A-Z0-9]+)"', resp.text)
        m_key = re.search(r'"algoliaApiKey"\s*:\s*"([a-f0-9]+)"', resp.text)
        if m_id and m_key:
            _GRAILED_CACHE["app_id"] = m_id.group(1)
            _GRAILED_CACHE["api_key"] = m_key.group(1)
            SCAN_STATE["grailed_keys_ready"] = True
            return m_id.group(1), m_key.group(1)
    except Exception:
        pass
    return None, None


def fetch_ebay(query: str, sold_only: bool = False, mens_jeans_cat: bool = True, site: str = "US") -> list[dict]:
    domains = {"US": "www.ebay.com", "UK": "www.ebay.co.uk", "DE": "www.ebay.de", "FR": "www.ebay.fr"}
    dom = domains.get(site.upper(), "www.ebay.com")
    base = f"https://{dom}/sch/11483/i.html" if mens_jeans_cat else f"https://{dom}/sch/i.html"
    url = f"{base}?_nkw={quote_plus(query)}&_sop=10"
    if sold_only:
        url += "&LH_Sold=1&LH_Complete=1"
    results = []
    try:
        resp = requests.get(url, headers=HEADERS, timeout=15)
        soup = BeautifulSoup(resp.text, "html.parser")
        for item in soup.select(".s-item"):
            title_el = item.select_one(".s-item__title")
            link_el = item.select_one(".s-item__link")
            price_el = item.select_one(".s-item__price")
            cond_el = item.select_one(".SECONDARY_INFO")
            img_el = item.select_one(".s-item__image-img")
            if not title_el or not link_el:
                continue
            title = title_el.get_text(strip=True)
            if title.lower().startswith("shop on ebay"):
                continue
            href = link_el.get("href", "").split("?")[0]
            price = price_el.get_text(strip=True) if price_el else "Check listing"
            cond = cond_el.get_text(strip=True) if cond_el else "Pre-Owned"
            img_url = img_el.get("src") or img_el.get("data-src") if img_el else ""
            results.append({
                "source": f"eBay {site} Sold" if sold_only else (f"eBay {site}" if site != "US" else "eBay"),
                "title": title,
                "price": price,
                "condition": cond,
                "sold": sold_only,
                "url": href,
                "image_url": img_url or "",
                "size": "",
                "text": title,
                "needs_detail": True,
            })
    except Exception as exc:
        SCAN_STATE["last_error"] = f"eBay: {exc}"
    return results


def fetch_poshmark(query: str, mens_jeans_only: bool = True) -> list[dict]:
    url = f"https://poshmark.com/search?query={quote_plus(query)}&type=listings"
    if mens_jeans_only:
        url += "&department=Men&category=Jeans"
    results = []
    try:
        resp = requests.get(url, headers=HEADERS, timeout=15)
        soup = BeautifulSoup(resp.text, "html.parser")
        for card in soup.select("div.card"):
            title_el = card.select_one("a.tile__title")
            price_el = card.select_one("span.p--t--1")
            img_el = card.select_one("img")
            if not title_el:
                continue
            title = title_el.get_text(strip=True)
            href = "https://poshmark.com" + title_el.get("href", "")
            price = price_el.get_text(strip=True) if price_el else "Check listing"
            img_url = img_el.get("src") or img_el.get("data-src") if img_el else ""
            results.append({
                "source": "Poshmark",
                "title": title,
                "price": price,
                "condition": "Pre-Owned",
                "sold": False,
                "url": href,
                "image_url": img_url or "",
                "size": "",
                "text": title,
                "needs_detail": True,
            })
    except Exception as exc:
        SCAN_STATE["last_error"] = f"Poshmark: {exc}"
    return results


def fetch_depop(query: str, country: str = "us") -> list[dict]:
    url = f"https://webapi.depop.com/api/v2/search/products/?what={quote_plus(query)}&itemsPerPage=40&country={country}"
    results = []
    try:
        resp = requests.get(url, headers=HEADERS, timeout=15)
        if resp.status_code == 200:
            for prod in resp.json().get("products", []):
                slug = prod.get("slug", "")
                price_obj = prod.get("price", {})
                price = f"${price_obj.get('priceAmount', 'Check')}"
                desc = prod.get("description", "") or slug.replace("-", " ")
                cond = prod.get("condition", "Used")
                preview = prod.get("preview", {})
                img_url = preview.get("480") or preview.get("320") or preview.get("150") or ""
                sizes = prod.get("sizes") or []
                size_str = ", ".join(str(s) for s in sizes) if isinstance(sizes, list) else str(sizes)
                results.append({
                    "source": "Depop" if country == "us" else f"Depop {country.upper()}",
                    "title": desc[:95],
                    "price": price,
                    "condition": cond,
                    "sold": False,
                    "url": f"https://www.depop.com/products/{slug}/",
                    "image_url": img_url,
                    "size": size_str,
                    "text": desc,
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_grailed(query: str, menswear_only: bool = True) -> list[dict]:
    app_id, api_key = get_grailed_algolia_keys()
    if not app_id or not api_key:
        return []
    endpoint = f"https://{app_id}-dsn.algolia.net/1/indexes/Listing_production/query"
    headers = {
        "X-Algolia-Application-Id": app_id,
        "X-Algolia-API-Key": api_key,
        "Content-Type": "application/json",
    }
    params = f"query={quote_plus(query)}&hitsPerPage=40"
    if menswear_only:
        params += "&filters=department:menswear"
    results = []
    try:
        resp = requests.post(endpoint, headers=headers, json={"params": params}, timeout=15)
        for hit in resp.json().get("hits", []):
            listing_id = hit.get("id")
            title = hit.get("title", "")
            price = f"${hit.get('price', 'N/A')}"
            desc = hit.get("description", "")
            cond = hit.get("condition", "is_gently_used").replace("is_", "").replace("_", " ").title()
            meas = json.dumps(hit.get("measurements", {}))
            cover_photo = hit.get("cover_photo", {}) or {}
            img_url = cover_photo.get("url", "") if isinstance(cover_photo, dict) else ""
            size_val = str(hit.get("size", "") or "")
            results.append({
                "source": "Grailed",
                "title": title,
                "price": price,
                "condition": cond,
                "sold": bool(hit.get("sold")),
                "url": f"https://www.grailed.com/listings/{listing_id}",
                "image_url": img_url,
                "size": size_val,
                "text": f"{title} {desc} {meas}",
                "needs_detail": False,
            })
    except Exception as exc:
        SCAN_STATE["last_error"] = f"Grailed: {exc}"
    return results


def fetch_shopify_store(base_url: str, filter_denim: bool = True) -> list[dict]:
    """Scan a Shopify brand's full /products.json catalog in one request."""
    url = base_url.rstrip("/") + "/products.json?limit=250"
    results = []
    try:
        resp = requests.get(url, headers=HEADERS, timeout=15)
        if resp.status_code != 200:
            return []
        for prod in resp.json().get("products", []):
            title = prod.get("title", "")
            body = BeautifulSoup(prod.get("body_html") or "", "html.parser").get_text(" ", strip=True)
            if filter_denim and not any(w in (title + " " + prod.get("product_type", "")).lower() for w in ("jean", "denim", "pant")):
                continue
            handle = prod.get("handle", "")
            variants = prod.get("variants", [])
            price = f"${variants[0].get('price', 'Retail')}" if variants else "Retail"
            imgs = prod.get("images", [])
            img_url = imgs[0].get("src", "") if imgs else ""
            sizes = [v.get("title", "") for v in variants if v.get("available", True)]
            results.append({
                "source": base_url.replace("https://", "").replace("www.", ""),
                "title": title,
                "price": price,
                "condition": "New with Tags",
                "sold": False,
                "url": f"{base_url.rstrip('/')}/products/{handle}",
                "image_url": img_url,
                "size": ", ".join(sizes[:8]),
                "text": f"{title} {body}",
                "needs_detail": False,
            })
    except Exception:
        pass
    return results



def fetch_mercari_us(query: str) -> list[dict]:
    """Scan Mercari US listings."""
    results = []
    try:
        url = f"https://www.mercari.com/search/?keyword={quote_plus(query)}"
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            for a in soup.select("a[href*='/item/']")[:30]:
                href = a.get("href", "")
                if not href.startswith("http"):
                    href = "https://www.mercari.com" + href
                txt = a.get_text(" ", strip=True)
                img = a.select_one("img")
                img_url = img.get("src", "") if img else ""
                m_p = re.search(r"\$\s*(\d+(?:\.\d{2})?)", txt)
                price = f"${m_p.group(1)}" if m_p else "Check listing"
                if txt:
                    results.append({
                        "source": "Mercari US",
                        "title": txt[:95],
                        "price": price,
                        "condition": "Pre-Owned",
                        "sold": False,
                        "url": href.split("?")[0],
                        "image_url": img_url,
                        "size": "",
                        "text": txt,
                        "needs_detail": True,
                    })
    except Exception:
        pass
    return results


def fetch_vinted(query: str, domain: str = "vinted.co.uk") -> list[dict]:
    """Scan Vinted EU/UK storefronts."""
    results = []
    try:
        sess = requests.Session()
        sess.headers.update(HEADERS)
        sess.get(f"https://www.{domain}/", timeout=10)
        api_url = f"https://www.{domain}/api/v2/catalog/items?search_text={quote_plus(query)}&per_page=30&order=newest_first"
        resp = sess.get(api_url, timeout=12)
        if resp.status_code == 200:
            for item in resp.json().get("items", []):
                title = item.get("title", "")
                price_obj = item.get("price") or {}
                amt = price_obj.get("amount") or item.get("price_numeric") or ""
                cur = price_obj.get("currency_code") or ("GBP" if domain.endswith(".co.uk") else "EUR")
                sym = "£" if cur == "GBP" else ("€" if cur == "EUR" else "$")
                photo = item.get("photo") or {}
                img_url = photo.get("url") or photo.get("full_size_url") or ""
                item_url = item.get("url") or f"https://www.{domain}/items/{item.get('id', '')}"
                size_t = item.get("size_title", "")
                brand_t = item.get("brand_title", "")
                results.append({
                    "source": domain.replace("vinted.", "Vinted ").upper(),
                    "title": title[:95],
                    "price": f"{sym}{amt}" if amt else "Check listing",
                    "condition": item.get("status", "Pre-Owned"),
                    "sold": False,
                    "url": item_url,
                    "image_url": img_url,
                    "size": size_t,
                    "text": f"{brand_t} {title} {size_t}",
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_wallapop(query: str) -> list[dict]:
    """Scan Wallapop (Spain / Italy / Portugal)."""
    results = []
    try:
        url = f"https://api.wallapop.com/api/v3/general/search?keywords={quote_plus(query)}&category_ids=12465&order_by=newest"
        resp = requests.get(url, headers={**HEADERS, "X-DeviceOS": "0"}, timeout=12)
        if resp.status_code == 200:
            for obj in resp.json().get("search_objects", [])[:30]:
                title = obj.get("title", "")
                price = obj.get("price", "")
                slug = obj.get("web_slug", "")
                imgs = obj.get("images") or []
                img_url = imgs[0].get("medium") or imgs[0].get("small") if imgs else ""
                results.append({
                    "source": "Wallapop EU",
                    "title": title[:95],
                    "price": f"€{price}" if price else "Check listing",
                    "condition": "Pre-Owned",
                    "sold": False,
                    "url": f"https://es.wallapop.com/item/{slug}",
                    "image_url": img_url or "",
                    "size": "",
                    "text": f"{title} {obj.get('description', '')}",
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_mercari_jp(query: str) -> list[dict]:
    """Scan Mercari Japan via Buyee proxy."""
    results = []
    try:
        url = f"https://buyee.jp/mercari/search?keyword={quote_plus(query)}"
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            for card in soup.select("li.item-card, div.itemCard")[:25]:
                a = card.select_one("a[href]")
                t = card.select_one(".itemCard__itemName, .item-name")
                p = card.select_one(".g-price, .price")
                img = card.select_one("img")
                if not a or not t:
                    continue
                href = a.get("href", "")
                if not href.startswith("http"):
                    href = "https://buyee.jp" + href
                results.append({
                    "source": "Mercari JP",
                    "title": t.get_text(strip=True)[:95],
                    "price": p.get_text(strip=True) if p else "Check listing",
                    "condition": "Pre-Owned (JP)",
                    "sold": False,
                    "url": href,
                    "image_url": (img.get("data-src") or img.get("src") or "") if img else "",
                    "size": "",
                    "text": t.get_text(strip=True),
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_yahoo_auctions_jp(query: str) -> list[dict]:
    """Scan Yahoo! Auctions Japan via Buyee."""
    results = []
    try:
        url = f"https://buyee.jp/item/search/query/{quote_plus(query)}"
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            for card in soup.select("li.itemCard")[:25]:
                a = card.select_one("a[href*='/item/yahoo/auction/']")
                t = card.select_one(".itemCard__itemName")
                p = card.select_one(".g-price")
                img = card.select_one("img")
                if not a or not t:
                    continue
                href = a.get("href", "")
                if not href.startswith("http"):
                    href = "https://buyee.jp" + href
                results.append({
                    "source": "Yahoo Auctions JP",
                    "title": t.get_text(strip=True)[:95],
                    "price": p.get_text(strip=True) if p else "Check auction",
                    "condition": "Auction (JP)",
                    "sold": False,
                    "url": href,
                    "image_url": (img.get("data-src") or img.get("src") or "") if img else "",
                    "size": "",
                    "text": t.get_text(strip=True),
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_bunjang(query: str) -> list[dict]:
    """Scan South Korea Bunjang (번개장터) public search API."""
    results = []
    try:
        url = f"https://api.bunjang.co.kr/api/1/find_v2.json?q={quote_plus(query)}&order=date&page=0&n=25"
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            for item in resp.json().get("list", []):
                pid = item.get("pid")
                title = item.get("name", "")
                price_krw = item.get("price", "")
                img_url = item.get("product_image", "")
                results.append({
                    "source": "Bunjang KR",
                    "title": title[:95],
                    "price": f"₩{price_krw}" if price_krw else "Check listing",
                    "condition": "Pre-Owned (KR)",
                    "sold": False,
                    "url": f"https://m.bunjang.co.kr/products/{pid}",
                    "image_url": img_url,
                    "size": "",
                    "text": title,
                    "needs_detail": True,
                })
    except Exception:
        pass
    return results


def fetch_carousell(query: str) -> list[dict]:
    """Scan Carousell (Singapore / HK / SEA)."""
    results = []
    try:
        url = f"https://www.carousell.sg/search/{quote_plus(query)}"
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            for a in soup.select("a[href*='/p/']")[:25]:
                href = a.get("href", "")
                if not href.startswith("http"):
                    href = "https://www.carousell.sg" + href
                txt = a.get_text(" ", strip=True)
                img = a.select_one("img")
                if txt:
                    results.append({
                        "source": "Carousell SEA",
                        "title": txt[:95],
                        "price": "Check listing",
                        "condition": "Pre-Owned (SEA)",
                        "sold": False,
                        "url": href.split("?")[0],
                        "image_url": (img.get("src") or "") if img else "",
                        "size": "",
                        "text": txt,
                        "needs_detail": True,
                    })
    except Exception:
        pass
    return results


def fetch_bing_visual_search(image_url: str) -> list[dict]:
    """Run Bing Visual Search (reverse image search) on an image URL."""
    if not image_url or not image_url.startswith("http"):
        return []
    url = f"https://www.bing.com/images/search?view=detailv2&iss=sbi&form=SBIVSP&sbisrc=UrlPaste&q=imgurl:{quote_plus(image_url)}"
    results = []
    try:
        resp = requests.get(url, headers=HEADERS, timeout=14)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            for a in soup.select("a.richimg, a.ptitle, a[href*='grailed.com'], a[href*='ebay.com'], a[href*='depop.com'], a[href*='poshmark.com'], a[href*='mercari.com']"):
                href = a.get("href", "")
                title = a.get_text(" ", strip=True)
                if href.startswith("http") and "bing.com" not in href and len(title) > 5:
                    results.append({
                        "source": "Bing Visual Match",
                        "title": title[:110],
                        "price": "Check listing",
                        "condition": "See listing",
                        "sold": False,
                        "url": href,
                        "image_url": "",
                        "size": "",
                        "text": title,
                    })
    except Exception:
        pass
    return results[:15]


def fetch_serpapi_google_lens(image_url: str, api_key: str) -> list[dict]:
    """Optional live Google Lens via SerpAPI when user configures a SerpAPI key."""
    if not api_key or not image_url:
        return []
    results = []
    try:
        resp = requests.get(
            "https://serpapi.com/search.json",
            params={"engine": "google_lens", "url": image_url, "api_key": api_key},
            timeout=18,
        )
        if resp.status_code == 200:
            for vm in resp.json().get("visual_matches", [])[:20]:
                price_obj = vm.get("price") or {}
                price_str = price_obj.get("value") or "Check listing"
                results.append({
                    "source": f"Google Lens ({vm.get('source', 'Web')})",
                    "title": vm.get("title", ""),
                    "price": str(price_str),
                    "condition": "See listing",
                    "sold": False,
                    "url": vm.get("link", ""),
                    "image_url": vm.get("thumbnail", ""),
                    "size": "",
                    "text": vm.get("title", ""),
                })
    except Exception:
        pass
    return results


def fetch_page_text(url: str) -> str:
    try:
        resp = requests.get(url, headers=HEADERS, timeout=12)
        return BeautifulSoup(resp.text, "html.parser").get_text(" ", strip=True)
    except Exception:
        return ""


def extract_listing_from_url(url: str) -> dict:
    """Grab item title, brand, asking price, condition, size, image_url, seller, and description."""
    info = {
        "url": url,
        "title": "",
        "brand": "",
        "asking_price": None,
        "condition": "Used / Good",
        "size": "",
        "image_url": "",
        "description": "",
        "seller": "",
        "source": urlparse(url).netloc.replace("www.", ""),
        "fetched": False,
    }

    store = load_store()
    for item in store.get("fynd_feed", []):
        if item.get("url") == url:
            info.update({
                "title": item.get("title", ""),
                "brand": item.get("brand", ""),
                "asking_price": parse_price_number(item.get("price")),
                "condition": item.get("condition", "Used / Gently Worn"),
                "size": item.get("size", ""),
                "image_url": item.get("image_url", ""),
                "description": f"{item.get('brand', '')} {item.get('title', '')} Size {item.get('size', '')}",
                "source": item.get("source", "Fynd"),
                "fetched": True,
            })
            return info
    for item in store.get("listings", []):
        if item.get("url") == url:
            info.update({
                "title": item.get("title", ""),
                "brand": item.get("source", ""),
                "asking_price": parse_price_number(item.get("price")),
                "condition": "Used / Good",
                "size": item.get("waist", ""),
                "image_url": item.get("image_url", ""),
                "description": f"{item.get('title', '')} Waist {item.get('waist', '')} Leg opening {item.get('leg_opening', '')}",
                "source": item.get("source", ""),
                "fetched": True,
            })
            return info

    if "/products/" in url and "depop.com" not in url:
        try:
            json_url = url.split("?")[0].rstrip("/") + ".json"
            r = requests.get(json_url, headers=HEADERS, timeout=10)
            if r.status_code == 200 and "product" in r.json():
                p = r.json()["product"]
                variants = p.get("variants", [])
                imgs = p.get("images", [])
                info.update({
                    "title": p.get("title", ""),
                    "brand": p.get("vendor", ""),
                    "asking_price": parse_price_number(variants[0].get("price") if variants else None),
                    "condition": "New with Tags",
                    "image_url": imgs[0].get("src", "") if imgs else "",
                    "description": BeautifulSoup(p.get("body_html") or "", "html.parser").get_text(" ", strip=True),
                    "fetched": True,
                })
                return info
        except Exception:
            pass

    try:
        resp = requests.get(url, headers=HEADERS, timeout=12)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, "html.parser")
            og_title = soup.find("meta", property="og:title")
            if og_title and og_title.get("content"):
                info["title"] = og_title["content"].strip()
            elif soup.title:
                info["title"] = soup.title.get_text(strip=True)

            og_img = soup.find("meta", property="og:image") or soup.find("meta", attrs={"name": "twitter:image"})
            if og_img and og_img.get("content"):
                info["image_url"] = og_img["content"].strip()

            og_desc = soup.find("meta", property="og:description")
            body_text = soup.get_text(" ", strip=True)
            info["description"] = (
                (og_desc["content"].strip() + " ") if og_desc and og_desc.get("content") else ""
            ) + body_text[:2500]

            for script in soup.find_all("script", type="application/ld+json"):
                try:
                    ld = json.loads(script.string or "{}")
                    if isinstance(ld, list):
                        ld = ld[0] if ld else {}
                    if ld.get("@type") == "Product":
                        info["title"] = ld.get("name") or info["title"]
                        img_ld = ld.get("image")
                        if isinstance(img_ld, list) and img_ld:
                            info["image_url"] = info["image_url"] or str(img_ld[0])
                        elif isinstance(img_ld, str):
                            info["image_url"] = info["image_url"] or img_ld
                        brand_obj = ld.get("brand")
                        if isinstance(brand_obj, dict):
                            info["brand"] = brand_obj.get("name", "")
                        elif isinstance(brand_obj, str):
                            info["brand"] = brand_obj
                        offers = ld.get("offers")
                        if isinstance(offers, list):
                            offers = offers[0] if offers else {}
                        if isinstance(offers, dict):
                            info["asking_price"] = parse_price_number(offers.get("price")) or info["asking_price"]
                            cond_url = str(offers.get("itemCondition", "")).lower()
                            if "new" in cond_url:
                                info["condition"] = "New with Tags"
                except Exception:
                    pass

            if info["asking_price"] is None:
                price_meta = soup.find("meta", property="product:price:amount") or soup.find("meta", property="og:price:amount")
                if price_meta and price_meta.get("content"):
                    info["asking_price"] = parse_price_number(price_meta["content"])
                else:
                    m_price = re.search(r"\$\s*(\d{1,4}(?:,\d{3})*(?:\.\d{2})?)", body_text[:1200])
                    if m_price:
                        info["asking_price"] = parse_price_number(m_price.group(1))

            low_text = (info["title"] + " " + info["description"][:800]).lower()
            if any(k in low_text for k in ("new with tags", "deadstock", "bnwt", "brand new")):
                info["condition"] = "New with Tags"
            elif any(k in low_text for k in ("gently used", "like new", "worn once")):
                info["condition"] = "Like New / Gently Used"
            elif any(k in low_text for k in ("heavily worn", "flaws", "distressed", "holes")):
                info["condition"] = "Fair / Heavily Worn"

            m_sz = re.search(r"\bsize\s*[:\-]?\s*([A-Z0-9.\-/]{1,8})\b", info["title"] + " " + info["description"][:400], re.I)
            if m_sz:
                info["size"] = m_sz.group(1)

            m_seller = re.search(r"(?:seller|sold by|listed by)\s*[:\-]?\s*([A-Za-z0-9_.\-]+)", body_text[:2000], re.I)
            if m_seller:
                info["seller"] = m_seller.group(1)

            info["fetched"] = bool(info["title"])
    except Exception:
        pass

    return info


def normalize_size_token(raw: str) -> str:
    s = re.sub(r"[^a-z0-9]", "", (raw or "").lower())
    s = re.sub(r"^(us|uk|eu|w|sz|size|mens)", "", s)
    m = re.match(r"^(\d{2})x\d{2}$", s)
    if m:
        return m.group(1)
    return s


def sizes_match(target_size: str, cand_size: str, cand_text: str) -> bool:
    t = normalize_size_token(target_size)
    if not t:
        return True
    c = normalize_size_token(cand_size)
    if c and (t == c or t in c.split()):
        return True
    return bool(re.search(rf"\b(?:size|sz|w)?\s*{re.escape(t)}\b", cand_text.lower()))


def token_overlap_score(target_title: str, cand_title: str) -> float:
    stop = {"the", "and", "with", "for", "mens", "men", "size", "rare", "vintage", "authentic", "jeans", "pants"}
    t_words = {w for w in re.findall(r"[a-z0-9]+", target_title.lower()) if len(w) > 2 and w not in stop}
    c_words = {w for w in re.findall(r"[a-z0-9]+", cand_title.lower()) if len(w) > 2 and w not in stop}
    if not t_words:
        return 0.0
    return round(len(t_words & c_words) / len(t_words) * 100.0, 1)


def run_similar_listings_search(
    url: str = "",
    image_url: str = "",
    title: str = "",
    brand: str = "",
    size: str = "",
    asking_price: float | None = None,
) -> dict:
    """
    Advanced Multi-Engine Reverse Image + Exact-Item & Same-Size Finder:
    - Extracts item title, image_url, size, and price from URL if given
    - Computes target perceptual dHash for visual matching
    - Queries Bing Visual Search, optional Google Lens (SerpAPI), eBay Active + Sold,
      Grailed, Depop, and Poshmark concurrently
    - Scores visual + textual exactness and exact size match
    - Auto-saves exact same-size matches into store["similar_listings"]
    - Computes Active & Sold Price Ranges + Upcharge / Deal Verdict
    """
    extracted = extract_listing_from_url(url) if url else {}
    final_title = (title or extracted.get("title") or "").strip()
    final_brand = (brand or extracted.get("brand") or "").strip()
    final_img = (image_url or extracted.get("image_url") or "").strip()
    final_size = (size or extracted.get("size") or "").strip()
    final_price = asking_price if asking_price is not None else extracted.get("asking_price")

    store = load_store()
    serpapi_key = store.get("settings", {}).get("serpapi_key", "").strip() or os.getenv("SERPAPI_KEY", "").strip()

    q_parts = []
    if final_brand and final_brand.lower() not in final_title.lower():
        q_parts.append(final_brand)
    clean_title = re.sub(r"\(.*?\)|\[.*?\]", " ", final_title)
    clean_title = re.sub(r"\b(size|sz|mens|men's|women's|rare|authentic)\b", " ", clean_title, flags=re.I)
    clean_title = re.sub(r"\s+", " ", clean_title).strip()
    if clean_title:
        q_parts.append(" ".join(clean_title.split()[:7]))
    search_query = " ".join(p for p in q_parts if p).strip()

    target_dhash = compute_dhash(final_img) if final_img else None

    raw_candidates = []
    with ThreadPoolExecutor(max_workers=8) as pool:
        futs = []
        if final_img:
            futs.append(pool.submit(fetch_bing_visual_search, final_img))
            if serpapi_key:
                futs.append(pool.submit(fetch_serpapi_google_lens, final_img, serpapi_key))
        if search_query:
            futs.append(pool.submit(fetch_ebay, search_query, False, False))
            futs.append(pool.submit(fetch_ebay, search_query, True, False))
            futs.append(pool.submit(fetch_grailed, search_query, False))
            futs.append(pool.submit(fetch_depop, search_query))
            futs.append(pool.submit(fetch_poshmark, search_query, False))
        for fut in as_completed(futs):
            raw_candidates.extend(fut.result() or [])

    # Deduplicate and score candidates
    seen = set()
    scored = []
    for c in raw_candidates:
        u = c.get("url")
        if not u or u in seen or (url and u == url):
            continue
        seen.add(u)
        t_score = token_overlap_score(f"{final_brand} {final_title}", c.get("title", ""))
        is_visual_engine = "Visual" in c.get("source", "") or "Lens" in c.get("source", "")
        if has_womens_keyword(c.get("title", "") + " " + c.get("text", "")):
            continue
        ok, _ = verify_listing_authenticity({**c, "allow_duplicate_photo": True})
        if not ok:
            continue
        if not is_visual_engine and t_score < 45.0:
            continue
        scored.append((t_score, c))

    # Compute visual dHash on top 18 candidates concurrently
    scored.sort(key=lambda x: x[0], reverse=True)
    top_cands = [c for _, c in scored[:18]]

    def enrich_cand(cand: dict) -> dict:
        t_score = token_overlap_score(f"{final_brand} {final_title}", cand.get("title", ""))
        v_score = None
        if target_dhash is not None and cand.get("image_url"):
            ch = compute_dhash(cand["image_url"])
            v_score = dhash_similarity(target_dhash, ch)
        same_sz = sizes_match(final_size, cand.get("size", ""), cand.get("title", "") + " " + cand.get("text", ""))
        p_num = parse_price_number(cand.get("price"))
        is_exact = (v_score is not None and v_score >= 78.0) or (t_score >= 65.0) or ("Lens" in cand.get("source", ""))
        return {
            "id": hashlib.sha1(cand["url"].encode("utf-8")).hexdigest()[:12],
            "source": cand.get("source", ""),
            "title": cand.get("title", ""),
            "price": cand.get("price", "Check listing"),
            "price_num": p_num,
            "condition": cand.get("condition", "See listing"),
            "size": cand.get("size") or (final_size if same_sz else "See listing"),
            "same_size": same_sz,
            "sold": bool(cand.get("sold")),
            "url": cand["url"],
            "image_url": cand.get("image_url", ""),
            "text_score": t_score,
            "visual_score": v_score,
            "is_exact": is_exact,
            "target_item": final_title,
            "found_at": datetime.now().isoformat(timespec="seconds"),
        }

    enriched = []
    if top_cands:
        with ThreadPoolExecutor(max_workers=8) as pool:
            for res in pool.map(enrich_cand, top_cands):
                enriched.append(res)

    exact_same_size = [c for c in enriched if c["is_exact"] and c["same_size"] and not c["sold"]]
    exact_other_size = [c for c in enriched if c["is_exact"] and not c["same_size"] and not c["sold"]]
    sold_comps = [c for c in enriched if c["sold"] and c["price_num"]]

    # Auto-save exact same-size listings to store["similar_listings"]
    added_count = 0
    if exact_same_size:
        existing_sim_urls = {x["url"] for x in store.get("similar_listings", [])}
        for match in exact_same_size:
            if match["url"] not in existing_sim_urls:
                store["similar_listings"].insert(0, match)
                existing_sim_urls.add(match["url"])
                added_count += 1
        save_store(store)

    active_prices = [c["price_num"] for c in exact_same_size + exact_other_size if c["price_num"]]
    sold_prices = [c["price_num"] for c in sold_comps if c["price_num"]]

    sold_avg = round(statistics.mean(sold_prices), 2) if sold_prices else None
    active_avg = round(statistics.mean(active_prices), 2) if active_prices else None
    benchmark = sold_avg or active_avg

    upcharge_verdict = "No sold or active price benchmark available yet."
    upcharge_class = "near"
    if final_price and benchmark:
        diff = round(final_price - benchmark, 2)
        pct = round((diff / benchmark) * 100, 1)
        if diff > 0:
            upcharge_verdict = f"UPCHARGED by ${diff} (+{pct}% above {'sold' if sold_avg else 'active'} avg ${benchmark})"
            upcharge_class = "narrow"
        elif diff < 0:
            upcharge_verdict = f"GOOD PRICE — ${abs(diff)} ({abs(pct)}%) below {'sold' if sold_avg else 'active'} avg ${benchmark}"
            upcharge_class = "exact"
        else:
            upcharge_verdict = f"FAIR MARKET PRICE (matches avg ${benchmark})"
            upcharge_class = "near"

    reverse_links = []
    if final_img:
        reverse_links = [
            {"name": "Google Lens (Live)", "url": f"https://lens.google.com/uploadbyurl?url={quote_plus(final_img)}"},
            {"name": "Bing Visual Search", "url": f"https://www.bing.com/images/search?view=detailv2&iss=sbi&q=imgurl:{quote_plus(final_img)}"},
            {"name": "Yandex Reverse Image", "url": f"https://yandex.com/images/search?rpt=imageview&url={quote_plus(final_img)}"},
        ]

    status_msg = (
        f"Found {len(exact_same_size)} exact-copy listing(s) in size {final_size or 'matching'} and added {added_count} new to the website."
        if exact_same_size
        else f"No exact copies of this item in size {final_size or 'requested'} were found across the scanned marketplaces or reverse image engines."
    )

    return {
        "target": {
            "title": final_title or "Unknown Item",
            "brand": final_brand,
            "size": final_size or "Unspecified",
            "asking_price": final_price,
            "image_url": final_img,
            "url": url,
            "dhash_ready": target_dhash is not None,
        },
        "status_message": status_msg,
        "found_exact_same_size": len(exact_same_size) > 0,
        "added_to_site_count": added_count,
        "exact_same_size": exact_same_size,
        "exact_other_size": exact_other_size,
        "sold_comps": sold_comps,
        "price_summary": {
            "active_min": min(active_prices) if active_prices else None,
            "active_max": max(active_prices) if active_prices else None,
            "active_avg": active_avg,
            "sold_min": min(sold_prices) if sold_prices else None,
            "sold_max": max(sold_prices) if sold_prices else None,
            "sold_avg": sold_avg,
            "upcharge_verdict": upcharge_verdict,
            "upcharge_class": upcharge_class,
        },
        "reverse_links": reverse_links,
    }


def run_price_check(url: str = "", title: str = "", brand: str = "", condition: str = "used", asking_price: float | None = None) -> dict:
    """
    Fynd Price Check Engine:
    1. Grabs item details from URL if provided.
    2. Searches live sold + active comps across eBay, Grailed, and Depop.
    3. Calculates condition-adjusted average market price and exact $ / % deal or loss.
    """
    extracted = extract_listing_from_url(url) if url else {}
    final_title = (title or extracted.get("title") or "").strip()
    final_brand = (brand or extracted.get("brand") or "").strip()
    final_price = asking_price if asking_price is not None else extracted.get("asking_price")
    raw_cond = condition or extracted.get("condition") or "used"
    cond_key = normalize_condition(raw_cond)

    q_parts = []
    if final_brand and final_brand.lower() not in final_title.lower():
        q_parts.append(final_brand)
    clean_title = re.sub(r"\(.*?\)|\[.*?\]", " ", final_title)
    clean_title = re.sub(r"\b(size|sz|mens|men's|women's|rare|authentic|vintage)\b", " ", clean_title, flags=re.I)
    clean_title = re.sub(r"\s+", " ", clean_title).strip()
    q_parts.append(" ".join(clean_title.split()[:7]))
    search_query = " ".join(p for p in q_parts if p).strip()

    comps = []
    if search_query:
        with ThreadPoolExecutor(max_workers=4) as pool:
            futs = [
                pool.submit(fetch_ebay, search_query, True, False),
                pool.submit(fetch_ebay, search_query, False, False),
                pool.submit(fetch_grailed, search_query, False),
                pool.submit(fetch_depop, search_query),
            ]
            for fut in as_completed(futs):
                comps.extend(fut.result() or [])

    seen_urls = set()
    priced_comps = []
    for c in comps:
        u = c.get("url")
        if not u or u in seen_urls or u == url or has_womens_keyword(c.get("title", "")):
            continue
        ok, _ = verify_listing_authenticity({**c, "allow_duplicate_photo": True})
        if not ok:
            continue
        seen_urls.add(u)
        p = parse_price_number(c.get("price"))
        if p and 10 <= p <= 15000:
            c_cond = normalize_condition(c.get("condition"))
            priced_comps.append({
                "title": c.get("title", ""),
                "price": round(p, 2),
                "source": c.get("source", ""),
                "condition": CONDITION_LABELS.get(c_cond, "Used / Good"),
                "cond_key": c_cond,
                "sold": bool(c.get("sold")),
                "url": u,
            })

    exact_cond_prices = [c["price"] for c in priced_comps if c["cond_key"] == cond_key]
    target_mult = CONDITION_MULTIPLIERS.get(cond_key, 0.72)

    if len(exact_cond_prices) >= 4:
        used_prices = exact_cond_prices
        comp_method = f"Direct {CONDITION_LABELS[cond_key]} comps ({len(exact_cond_prices)} matches)"
    elif priced_comps:
        used_prices = [
            round(c["price"] * (target_mult / CONDITION_MULTIPLIERS.get(c["cond_key"], 0.72)), 2)
            for c in priced_comps
        ]
        comp_method = f"Condition-adjusted from {len(priced_comps)} live comps ({CONDITION_LABELS[cond_key]})"
    else:
        used_prices = []
        comp_method = "No live comps returned (check network or broaden title)"
        store = load_store()
        for f_item in store.get("fynd_feed", []):
            if f_item.get("url") == url or (final_title and final_title.lower() in f_item.get("title", "").lower()):
                if f_item.get("market_avg"):
                    base_avg = float(f_item["market_avg"])
                    used_prices = [round(base_avg * (target_mult / 0.72), 2)]
                    comp_method = f"Imported Fynd market benchmark ({CONDITION_LABELS[cond_key]})"
                    break

    avg_price = round(statistics.mean(used_prices), 2) if used_prices else None
    median_price = round(statistics.median(used_prices), 2) if used_prices else None
    min_price = round(min(used_prices), 2) if used_prices else None
    max_price = round(max(used_prices), 2) if used_prices else None

    diff_amount = None
    diff_pct = None
    verdict = "INSUFFICIENT DATA"
    verdict_class = "near"

    if avg_price and final_price:
        diff_amount = round(avg_price - final_price, 2)
        diff_pct = round((diff_amount / avg_price) * 100, 1)
        if diff_pct >= 25:
            verdict = f"STEAL ({diff_pct:.1f}% under market)"
            verdict_class = "exact"
        elif diff_pct >= 10:
            verdict = f"GOOD DEAL ({diff_pct:.1f}% under market)"
            verdict_class = "exact"
        elif diff_pct > -10:
            verdict = f"FAIR MARKET PRICE ({diff_pct:+.1f}%)"
            verdict_class = "near"
        else:
            verdict = f"OVERPRICED / LOSS ({abs(diff_pct):.1f}% above market)"
            verdict_class = "narrow"

    return {
        "item": {
            "title": final_title or "Unknown Item",
            "brand": final_brand or "Unspecified",
            "asking_price": final_price,
            "condition": CONDITION_LABELS.get(cond_key, "Used / Good"),
            "cond_key": cond_key,
            "url": url,
            "source": extracted.get("source", "Manual Input"),
        },
        "search_query": search_query,
        "market_stats": {
            "avg_price": avg_price,
            "median_price": median_price,
            "min_price": min_price,
            "max_price": max_price,
            "sample_count": len(priced_comps),
            "method": comp_method,
        },
        "deal": {
            "diff_amount": diff_amount,
            "diff_pct": diff_pct,
            "is_deal": (diff_amount >= 0) if diff_amount is not None else None,
            "verdict": verdict,
            "verdict_class": verdict_class,
        },
        "comps": priced_comps[:15],
    }


def discover_reddit_brands(store: dict) -> list[str]:
    """Scan Reddit streetwear/denim threads for new baggy jeans brand names."""
    known = {b["brand"].split("(")[0].strip().lower() for b in store.get("brands", [])}
    discovered = []
    try:
        resp = requests.get(
            "https://www.reddit.com/r/streetwear/search.json?q=baggy+jeans+brands&restrict_sr=1&sort=new&limit=10",
            headers=HEADERS,
            timeout=12,
        )
        if resp.status_code == 200:
            for post in resp.json().get("data", {}).get("children", []):
                title = post["data"].get("title", "")
                for candidate in ("jnco", "jaded london", "weekday", "abercrombie", "polar", "butter goods"):
                    if candidate in title.lower() and candidate not in known:
                        discovered.append(f"{candidate} 10 inch leg opening jeans 30")
    except Exception:
        pass
    return discovered[:3]


def notify_discord(webhook_url: str, item: dict) -> None:
    if not webhook_url:
        return
    msg = (
        f"**New Men's 10\" Baggy Match ({item['source']})**\n"
        f"**{item['title']}**\n"
        f"Price: {item['price']} | Waist: {item['waist']} | "
        f"Leg Opening: {item['leg_opening']}\n{item['url']}"
    )
    try:
        requests.post(webhook_url, json={"content": msg}, timeout=10)
    except Exception:
        pass


def inspect_candidate(cand: dict) -> dict | None:
    text = cand["text"]
    if not is_mens_baggy(text):
        return None
    ok, reason = verify_listing_authenticity(cand)
    if not ok:
        SCAN_STATE["rejected_count"] += 1
        SCAN_STATE["rejected_log"] = ([f"{cand.get('title', '')[:50]} — {reason}"] + SCAN_STATE["rejected_log"])[:25]
        return None
    waist, leg_opening = parse_measurements(text)

    if cand.get("needs_detail") and (waist is None or leg_opening is None):
        full_text = fetch_page_text(cand["url"])
        if full_text:
            if not is_mens_baggy(full_text):
                return None
            waist, leg_opening = parse_measurements(full_text)

    if waist is not None and leg_opening == TARGET_LEG_OPENING_FLAT:
        item_id = hashlib.sha1(cand["url"].encode("utf-8")).hexdigest()[:12]
        return {
            "id": item_id,
            "source": cand["source"],
            "title": cand["title"],
            "price": cand["price"],
            "waist": f'{waist:g}" (Men\'s)',
            "inseam": "Check listing",
            "leg_opening": '10.0" flat',
            "wash": "See listing",
            "style": "Men's Baggy (Auto-Matched)",
            "url": cand["url"],
            "found_at": datetime.now().isoformat(timespec="seconds"),
            "starred": False,
        }
    return None


def run_scan_once() -> int:
    if SCAN_STATE["running"]:
        return 0
    SCAN_STATE["running"] = True
    SCAN_STATE["last_error"] = None
    new_count = 0
    checked_count = 0

    try:
        store = load_store()
        existing_urls = {item["url"] for item in store.get("listings", [])}
        queries = list(store.get("queries", []))
        shopify_stores = list(store.get("shopify_stores", []))

        for extra_q in discover_reddit_brands(store):
            if extra_q not in queries:
                queries.append(extra_q)
        store["queries"] = queries

        webhook = (
            store.get("settings", {}).get("discord_webhook_url", "").strip()
            or os.getenv("DISCORD_WEBHOOK_URL", "").strip()
        )

        all_candidates = []
        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            futures = []
            for q in queries:
                # USA
                futures.append(pool.submit(fetch_ebay, q, False, True, "US"))
                futures.append(pool.submit(fetch_poshmark, q))
                futures.append(pool.submit(fetch_depop, q, "us"))
                futures.append(pool.submit(fetch_grailed, q))
                futures.append(pool.submit(fetch_mercari_us, q))
                # Europe & UK
                futures.append(pool.submit(fetch_ebay, q, False, True, "UK"))
                futures.append(pool.submit(fetch_ebay, q, False, True, "DE"))
                futures.append(pool.submit(fetch_depop, q, "gb"))
                futures.append(pool.submit(fetch_vinted, q, "vinted.co.uk"))
                futures.append(pool.submit(fetch_vinted, q, "vinted.fr"))
                futures.append(pool.submit(fetch_vinted, q, "vinted.de"))
                futures.append(pool.submit(fetch_wallapop, q))
                # Asia (Japan, Korea, SEA)
                futures.append(pool.submit(fetch_mercari_jp, q))
                futures.append(pool.submit(fetch_yahoo_auctions_jp, q))
                futures.append(pool.submit(fetch_bunjang, q))
                futures.append(pool.submit(fetch_carousell, q))
            for s_url in shopify_stores:
                futures.append(pool.submit(fetch_shopify_store, s_url))

            for fut in as_completed(futures):
                all_candidates.extend(fut.result() or [])

        unique_cands = []
        seen_batch = set()
        for c in all_candidates:
            u = c.get("url")
            if u and u not in existing_urls and u not in seen_batch:
                seen_batch.add(u)
                unique_cands.append(c)

        checked_count = len(unique_cands)
        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            futures = [pool.submit(inspect_candidate, c) for c in unique_cands]
            for fut in as_completed(futures):
                match = fut.result()
                if match:
                    store["listings"].insert(0, match)
                    existing_urls.add(match["url"])
                    store.setdefault("fynd_alerts", []).insert(0, {
                        "id": f"alert-{match['id']}",
                        "title": f"{match['title']} (10.0\" Hem)",
                        "brand": match["source"],
                        "price": match["price"],
                        "market_avg": "Live Match",
                        "url": match["url"],
                        "time": datetime.now().strftime("%Y-%m-%d %H:%M"),
                        "read": False,
                        "type": "10\" Hem Match",
                    })
                    notify_discord(webhook, match)
                    new_count += 1

        save_store(store)
        SCAN_STATE["last_scan"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        SCAN_STATE["last_new_count"] = new_count
        SCAN_STATE["last_checked"] = checked_count
        SCAN_STATE["total_scans"] += 1
    finally:
        SCAN_STATE["running"] = False

    return new_count




def fetch_bing_first_image(query: str) -> str:
    """Fallback: grab a real product photo URL from Bing Images."""
    try:
        url = f"https://www.bing.com/images/search?q={quote_plus(query)}&form=HDRSC2"
        resp = requests.get(url, headers=HEADERS, timeout=10)
        if resp.status_code == 200:
            m = re.search(r'murl&quot;:&quot;(https?://[^&]+?)&quot;', resp.text)
            if m:
                return m.group(1)
    except Exception:
        pass
    return ""


def hydrate_missing_images() -> None:
    """Concurrently populate real product photos for all listings & fynd_feed items missing image_url."""
    store = load_store()
    changed = False
    app_id, api_key = get_grailed_algolia_keys()

    def resolve_item_image(item: dict) -> str:
        if item.get("image_url"):
            return item["image_url"]
        u = item.get("url", "")
        # 1. Grailed / Fynd-Grailed listing ID via Algolia
        m_gr = re.search(r"grailed(?:-|\.com/listings/)(\d+)", u)
        if m_gr and app_id and api_key:
            gid = m_gr.group(1)
            try:
                r = requests.get(
                    f"https://{app_id}-dsn.algolia.net/1/indexes/Listing_production/{gid}",
                    headers={"X-Algolia-Application-Id": app_id, "X-Algolia-API-Key": api_key},
                    timeout=8,
                )
                if r.status_code == 200:
                    cp = r.json().get("cover_photo") or {}
                    if isinstance(cp, dict) and cp.get("url"):
                        return cp["url"]
            except Exception:
                pass
        # 2. Direct page / Shopify JSON / og:image
        if u and "fynd.gg" not in u:
            info = extract_listing_from_url(u)
            if info.get("image_url"):
                return info["image_url"]
        # 3. Bing product photo fallback
        q = f"{item.get('brand', '')} {item.get('title', '')}".strip()
        if q:
            return fetch_bing_first_image(q)
        return ""

    targets = [i for i in store.get("listings", []) + store.get("fynd_feed", []) if not i.get("image_url")]
    if not targets:
        return
    with ThreadPoolExecutor(max_workers=10) as pool:
        future_map = {pool.submit(resolve_item_image, it): it for it in targets}
        for fut in as_completed(future_map):
            it = future_map[fut]
            try:
                img = fut.result()
                if img:
                    it["image_url"] = img
                    changed = True
            except Exception:
                pass
    if changed:
        save_store(store)


def background_worker() -> None:
    try:
        hydrate_missing_images()
    except Exception:
        pass
    while True:
        run_scan_once()
        store = load_store()
        interval = int(store.get("settings", {}).get("scan_interval_seconds", 300))
        time.sleep(max(60, interval))


@app.route("/")
def index():
    return render_template("index.html")


@app.route("/api/listings")
def api_listings():
    store = load_store()
    return jsonify(store.get("listings", []))


@app.route("/api/brands")
def api_brands():
    store = load_store()
    return jsonify(store.get("brands", []))


@app.route("/api/status")
def api_status():
    store = load_store()
    unread_alerts = sum(1 for a in store.get("fynd_alerts", []) if not a.get("read"))
    return jsonify({
        **SCAN_STATE,
        "total_listings": len(store.get("listings", [])),
        "similar_count": len(store.get("similar_listings", [])),
        "unread_alerts": unread_alerts,
        "queries": store.get("queries", []),
        "shopify_stores": store.get("shopify_stores", []),
        "settings": store.get("settings", {}),
    })


@app.route("/api/scan", methods=["POST"])
def api_scan():
    threading.Thread(target=run_scan_once, daemon=True).start()
    return jsonify({"started": True})


@app.route("/api/toggle_star", methods=["POST"])
def api_toggle_star():
    payload = request.get_json(force=True)
    item_id = payload.get("id")
    target = payload.get("target", "listings")
    store = load_store()
    collection = store.get("fynd_feed" if target == "fynd" else "listings", [])
    for item in collection:
        if item.get("id") == item_id:
            item["starred"] = not item.get("starred", False)
            break
    save_store(store)
    return jsonify({"ok": True})


@app.route("/api/queries", methods=["POST"])
def api_queries():
    payload = request.get_json(force=True)
    action = payload.get("action")
    query = (payload.get("query") or "").strip()
    store = load_store()
    queries = store.get("queries", [])
    if action == "add" and query and query not in queries:
        queries.append(query)
    elif action == "remove" and query in queries:
        queries.remove(query)
    store["queries"] = queries
    save_store(store)
    return jsonify({"queries": queries})


@app.route("/api/settings", methods=["POST"])
def api_settings():
    payload = request.get_json(force=True)
    store = load_store()
    settings = store.get("settings", {})
    if "scan_interval_seconds" in payload:
        settings["scan_interval_seconds"] = max(60, int(payload["scan_interval_seconds"]))
    if "discord_webhook_url" in payload:
        settings["discord_webhook_url"] = payload["discord_webhook_url"].strip()
    if "gemini_api_key" in payload:
        settings["gemini_api_key"] = payload["gemini_api_key"].strip()
    if "serpapi_key" in payload:
        settings["serpapi_key"] = payload["serpapi_key"].strip()
    store["settings"] = settings
    save_store(store)
    return jsonify({"settings": settings})


@app.route("/api/fynd")
def api_fynd():
    store = load_store()
    return jsonify({
        "feed": store.get("fynd_feed", []),
        "stores": store.get("fynd_stores", {}),
        "designers": store.get("fynd_designers", []),
        "alerts": store.get("fynd_alerts", []),
        "monitors": store.get("fynd_monitors", []),
        "similar_listings": store.get("similar_listings", []),
    })


@app.route("/api/similar_listings", methods=["POST"])
def api_similar_listings():
    payload = request.get_json(force=True)
    res = run_similar_listings_search(
        url=(payload.get("url") or "").strip(),
        image_url=(payload.get("image_url") or "").strip(),
        title=(payload.get("title") or "").strip(),
        brand=(payload.get("brand") or "").strip(),
        size=(payload.get("size") or "").strip(),
        asking_price=parse_price_number(payload.get("asking_price")),
    )
    return jsonify(res)


@app.route("/api/price_check", methods=["POST"])
def api_price_check():
    payload = request.get_json(force=True)
    res = run_price_check(
        url=(payload.get("url") or "").strip(),
        title=(payload.get("title") or "").strip(),
        brand=(payload.get("brand") or "").strip(),
        condition=(payload.get("condition") or "used").strip(),
        asking_price=parse_price_number(payload.get("asking_price")),
    )
    return jsonify(res)


@app.route("/api/size_check", methods=["POST"])
def api_size_check():
    payload = request.get_json(force=True)
    url = (payload.get("url") or "").strip()
    text = (payload.get("text") or "").strip()
    extracted_title = ""
    if url:
        info = extract_listing_from_url(url)
        extracted_title = info.get("title", "")
        text = f"{extracted_title} {info.get('description', '')} {text}".strip()

    waist, leg_opening = parse_measurements(text)
    baggy_ok = is_mens_baggy(text)
    return jsonify({
        "title": extracted_title,
        "waist_match": waist is not None,
        "waist_val": waist,
        "leg_opening_match": leg_opening == TARGET_LEG_OPENING_FLAT,
        "leg_opening_val": leg_opening,
        "mens_baggy_ok": baggy_ok,
        "overall_pass": bool(baggy_ok and waist is not None and leg_opening == TARGET_LEG_OPENING_FLAT),
    })


@app.route("/api/seller_check", methods=["POST"])
def api_seller_check():
    payload = request.get_json(force=True)
    url = (payload.get("url") or "").strip()
    seller_input = (payload.get("seller") or "").strip()
    flags = []
    trust_score = 85
    seller_name = seller_input or "Unknown Seller"
    title = ""

    if url:
        info = extract_listing_from_url(url)
        title = info.get("title", "")
        if info.get("seller"):
            seller_name = info["seller"]
        desc_l = info.get("description", "").lower()
        store = load_store()
        for f_item in store.get("fynd_feed", []):
            if f_item.get("url") == url and "reused photos" in f_item.get("tag", "").lower():
                flags.append("Reused photos warning detected on Fynd")
                trust_score -= 35
        if any(w in desc_l for w in ("ua", "1:1", "replica", "rep ", "dhgate", "pandabuy")):
            flags.append("Possible replica / unauthorized keywords in description")
            trust_score -= 45
        if any(w in desc_l for w in ("no returns", "friends and family", "zelle only", "cashapp only")):
            flags.append("Off-platform payment risk (Zelle/CashApp/F&F)")
            trust_score -= 40
        if not info.get("fetched"):
            flags.append("Could not fetch live page (site may require login/browser)")
            trust_score -= 10
    if not flags:
        flags.append("No obvious reused-photo, replica, or off-platform payment red flags found")

    return jsonify({
        "seller": seller_name,
        "title": title,
        "trust_score": max(5, trust_score),
        "risk_level": "High Risk" if trust_score < 50 else ("Caution" if trust_score < 75 else "Looks Clean"),
        "flags": flags,
    })


@app.route("/api/monitors", methods=["POST"])
def api_monitors():
    payload = request.get_json(force=True)
    action = payload.get("action")
    store = load_store()
    monitors = store.get("fynd_monitors", [])
    if action == "add":
        q = (payload.get("query") or "").strip()
        if q:
            monitors.insert(0, {
                "id": f"mon-{hashlib.sha1(q.encode()).hexdigest()[:8]}",
                "query": q,
                "max_price": int(payload.get("max_price") or 300),
                "min_deal_pct": int(payload.get("min_deal_pct") or 15),
                "active": True,
            })
    elif action == "remove":
        mid = payload.get("id")
        monitors = [m for m in monitors if m.get("id") != mid]
    elif action == "toggle":
        mid = payload.get("id")
        for m in monitors:
            if m.get("id") == mid:
                m["active"] = not m.get("active", True)
    store["fynd_monitors"] = monitors
    save_store(store)
    return jsonify({"monitors": monitors})


@app.route("/api/alerts/read", methods=["POST"])
def api_alerts_read():
    store = load_store()
    for a in store.get("fynd_alerts", []):
        a["read"] = True
    save_store(store)
    return jsonify({"ok": True})


@app.route("/api/jp_search", methods=["POST"])
def api_jp_search():
    payload = request.get_json(force=True)
    q = (payload.get("query") or "Number Nine Denim").strip()
    jpy_price = parse_price_number(payload.get("jpy_price")) or 15000
    rate = 152.0
    usd_est = round(jpy_price / rate, 2)
    proxy_fee = round(usd_est * 0.08 + 5, 2)
    encoded = quote_plus(q)
    return jsonify({
        "query": q,
        "jpy_price": jpy_price,
        "usd_estimate": usd_est,
        "with_proxy_shipping_est": round(usd_est + proxy_fee + 22, 2),
        "links": [
            {"name": "Mercari JP", "url": f"https://jp.mercari.com/search?keyword={encoded}"},
            {"name": "Yahoo Auctions JP", "url": f"https://auctions.yahoo.co.jp/search/search?p={encoded}"},
            {"name": "Rakuma", "url": f"https://fril.jp/s?query={encoded}"},
            {"name": "PayPay Flea Market", "url": f"https://paypayfleamarket.yahoo.co.jp/search/{encoded}"},
            {"name": "TREFAC FASHION", "url": f"https://www.trefac.jp/store/search/?q={encoded}"},
            {"name": "RINKAN", "url": f"https://rinkan-online.com/search?q={encoded}"},
            {"name": "Buyee (Proxy Search)", "url": f"https://buyee.jp/mercari/search?keyword={encoded}"},
            {"name": "ZenMarket (Proxy Search)", "url": f"https://zenmarket.jp/en/yahoo.aspx?q={encoded}"},
        ],
    })


_WORKER_STARTED = False


def ensure_worker_started() -> None:
    global _WORKER_STARTED
    if not _WORKER_STARTED:
        _WORKER_STARTED = True
        threading.Thread(target=background_worker, daemon=True).start()


ensure_worker_started()

if __name__ == "__main__":
    port = int(os.getenv("PORT", 5050))
    print(f"10-Inch Baggy Jeans Tracker + Fynd Suite running at http://127.0.0.1:{port}")
    app.run(host="0.0.0.0", port=port, debug=False)
