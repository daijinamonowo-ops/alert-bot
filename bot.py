import os
import re
import json
import html
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

# ============================================================
# SETTINGS: US PENNY STOCKS
# ============================================================

TOKEN = os.environ["TELEGRAM_TOKEN"]
CHAT = os.environ["TELEGRAM_CHAT_ID"]
ALPACA_KEY = os.environ["ALPACA_API_KEY"]
ALPACA_SECRET = os.environ["ALPACA_SECRET_KEY"]

MIN_PRICE = 0.10
MAX_PRICE = 5.00

VOLUME_ALERT = 2.0
VOLUME_STRONG = 3.0
AVERAGE_BARS = 20
MIN_BARS = 10

SEEN_FILE = "seen.json"
WATCH_FILE = "watchlist.json"
ALERT_FILE = "alerts.json"

SEC_USER_AGENT = os.getenv(
    "SEC_USER_AGENT",
    "PennyStockNewsAlert contact admin@example.com"
)

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

IGNORED = {
    "USA", "CEO", "FDA", "SEC", "IPO", "LLC", "INC", "PLC",
    "NYSE", "NASDAQ", "AMEX", "THE", "FOR", "AND", "WITH",
    "FROM", "NEW", "ALL", "NOW", "ARE", "HAS", "WAS", "CAN",
    "OUR", "ITS", "YOU", "OUT", "API", "USD", "EUR", "AI",
    "TV", "NEWS", "EPS", "CFO", "COO", "CTO", "PHASE", "NDA",
    "BLA", "PDUFA", "FDA", "SEC", "USA", "US",
}
EXCLUDED_TICKERS = {
    "SPY", "QQQ", "DIA", "IWM", "VOO", "VTI", "IVV",
    "VXX", "UVXY", "SQQQ", "TQQQ", "SOXL", "SOXS", "ARKK",
}

# ============================================================
# CATALYSTS: PENNY-STOCK PRIORITY
# Strong events are deliberately separated from routine mentions.
# ============================================================

CATALYSTS = {
    "임상 성공·핵심 데이터": [
        "positive topline", "positive top-line",
        "positive clinical results", "positive clinical data",
        "met primary endpoint", "met the primary endpoint",
        "met secondary endpoint", "met all primary endpoints",
        "statistically significant", "clinically meaningful",
        "clinical success", "successful clinical trial",
        "positive phase 1 results", "positive phase 2 results",
        "positive phase 3 results", "positive phase 4 results",
        "encouraging clinical data", "durable response",
        "overall survival", "progression-free survival",
        "objective response rate", "complete response",
        "partial response", "tumor reduction",
        "positive interim results", "positive final results",
        "primary endpoint achieved", "secondary endpoint achieved",
    ],
    "FDA·규제 승인": [
        "FDA approval", "FDA approves", "FDA approved",
        "FDA clearance", "FDA cleared", "FDA authorization",
        "priority review", "fast track designation",
        "breakthrough therapy designation",
        "orphan drug designation", "accelerated approval",
        "emergency use authorization", "510(k) clearance",
        "de novo authorization", "NDA approval", "BLA approval",
        "FDA accepts NDA", "FDA accepts BLA",
        "PDUFA approval", "regulatory approval",
        "regulatory clearance", "advisory committee recommendation",
        "CMS reimbursement", "Medicare coverage",
    ],
    "대형 계약·정부 수주": [
        "major contract", "multi-million dollar contract",
        "multimillion-dollar contract", "multi-year contract",
        "government contract", "federal contract",
        "defense contract", "contract awarded", "awarded contract",
        "contract win", "purchase order", "received an order",
        "supply agreement", "production contract",
        "NASA contract", "DARPA contract",
        "department of defense", "U.S. Army contract",
        "U.S. Navy contract", "U.S. Air Force contract",
        "pentagon contract", "record order",
        "commercial deployment", "contract extension",
        "contract renewal", "initial production order",
    ],
    "인수합병·기업 매각": [
        "merger agreement", "definitive merger agreement",
        "acquisition agreement", "definitive acquisition agreement",
        "acquired by", "to acquire", "acquisition",
        "merger", "buyout offer", "takeover offer",
        "tender offer", "going private", "strategic alternatives",
        "strategic review", "business combination",
        "change of control", "reverse merger", "spac merger",
        "letter of intent signed", "LOI signed",
    ],
    "AI·반도체·로봇 기술": [
        "AI breakthrough", "AI commercial deployment",
        "AI partnership", "artificial intelligence",
        "semiconductor breakthrough", "chip production",
        "GPU supply agreement", "data center contract",
        "robotics deployment", "autonomous driving",
        "quantum computing", "mass production",
        "technology validation", "successful field test",
        "advanced chip", "chip manufacturing",
        "wafer production", "robotics contract",
        "data center partnership", "commercial launch",
        "successful demonstration", "production milestone",
    ],
    "광물·에너지·우주·방산": [
        "lithium discovery", "rare earth discovery",
        "uranium discovery", "high-grade mineralization",
        "high-grade drill results", "resource estimate",
        "drilling results", "gold discovery", "copper discovery",
        "silver discovery", "oil discovery", "gas discovery",
        "first production", "commercial production begins",
        "space launch success", "satellite deployment",
        "satellite launch", "launch contract",
        "defense system delivery", "defense contract award",
        "energy storage contract", "battery breakthrough",
        "critical minerals discovery",
    ],
    "파트너십·라이선스": [
        "strategic partnership", "partnership agreement",
        "global partnership", "exclusive partnership",
        "collaboration agreement", "strategic collaboration",
        "license agreement", "licensing agreement",
        "exclusive license", "joint development",
        "co-development", "distribution agreement",
        "commercial partnership", "research collaboration",
        "commercialization agreement", "technology partnership",
    ],
    "특허·지식재산·소송 승리": [
        "patent granted", "patent issued", "patent approved",
        "patent allowance", "patent allowed",
        "exclusive patent", "favorable court ruling",
        "lawsuit settlement", "litigation victory",
        "royalty award", "licensing settlement",
        "patent infringement victory", "court rules in favor",
    ],
    "투자·자금 확보": [
        "strategic investment", "non-dilutive funding",
        "government grant", "research grant",
        "milestone payment", "upfront payment",
        "funding secured", "institutional investment",
        "anchor investment", "PIPE investment",
        "grant awarded", "government funding",
        "financing secured", "debt elimination",
    ],
    "실적·상용화": [
        "record revenue", "record sales", "revenue beat",
        "earnings beat", "raised guidance", "guidance raised",
        "positive cash flow", "break-even achieved",
        "profitability achieved", "first commercial sale",
        "first shipment", "first delivery",
        "commercial availability", "commercial rollout",
        "product launch", "new customer deployment",
        "large-scale deployment", "backlog growth",
    ],
}

# These are lower-priority developments. A clinical phase number alone
# is NOT treated as a positive catalyst.
PROGRESS_TERMS = [
    "first patient dosed", "first patient enrolled",
    "first patient treated", "completed enrollment",
    "patient enrollment completed", "clinical trial initiation",
    "initiated phase", "dosing initiated", "trial initiated",
    "study initiated", "clinical study commenced",
    "phase 1", "phase i", "phase 2", "phase ii",
    "phase 3", "phase iii", "phase 4", "phase iv",
    "phase 1/2", "phase 2/3", "phase 1b", "phase 2b",
    "phase 3b", "pivotal trial", "registrational trial",
]
CLINICAL_PROGRESS_EVENTS = [
    "first patient dosed", "first patient enrolled",
    "first patient treated", "completed enrollment",
    "patient enrollment completed", "clinical trial initiation",
    "initiated phase", "dosing initiated", "trial initiated",
    "study initiated", "clinical study commenced",
]

NEGATIVE = {
    "임상 실패·부정 결과": [
        "failed to meet primary endpoint",
        "failed to meet the primary endpoint",
        "did not meet primary endpoint",
        "missed primary endpoint", "negative topline",
        "negative top-line", "negative clinical results",
        "trial failed", "study failed", "clinical hold",
        "partial clinical hold", "full clinical hold",
        "safety concerns", "adverse events",
        "discontinued development", "trial termination",
        "lack of efficacy",
    ],
    "FDA 거절·규제 문제": [
        "FDA rejection", "FDA rejects",
        "complete response letter", "FDA warning letter",
        "application rejected", "not approved",
        "approval delayed", "regulatory setback",
        "FDA refuses", "FDA denied", "FDA places on hold",
    ],
    "계약·거래 취소": [
        "agreement terminated", "deal terminated",
        "transaction terminated", "acquisition terminated",
        "merger terminated", "partnership terminated",
        "contract cancelled", "contract canceled",
        "contract terminated", "withdraws guidance",
    ],
    "재무·상장 위험": [
        "going concern", "substantial doubt", "bankruptcy",
        "chapter 11", "insolvency", "delisting notice",
        "delisting determination", "default notice",
        "missed debt payment", "liquidity crisis",
    ],
}

RISKS = {
    "워런트": [
        "warrant", "common warrant", "pre-funded warrant",
        "warrant exercise", "warrant inducement",
        "cashless exercise", "warrant repricing",
        "warrant exchange",
    ],
    "전환사채": [
        "convertible note", "convertible notes",
        "convertible debt", "convertible senior notes",
        "conversion price", "convertible debenture",
        "convertible securities", "convertible preferred",
    ],
    "유상증자·공모": [
        "public offering", "registered direct offering",
        "private placement", "underwritten offering",
        "follow-on offering", "offering price",
        "equity offering", "common stock offering",
    ],
    "주식 희석·ATM": [
        "dilution", "dilutive", "issuance of shares",
        "additional shares", "at-the-market",
        "at the market offering", "ATM offering",
        "equity distribution agreement", "sales agreement",
    ],
    "재판매 등록": [
        "resale registration", "selling shareholders",
        "registration statement", "selling stockholders",
        "resale prospectus",
    ],
    "역분할": [
        "reverse stock split", "reverse split",
        "share consolidation",
    ],
    "재무 위험": [
        "going concern", "substantial doubt", "default",
        "debt restructuring", "liquidity concerns",
        "insufficient cash", "cash runway", "debt maturity",
    ],
}

MARKET_SIGNALS = {
    "공매도·숏커버링 언급": [
        "short squeeze", "short covering", "short interest",
        "days to cover", "short sellers", "heavily shorted",
    ],
    "옵션·이상 수급 언급": [
        "unusual options activity", "options volume spike",
        "unusual trading activity", "call option volume",
    ],
    "거래정지·재개": [
        "trading halt", "trading paused",
        "trading suspension", "resumption of trading",
        "resumes trading", "halt lifted",
    ],
    "상장·규정 준수": [
        "nasdaq compliance", "regained compliance",
        "minimum bid compliance", "listing approval",
        "uplisting", "up-listing",
    ],
}

# ============================================================
# HTTP / STORAGE / TELEGRAM
# ============================================================

def fetch(url, headers=None, timeout=25):
    request_headers = {
        "User-Agent": SEC_USER_AGENT,
        "Accept-Encoding": "gzip, deflate",
    }
    if headers:
        request_headers.update(headers)
    request = urllib.request.Request(url, headers=request_headers)
    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read()


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError, OSError):
        return default


def save_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)


def telegram_send(message):
    payload = urllib.parse.urlencode({
        "chat_id": CHAT,
        "text": message[:4000],
        "disable_web_page_preview": "true",
    }).encode()
    request = urllib.request.Request(
        f"https://api.telegram.org/bot{TOKEN}/sendMessage",
        data=payload,
    )
    result = json.loads(urllib.request.urlopen(request, timeout=25).read())
    if not result.get("ok"):
        raise RuntimeError(f"Telegram API error: {result}")
    return True


def next_alert_number(alert_state):
    # Counter is stored in alerts.json and survives GitHub Actions runs.
    alert_state["counter"] = int(alert_state.get("counter", 0)) + 1
    return alert_state["counter"]


# ============================================================
# RSS / ARTICLE TEXT
# ============================================================

def clean_text(value):
    value = re.sub(
        r"<(script|style).*?</\1>",
        " ",
        value or "",
        flags=re.I | re.S,
    )
    value = re.sub(r"<[^>]+>", " ", value)
    return re.sub(r"\s+", " ", html.unescape(value)).strip()


def child_text(element, wanted):
    for child in element.iter():
        if child.tag.split("}")[-1] == wanted:
            return child.text or ""
    return ""


def read_feed(url):
    root = ET.fromstring(fetch(url))
    items = []
    for element in root.iter():
        if element.tag.split("}")[-1] not in ("item", "entry"):
            continue
        title = clean_text(child_text(element, "title"))
        description = clean_text(
            child_text(element, "description")
            or child_text(element, "summary")
        )
        link = ""
        for child in element:
            if child.tag.split("}")[-1] == "link":
                link = child.attrib.get("href", "") or child.text or ""
                if link:
                    break
        item_id = (
            child_text(element, "guid")
            or child_text(element, "id")
            or link
            or title
        )
        if title:
            items.append({
                "id": item_id.strip(),
                "title": title,
                "description": description,
                "link": link.strip(),
            })
    return items


def get_article_text(link):
    if not link:
        return ""
    try:
        raw = fetch(link, timeout=20).decode("utf-8", errors="ignore")
        return clean_text(raw)[:120000]
    except Exception as exc:
        print("Article fetch error:", repr(exc))
        return ""


# ============================================================
# SEC COMPANY / TICKER LOOKUP
# ============================================================

def normalize_cik(value):
    digits = re.sub(r"\D", "", str(value or ""))
    return digits.lstrip("0") or "0" if digits else ""


def normalize_name(value):
    value = re.sub(r"[^A-Z0-9 ]", " ", str(value or "").upper())
    return re.sub(r"\s+", " ", value).strip()


def short_company_name(value):
    suffixes = {
        "INC", "INCORPORATED", "CORP", "CORPORATION",
        "LTD", "LIMITED", "PLC", "LLC", "CO", "COMPANY",
        "HOLDINGS", "HOLDING",
    }
    words = normalize_name(value).split()
    while words and words[-1] in suffixes:
        words.pop()
    return " ".join(words)


def add_company(cik_map, name_map, tickers, cik, name, ticker):
    cik = normalize_cik(cik)
    ticker = str(ticker or "").upper().strip()
    name = str(name or "").strip()

    if not re.fullmatch(r"[A-Z]{1,5}(?:\.[A-Z])?", ticker):
        return
    if ticker in IGNORED or ticker in EXCLUDED_TICKERS:
        return

    tickers.add(ticker)
    if cik:
        cik_map[cik] = ticker

    full = normalize_name(name)
    short = short_company_name(name)
    if len(full) >= 6:
        name_map.setdefault(full, set()).add(ticker)
    if len(short) >= 6:
        name_map.setdefault(short, set()).add(ticker)


def load_sec_company_maps():
    cik_map, name_map, tickers = {}, {}, set()
    urls = [
        "https://www.sec.gov/files/company_tickers_exchange.json",
        "https://www.sec.gov/files/company_tickers.json",
    ]

    for url in urls:
        try:
            data = json.loads(fetch(url))
            if isinstance(data, dict) and isinstance(data.get("data"), list):
                fields = data.get("fields", [])
                for row in data["data"]:
                    record = dict(zip(fields, row))
                    add_company(
                        cik_map, name_map, tickers,
                        record.get("cik"), record.get("name"),
                        record.get("ticker"),
                    )
            elif isinstance(data, dict):
                for record in data.values():
                    if isinstance(record, dict):
                        add_company(
                            cik_map, name_map, tickers,
                            record.get("cik_str"),
                            record.get("title"),
                            record.get("ticker"),
                        )
            print("SEC ticker source loaded:", url, len(tickers))
        except Exception as exc:
            print("SEC ticker source failed:", url, repr(exc))

    print("SEC ticker database:", len(tickers))
    return cik_map, name_map, tickers


def ticker_from_cik(cik, cik_map, name_map, tickers):
    cik = normalize_cik(cik)
    if not cik:
        return None
    if cik in cik_map:
        return cik_map[cik]

    try:
        url = f"https://data.sec.gov/submissions/CIK{cik.zfill(10)}.json"
        data = json.loads(fetch(url))
        company = data.get("name", "")
        for ticker in data.get("tickers", []):
            ticker = str(ticker).upper().strip()
            if ticker and ticker not in IGNORED and ticker not in EXCLUDED_TICKERS:
                add_company(
                    cik_map, name_map, tickers,
                    cik, company, ticker,
                )
                return ticker
    except Exception as exc:
        print("CIK lookup failed:", cik, repr(exc))
    return None


CIK_TITLE_RE = re.compile(r"\((\d{6,10})\)\s*\(Filer\)", re.I)
CIK_URL_RE = re.compile(r"/Archives/edgar/data/(\d{1,10})/", re.I)
DOLLAR_RE = re.compile(r"\$([A-Z]{1,5}(?:\.[A-Z])?)\b")
EXCHANGE_RE = re.compile(
    r"\b(?:NASDAQ|NYSE(?:\s+AMERICAN|\s+MKT)?|AMEX)\s*[:\-]\s*\$?([A-Z]{1,5})\b",
    re.I,
)


def detect_ticker(title, text, link, is_sec, cik_map, name_map, tickers):
    if is_sec:
        match = CIK_TITLE_RE.search(title)
        if match:
            found = ticker_from_cik(match.group(1), cik_map, name_map, tickers)
            if found:
                return found
        match = CIK_URL_RE.search(link or "")
        if match:
            found = ticker_from_cik(match.group(1), cik_map, name_map, tickers)
            if found:
                return found

    match = EXCHANGE_RE.search(text)
    if match and match.group(1).upper() in tickers:
        return match.group(1).upper()

    for ticker in DOLLAR_RE.findall(text):
        ticker = ticker.upper()
        if ticker in tickers and ticker not in IGNORED:
            return ticker

    normalized = normalize_name(text)
    for company_name in sorted(name_map.keys(), key=len, reverse=True):
        if len(company_name) < 7:
            continue
        pattern = r"(?<![A-Z0-9])" + re.escape(company_name) + r"(?![A-Z0-9])"
        if re.search(pattern, normalized):
            candidates = name_map[company_name]
            if len(candidates) == 1:
                return next(iter(candidates))
    return None


# ============================================================
# SEC 8-K DOCUMENT TEXT
# ============================================================

def get_sec_filing_text(link):
    if not link or "sec.gov" not in link.lower():
        return ""
    try:
        match = CIK_URL_RE.search(link)
        if not match:
            return ""
        cik = normalize_cik(match.group(1))
        parts = urllib.parse.urlparse(link).path.strip("/").split("/")
        if len(parts) < 5:
            return ""
        accession = parts[4].replace("-", "")
        index_url = (
            f"https://www.sec.gov/Archives/edgar/data/{cik}/{accession}/index.json"
        )
        index_data = json.loads(fetch(index_url))
        files = index_data.get("directory", {}).get("item", [])
        candidates = [
            item.get("name", "") for item in files
            if item.get("name", "").lower().endswith((".htm", ".html"))
            and "index" not in item.get("name", "").lower()
        ]
        if not candidates:
            return ""
        candidates.sort(key=lambda name: (
            0 if "8-k" in name.lower() else 1, len(name)
        ))
        document_url = (
            f"https://www.sec.gov/Archives/edgar/data/{cik}/{accession}/{candidates[0]}"
        )
        raw = fetch(document_url).decode("utf-8", errors="ignore")
        return clean_text(raw)[:150000]
    except Exception as exc:
        print("SEC filing body error:", repr(exc))
        return ""


# ============================================================
# CATALYST CLASSIFICATION
# ============================================================

def match_dictionary(text, dictionary):
    lower = text.lower()
    found = {}
    for category, terms in dictionary.items():
        hits = [term for term in terms if term.lower() in lower]
        if hits:
            found[category] = hits[:8]
    return found


def analyze_news(text):
    catalysts = match_dictionary(text, CATALYSTS)
    negative = match_dictionary(text, NEGATIVE)
    risks = match_dictionary(text, RISKS)
    market = match_dictionary(text, MARKET_SIGNALS)

    progress = [
        term for term in PROGRESS_TERMS
        if term.lower() in text.lower()
    ]
    progress_event = [
        term for term in CLINICAL_PROGRESS_EVENTS
        if term.lower() in text.lower()
    ]

    # A bare "Phase 2" mention is context only, not a trigger.
    strong_or_regular_catalyst = bool(catalysts)
    progress_only = bool(progress_event) and not strong_or_regular_catalyst

    return {
        "catalysts": catalysts,
        "progress": progress[:8],
        "negative": negative,
        "risks": risks,
        "market": market,
        "triggered": (
            strong_or_regular_catalyst
            or bool(negative)
            or bool(risks)
            or bool(market)
            or progress_only
        ),
    }


def format_analysis(info):
    sections = []
    for heading, key in [
        ("급등 촉매", "catalysts"),
        ("임상·사업 진행", "progress"),
        ("악재·부정 결과", "negative"),
        ("워런트·희석·재무 위험", "risks"),
        ("수급·시장 이벤트", "market"),
    ]:
        sections.append(f"【{heading}】")
        value = info.get(key)
        if isinstance(value, dict) and value:
            for category, terms in value.items():
                sections.append(f"- {category}: {', '.join(terms)}")
        elif isinstance(value, list) and value:
            sections.append("- " + ", ".join(value))
        else:
            sections.append("- 감지된 항목 없음")
    return "\n".join(sections)


# ============================================================
# NEWS DISCOVERY / WATCHLIST
# ============================================================

def collect_news(seen, watchlist, cik_map, name_map, tickers):
    for feed_url in FEEDS:
        try:
            items = read_feed(feed_url)
            print("Feed OK:", feed_url, "items:", len(items))
        except Exception as exc:
            print("Feed error:", feed_url, repr(exc))
            continue

        is_sec = "sec.gov" in feed_url.lower()

        for item in items:
            item_id = item["id"]
            if not item_id or item_id in seen:
                continue

            title = item["title"]
            link = item["link"]
            body = ""

            if is_sec:
                body = get_sec_filing_text(link)
            if not body and link:
                body = get_article_text(link)

            full_text = " ".join([
                title, item["description"], body
            ])

            ticker = detect_ticker(
                title, full_text, link, is_sec,
                cik_map, name_map, tickers,
            )

            if not ticker:
                print("Ticker not found:", title[:140])
                seen.add(item_id)
                continue

            analysis = analyze_news(full_text)
            if not analysis["triggered"]:
                seen.add(item_id)
                continue

            # Keep the most recent discovery for each ticker.
            watchlist[ticker] = {
                "title": title,
                "link": link,
                "catalysts": analysis["catalysts"],
                "progress": analysis["progress"],
                "negative": analysis["negative"],
                "risks": analysis["risks"],
                "market": analysis["market"],
                "updated": datetime.now(timezone.utc).isoformat(),
            }
            seen.add(item_id)
            print("Added/updated watchlist:", ticker)


# ============================================================
# ALPACA 1-MINUTE BARS
# ============================================================

def get_bars(ticker):
    end = datetime.now(timezone.utc)
    start = end - timedelta(days=3)
    params = urllib.parse.urlencode({
        "timeframe": "1Min",
        "start": start.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "end": end.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "limit": 10000,
        "feed": "iex",
        "adjustment": "raw",
    })
    url = (
        f"https://data.alpaca.markets/v2/stocks/{urllib.parse.quote(ticker)}/bars?{params}"
    )
    headers = {
        "APCA-API-KEY-ID": ALPACA_KEY,
        "APCA-API-SECRET-KEY": ALPACA_SECRET,
    }
    data = json.loads(fetch(url, headers=headers, timeout=25))
    bars = data.get("bars", [])

    now = datetime.now(timezone.utc)
    completed = []
    for bar in bars:
        bar_time = datetime.fromisoformat(bar["t"].replace("Z", "+00:00"))
        if bar_time + timedelta(minutes=1) <= now:
            completed.append(bar)
    return completed[-150:]


def ema(values, period):
    if len(values) < period:
        return None
    value = sum(values[:period]) / period
    multiplier = 2 / (period + 1)
    for item in values[period:]:
        value = item * multiplier + value * (1 - multiplier)
    return value


def price_levels(bars):
    recent = bars[-30:]
    closes = [float(bar["c"]) for bar in bars]
    price = closes[-1]
    high = max(float(bar["h"]) for bar in recent)
    low = min(float(bar["l"]) for bar in recent)
    total_volume = sum(float(bar["v"]) for bar in recent)

    vwap = price
    if total_volume > 0:
        vwap = sum(
            ((float(b["h"]) + float(b["l"]) + float(b["c"])) / 3)
            * float(b["v"])
            for b in recent
        ) / total_volume

    ema9 = ema(closes[-40:], 9)
    support = min(price, max(low, min(vwap, ema9 or vwap)))
    resistance = high

    return {
        "price": price,
        "vwap": vwap,
        "support": support,
        "resistance": resistance,
        "entry_low": min(price, support) * 0.995,
        "entry_high": max(price, support) * 1.005,
        "breakout": resistance * 1.005,
        "stop": support * 0.98,
        "target1": resistance * 1.03,
        "target2": resistance * 1.07,
    }


# ============================================================
# ALERT GENERATION
# ============================================================

def scan_ticker(ticker, news, alert_state):
    bars = get_bars(ticker)
    print("Bars:", ticker, len(bars))

    if len(bars) < MIN_BARS + 1:
        print("Not enough bars, keep watching:", ticker, len(bars))
        return

    levels = price_levels(bars)
    if not MIN_PRICE <= levels["price"] <= MAX_PRICE:
        print("Outside price range:", ticker, levels["price"])
        return

    sent = alert_state.setdefault("sent", {})

    # Check the latest 5 completed candles to avoid missing a move
    # if one scheduled run is delayed.
    start_index = max(MIN_BARS, len(bars) - 5)
    for index in range(start_index, len(bars)):
        bar = bars[index]
        previous = bars[max(0, index - AVERAGE_BARS):index]
        if len(previous) < MIN_BARS:
            continue

        avg_volume = sum(float(b["v"]) for b in previous) / len(previous)
        volume = float(bar["v"])
        price = float(bar["c"])
        if avg_volume <= 0 or not MIN_PRICE <= price <= MAX_PRICE:
            continue

        ratio = volume / avg_volume
        if ratio < VOLUME_ALERT:
            continue

        bar_key = f"{ticker}|{bar['t']}"
        old_tier = int(sent.get(bar_key, 0))
        tier = 2 if ratio >= VOLUME_STRONG else 1
        if tier <= old_tier:
            continue

        number = int(alert_state.get("counter", 0)) + 1
        signal = "🔥 강한 신호" if tier == 2 else "🟢 거래량 증가"
        title = news.get("title", "뉴스 제목 없음")
        link = news.get("link", "")

        message = (
            f"📣 ALERT #{number}\n"
            f"{signal}\n\n"
            f"종목: {ticker}\n"
            f"가격: ${price:.4f}\n"
            f"거래량: 평균 대비 {ratio:.2f}배\n"
            f"현재 1분 거래량: {volume:,.0f}주\n"
            f"비교 평균: {avg_volume:,.0f}주\n"
            f"분봉 시각(UTC): {bar['t']}\n\n"
            f"【뉴스·공시】\n{title}\n"
        )
        if link:
            message += link + "\n"
        message += "\n" + format_analysis(news)
        message += (
            "\n\n【가격 레벨 참고】\n"
            f"관심 구간: ${levels['entry_low']:.4f} ~ ${levels['entry_high']:.4f}\n"
            f"돌파 참고: ${levels['breakout']:.4f}\n"
            f"최근 저항: ${levels['resistance']:.4f}\n"
            f"손절 참고: ${levels['stop']:.4f}\n"
            f"목표 참고 1: ${levels['target1']:.4f}\n"
            f"목표 참고 2: ${levels['target2']:.4f}\n"
            f"VWAP: ${levels['vwap']:.4f}\n\n"
            "※ 참고용 계산값이며 매수 추천·수익 보장이 아님.\n"
            "※ 거래량은 Alpaca IEX 데이터 기준이며 전체 거래소 통합 거래량과 다를 수 있음."
        )

        telegram_send(message)
        alert_state["counter"] = number
        sent[bar_key] = tier
        print("ALERT SENT:", number, ticker, "volume ratio:", round(ratio, 2))


# ============================================================
# MAIN
# ============================================================

def main():
    seen_data = load_json(SEEN_FILE, [])
    seen = set(seen_data if isinstance(seen_data, list) else [])

    watchlist = load_json(WATCH_FILE, {})
    if not isinstance(watchlist, dict):
        watchlist = {}

    old_alerts = load_json(ALERT_FILE, {})
    if not isinstance(old_alerts, dict):
        old_alerts = {}

    # Backward compatibility with the older alerts.json format.
    legacy_sent = {
        key: value for key, value in old_alerts.items()
        if key != "counter" and key != "sent"
        and isinstance(value, (int, float))
    }
    alert_state = {
        "counter": int(old_alerts.get("counter", 0)),
        "sent": old_alerts.get("sent", legacy_sent),
    }
    if not isinstance(alert_state["sent"], dict):
        alert_state["sent"] = {}

    print("Starting US penny-stock catalyst scanner")
    print(f"Price range: ${MIN_PRICE:.2f} - ${MAX_PRICE:.2f}")
    print("Volume alerts:", VOLUME_ALERT, "x /", VOLUME_STRONG, "x")

    cik_map, name_map, tickers = load_sec_company_maps()

    collect_news(seen, watchlist, cik_map, name_map, tickers)

    for ticker, news in list(watchlist.items()):
        try:
            scan_ticker(ticker, news, alert_state)
        except Exception as exc:
            print("Ticker scan error:", ticker, repr(exc))

    # Bound storage growth while preserving recent duplicate protection.
    save_json(SEEN_FILE, list(seen)[-5000:])
    save_json(WATCH_FILE, watchlist)
    save_json(ALERT_FILE, alert_state)

    print(
        "Scan finished.",
        "Watching:", len(watchlist),
        "Alert number:", alert_state["counter"],
    )


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print("FATAL BOT ERROR:", repr(exc))
        raise
