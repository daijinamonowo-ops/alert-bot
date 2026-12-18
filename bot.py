
import os
import re
import json
import html
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

# =====================================================
# SETTINGS
# =====================================================

TOKEN = os.environ["TELEGRAM_TOKEN"]
CHAT = os.environ["TELEGRAM_CHAT_ID"]
ALPACA_KEY = os.environ["ALPACA_API_KEY"]
ALPACA_SECRET = os.environ["ALPACA_SECRET_KEY"]

MIN_PRICE = 1.0
MAX_PRICE = 5.0

WARNING_RATIO = 2.0
STRONG_RATIO = 3.0

AVERAGE_BARS = 20
MIN_BARS = 10
RECENT_BARS = 5

SEEN_FILE = "seen.json"
WATCH_FILE = "watchlist.json"
ALERT_FILE = "alerts.json"

SEC_USER_AGENT = os.getenv(
    "SEC_USER_AGENT",
    "StockAlertBot contact admin@example.com"
)

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

IGNORED = {
    "USA", "CEO", "FDA", "SEC", "IPO", "LLC",
    "INC", "PLC", "NYSE", "NASDAQ", "AMEX",
    "THE", "FOR", "AND", "WITH", "FROM",
    "NEW", "ALL", "NOW", "ARE", "HAS",
    "WAS", "CAN", "OUR", "ITS", "YOU",
    "OUT", "API", "USD", "EUR", "AI",
    "TV", "NEWS", "EPS", "CFO", "COO",
    "CTO", "PHASE", "NDA", "BLA", "PDUFA",
}

# =====================================================
# CATALYST KEYWORDS
# =====================================================

CATALYSTS = {
    "인수합병·바이아웃": [
        "merger", "acquisition", "acquire", "acquired",
        "takeover", "buyout", "going private",
        "definitive merger agreement",
        "definitive acquisition agreement",
        "business combination", "strategic alternatives",
        "strategic review", "tender offer",
        "cash consideration", "asset acquisition",
    ],

    "임상 성공·긍정 결과": [
        "positive topline", "positive top-line",
        "positive clinical results", "positive clinical data",
        "met primary endpoint", "met the primary endpoint",
        "met secondary endpoint",
        "statistically significant",
        "clinically meaningful", "clinical success",
        "successful clinical trial",
        "positive phase 1 results",
        "positive phase 2 results",
        "positive phase 3 results",
        "positive phase 4 results",
        "encouraging clinical data",
        "significant improvement",
    ],

    "임상 단계·진행": [
        "phase 1", "phase i", "phase 2", "phase ii",
        "phase 3", "phase iii", "phase 4", "phase iv",
        "phase 1/2", "phase 2/3",
        "phase 1b", "phase 2b", "phase 3b",
        "clinical trial", "clinical study",
        "first patient dosed", "first patient enrolled",
        "first patient treated", "completed enrollment",
        "patient enrollment completed",
        "clinical trial initiation",
        "initiated phase", "dosing initiated",
        "interim analysis", "interim results",
        "topline results", "data readout",
    ],

    "FDA·규제 승인": [
        "FDA approval", "FDA approves", "FDA approved",
        "FDA clearance", "FDA cleared",
        "FDA authorization", "FDA grants",
        "FDA accepts NDA", "FDA accepts BLA",
        "NDA approval", "BLA approval", "PDUFA",
        "priority review", "fast track designation",
        "breakthrough therapy designation",
        "orphan drug designation", "accelerated approval",
        "emergency use authorization", "510(k) clearance",
        "de novo authorization", "IND clearance",
        "IND accepted", "regulatory approval",
        "regulatory clearance",
    ],

    "대형 계약·수주": [
        "major contract", "large contract",
        "multi-million dollar contract",
        "multimillion-dollar contract",
        "multi-year contract", "government contract",
        "federal contract", "defense contract",
        "contract awarded", "awarded contract",
        "contract win", "selected by",
        "purchase order", "received an order",
        "commercial agreement", "supply agreement",
        "strategic agreement", "long-term agreement",
        "record order", "major customer",
    ],

    "파트너십·라이선스": [
        "strategic partnership", "partnership agreement",
        "global partnership", "exclusive partnership",
        "collaboration agreement", "strategic collaboration",
        "license agreement", "licensing agreement",
        "exclusive license", "technology licensing",
        "joint development", "co-development",
        "distribution agreement", "commercial partnership",
    ],

    "특허·신기술·제품": [
        "patent granted", "patent issued",
        "patent approved", "patent allowance",
        "patent allowed", "exclusive patent",
        "patent protection", "breakthrough technology",
        "technology breakthrough", "successful demonstration",
        "commercial launch", "product launch",
        "first commercial sale", "market launch",
        "new product", "new platform",
        "production milestone",
    ],

    "투자·자금·기업 이벤트": [
        "strategic investment", "strategic investor",
        "non-dilutive funding", "government grant",
        "research grant", "milestone payment",
        "upfront payment", "investment agreement",
        "joint venture", "spin-off",
        "debt restructuring", "debt elimination",
        "funding secured",
    ],
}

CLINICAL_CONFIRMATION = [
    "positive", "success", "successful",
    "met primary", "met the primary",
    "met secondary", "statistically significant",
    "topline", "top-line", "efficacy",
    "first patient", "enrollment completed",
    "completed enrollment", "dosing initiated",
    "interim results", "interim analysis",
    "data readout", "initiated phase",
]

NEGATIVE = {
    "임상 실패·부정 결과": [
        "failed to meet primary endpoint",
        "failed to meet the primary endpoint",
        "did not meet primary endpoint",
        "did not meet the primary endpoint",
        "missed primary endpoint",
        "clinical trial failure",
        "negative topline", "negative top-line",
        "negative clinical results",
        "negative clinical data", "trial failed",
        "study failed", "clinical hold",
        "partial clinical hold", "full clinical hold",
        "safety concerns", "adverse events",
        "discontinued development",
    ],

    "FDA 거절·규제 문제": [
        "FDA rejection", "FDA rejects",
        "complete response letter", "CRL",
        "FDA warning letter", "application rejected",
        "not approved", "approval delayed",
        "regulatory setback",
    ],

    "계약·거래 취소": [
        "agreement terminated", "terminated agreement",
        "deal terminated", "transaction terminated",
        "acquisition terminated", "merger terminated",
        "partnership terminated", "contract cancelled",
        "contract canceled", "withdraws guidance",
    ],
}

RISK = {
    "워런트": [
        "warrant", "common warrant", "pre-funded warrant",
        "warrant exercise", "warrant inducement",
        "cashless exercise",
    ],

    "전환사채": [
        "convertible note", "convertible notes",
        "convertible debt", "convertible senior notes",
        "conversion price", "convertible debenture",
    ],

    "유상증자·공모": [
        "public offering", "registered direct offering",
        "private placement", "underwritten offering",
        "share offering", "follow-on offering",
        "offering price",
    ],

    "주식 희석": [
        "dilution", "dilutive", "issuance of shares",
        "additional shares", "potential shares",
        "common stock issuance",
    ],

    "ATM": [
        "at-the-market", "at the market offering",
        "ATM offering", "equity distribution agreement",
    ],

    "재판매 등록": [
        "resale registration", "selling shareholders",
        "registration statement", "selling stockholders",
    ],

    "역분할": [
        "reverse stock split", "reverse split",
        "share consolidation",
    ],

    "재무 위험": [
        "going concern", "substantial doubt",
        "default", "debt restructuring",
        "liquidity concerns", "insufficient cash",
    ],
}

# =====================================================
# HTTP / FILES
# =====================================================

def fetch(url, headers=None, timeout=25):
    h = {
        "User-Agent": SEC_USER_AGENT,
        "Accept-Encoding": "gzip, deflate",
    }

    if headers:
        h.update(headers)

    request = urllib.request.Request(url, headers=h)

    with urllib.request.urlopen(request, timeout=timeout) as response:
        return response.read()


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)


def send(message):
    data = urllib.parse.urlencode({
        "chat_id": CHAT,
        "text": message,
        "disable_web_page_preview": "true",
    }).encode()

    request = urllib.request.Request(
        f"https://api.telegram.org/bot{TOKEN}/sendMessage",
        data=data,
    )

    result = json.loads(
        urllib.request.urlopen(request, timeout=25).read()
    )

    if not result.get("ok"):
        raise RuntimeError(str(result))

    print("Telegram sent")


# =====================================================
# TEXT / RSS
# =====================================================

def clean(value):
    value = re.sub(
        r"<(script|style).*?</\1>",
        " ",
        value or "",
        flags=re.I | re.S,
    )

    value = re.sub(r"<[^>]+>", " ", value)

    return re.sub(
        r"\s+",
        " ",
        html.unescape(value),
    ).strip()


def tag_text(element, name):
    for child in element.iter():
        if child.tag.split("}")[-1] == name:
            return child.text or ""

    return ""


def read_feed(url):
    root = ET.fromstring(fetch(url))
    items = []

    for element in root.iter():
        if element.tag.split("}")[-1] not in ("item", "entry"):
            continue

        title = clean(tag_text(element, "title"))
        desc = clean(tag_text(element, "description"))

        if not desc:
            desc = clean(tag_text(element, "summary"))

        link = ""

        for child in element:
            if child.tag.split("}")[-1] == "link":
                link = (
                    child.attrib.get("href", "")
                    or child.text
                    or ""
                )

                if link:
                    break

        item_id = (
            tag_text(element, "guid")
            or tag_text(element, "id")
            or link
            or title
        )

        items.append({
            "id": item_id.strip(),
            "title": title,
            "desc": desc,
            "link": link.strip(),
        })

    return items


# =====================================================
# SEC COMPANY DATABASE
# =====================================================

def normalize_cik(value):
    digits = re.sub(r"\D", "", str(value or ""))

    if not digits:
        return ""

    return digits.lstrip("0") or "0"


def get_sec_maps():
    try:
        raw = fetch(
            "https://www.sec.gov/files/company_tickers.json"
        )

        data = json.loads(raw)

        cik_map = {}
        name_map = {}

        for company in data.values():
            ticker = str(
                company.get("ticker", "")
            ).upper().strip()

            name = str(
                company.get("title", "")
            ).upper().strip()

            cik = normalize_cik(
                company.get("cik_str", "")
            )

            if not ticker:
                continue

            if cik:
                cik_map[cik] = ticker

            if name:
                name_map[name] = ticker

        print(
            "SEC company database:",
            len(cik_map),
        )

        return cik_map, name_map

    except Exception as e:
        print("SEC map error:", repr(e))
        return {}, {}


def get_ticker_by_cik(cik, cik_map):
    cik = normalize_cik(cik)

    if not cik:
        return None

    if cik in cik_map:
        return cik_map[cik]

    # SEC submissions fallback
    try:
        cik10 = cik.zfill(10)

        url = (
            "https://data.sec.gov/submissions/"
            f"CIK{cik10}.json"
        )

        data = json.loads(fetch(url))

        tickers = data.get("tickers", [])

        if tickers:
            ticker = str(tickers[0]).upper()
            cik_map[cik] = ticker

            print(
                "CIK lookup success:",
                cik,
                ticker,
            )

            return ticker

    except Exception as e:
        print(
            "CIK lookup error:",
            cik,
            repr(e),
        )

    return None


# =====================================================
# TICKER DETECTION
# =====================================================

CIK_TITLE_RE = re.compile(
    r"\((\d{6,10})\)\s*\(Filer\)",
    re.I,
)

CIK_ANY_RE = re.compile(
    r"\bCIK\s*[:#]?\s*(\d{6,10})\b",
    re.I,
)

CIK_URL_RE = re.compile(
    r"/Archives/edgar/data/(\d{1,10})/",
    re.I,
)

EXCHANGE_RE = re.compile(
    r"\b(?:NASDAQ|NYSE(?:\s+AMERICAN|\s+MKT)?|"
    r"AMEX|OTCQB|OTCQX|OTC(?:\s+PINK)?)"
    r"\s*[:\-]\s*\$?([A-Z]{1,5})\b",
    re.I,
)

DOLLAR_RE = re.compile(r"\$([A-Z]{1,5})\b")


def normalize_company_text(text):
    text = re.sub(
        r"[^A-Z0-9 ]",
        " ",
        text.upper(),
    )

    return re.sub(r"\s+", " ", text).strip()


def find_ticker(item, cik_map, name_map):
    title = item.get("title", "")
    text = title + " " + item.get("desc", "")
    link = item.get("link", "")

    # 1. SEC 공시 제목의 CIK 번호
    match = CIK_TITLE_RE.search(title)

    if match:
        ticker = get_ticker_by_cik(
            match.group(1),
            cik_map,
        )

        if ticker:
            print(
                "Ticker found from SEC title:",
                ticker,
            )

            return ticker

    # 2. CIK 표기
    match = CIK_ANY_RE.search(text)

    if match:
        ticker = get_ticker_by_cik(
            match.group(1),
            cik_map,
        )

        if ticker:
            return ticker

    # 3. SEC 링크의 CIK
    match = CIK_URL_RE.search(link)

    if match:
        ticker = get_ticker_by_cik(
            match.group(1),
            cik_map,
        )

        if ticker:
            return ticker

    # 4. 거래소가 명시된 티커
    match = EXCHANGE_RE.search(text)

    if match:
        ticker = match.group(1).upper()

        if ticker not in IGNORED:
            return ticker

    # 5. $TICKER 표기
    for ticker in DOLLAR_RE.findall(text):
        ticker = ticker.upper()

        if ticker not in IGNORED:
            return ticker

    # 6. SEC 기업명 대조
    normalized = normalize_company_text(text)

    for name in sorted(
        name_map,
        key=len,
        reverse=True,
    ):
        normalized_name = normalize_company_text(name)

        if len(normalized_name) < 5:
            continue

        pattern = (
            r"(?<![A-Z0-9])"
            + re.escape(normalized_name)
            + r"(?![A-Z0-9])"
        )

        if re.search(pattern, normalized):
            return name_map[name]

    return None


# =====================================================
# SEC FILING BODY
# =====================================================

def get_sec_filing_text(link):
    if not link or "sec.gov" not in link.lower():
        return ""

    try:
        match = CIK_URL_RE.search(link)

        if not match:
            return ""

        cik = normalize_cik(match.group(1))
        path = urllib.parse.urlparse(link).path
        parts = path.strip("/").split("/")

        if len(parts) < 5:
            return ""

        accession = parts[4].replace("-", "")

        index_url = (
            "https://www.sec.gov/Archives/edgar/data/"
            f"{cik}/{accession}/index.json"
        )

        index_data = json.loads(fetch(index_url))

        files = index_data.get(
            "directory", {}
        ).get("item", [])

        candidates = []

        for item in files:
            name = item.get("name", "")

            if (
                name.lower().endswith((".htm", ".html"))
                and "index" not in name.lower()
                and not name.lower().startswith("r")
            ):
                candidates.append(name)

        if not candidates:
            return ""

        document = candidates[0]

        document_url = (
            "https://www.sec.gov/Archives/edgar/data/"
            f"{cik}/{accession}/{document}"
        )

        raw = fetch(document_url).decode(
            "utf-8",
            errors="ignore",
        )

        print("SEC filing body fetched:", document)

        return clean(raw)[:200000]

    except Exception as e:
        print("SEC filing body error:", repr(e))
        return ""


# =====================================================
# CATALYST / RISK ANALYSIS
# =====================================================

def find_matches(text, dictionary):
    lower = text.lower()
    result = {}

    for category, words in dictionary.items():
        found = [
            word for word in words
            if word.lower() in lower
        ]

        if found:
            result[category] = found

    return result


def analyze_text(text):
    catalysts = find_matches(text, CATALYSTS)
    negative = find_matches(text, NEGATIVE)
    risks = find_matches(text, RISK)

    clinical_terms = catalysts.get(
        "임상 단계·진행",
        [],
    )

    clinical_confirmation = [
        word for word in CLINICAL_CONFIRMATION
        if word.lower() in text.lower()
    ]

    other_catalysts = {
        key: value
        for key, value in catalysts.items()
        if key != "임상 단계·진행"
    }

    clinical_trigger = (
        bool(clinical_terms)
        and bool(clinical_confirmation)
    )

    triggered = (
        bool(other_catalysts)
        or clinical_trigger
    )

    return {
        "triggered": triggered,
        "catalysts": catalysts,
        "negative": negative,
        "risks": risks,
    }


def format_analysis(info):
    lines = ["【급등 촉매】"]

    catalysts = info.get("catalysts", {})

    if catalysts:
        for category, words in catalysts.items():
            lines.append(
                f"- {category}: {', '.join(words[:6])}"
            )
    else:
        lines.append("- 촉매 키워드 미발견")

    lines.append("\n【부정적 결과】")

    negative = info.get("negative", {})

    if negative:
        for category, words in negative.items():
            lines.append(
                f"- {category}: {', '.join(words[:6])}"
            )
    else:
        lines.append("- 부정 키워드 미발견")

    lines.append("\n【워런트·희석 등 위험 정보】")

    risks = info.get("risks", {})

    if risks:
        for category, words in risks.items():
            lines.append(
                f"- {category}: {', '.join(words[:6])}"
            )
    else:
        lines.append("- 관련 키워드 미발견 (위험이 없다는 뜻은 아님)")

    return "\n".join(lines)


# =====================================================
# NEWS COLLECTION
# =====================================================

def get_article(link):
    if not link:
        return ""

    try:
        raw = fetch(link, timeout=20).decode(
            "utf-8",
            errors="ignore",
        )

        return clean(raw)[:150000]

    except Exception as e:
        print("Article error:", repr(e))
        return ""


def collect_news(seen, watchlist, cik_map, name_map):
    for url in FEEDS:
        try:
            items = read_feed(url)

            print(
                "Feed OK:",
                url,
                len(items),
            )

        except Exception as e:
            print("Feed error:", url, repr(e))
            continue

        for item in items:
            item_id = item.get("id", "")

            if not item_id or item_id in seen:
                continue

            title = item.get("title", "")
            desc = item.get("desc", "")
            link = item.get("link", "")

            is_sec = "sec.gov" in link.lower()

            article = ""

            if is_sec:
                article = get_sec_filing_text(link)

            if not article and link:
                article = get_article(link)

            full_text = (
                title + " " + desc + " " + article
            )

            ticker = find_ticker(
                {
                    "title": title,
                    "desc": full_text,
                    "link": link,
                },
                cik_map,
                name_map,
            )

            if not ticker:
                print(
                    "Ticker not found:",
                    title[:150],
                )

                # 티커 미발견 기사는 다시 검사할 수 있도록 유지
                continue

            analysis = analyze_text(full_text)

            if not analysis["triggered"]:
                print(
                    "No catalyst:",
                    ticker,
                    title[:120],
                )

                seen.add(item_id)
                continue

            watchlist[ticker] = {
                "title": title,
                "link": link,
                "catalysts": analysis["catalysts"],
                "negative": analysis["negative"],
                "risks": analysis["risks"],
                "updated": datetime.now(
                    timezone.utc
                ).isoformat(),
            }

            seen.add(item_id)

            print(
                "Added to watchlist:",
                ticker,
            )

            if analysis["risks"]:
                print(
                    "Risk information:",
                    ticker,
                    analysis["risks"],
                )

            if analysis["negative"]:
                print(
                    "Negative information:",
                    ticker,
                    analysis["negative"],
                )


# =====================================================
# ALPACA BARS
# =====================================================

def get_bars(ticker):
    end = datetime.now(timezone.utc)
    start = end - timedelta(minutes=240)

    params = urllib.parse.urlencode({
        "timeframe": "1Min",
        "start": start.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "end": end.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "limit": 100,
        "feed": "iex",
    })

    url = (
        "https://data.alpaca.markets/v2/stocks/"
        + urllib.parse.quote(ticker)
        + "/bars?"
        + params
    )

    headers = {
        "APCA-API-KEY-ID": ALPACA_KEY,
        "APCA-API-SECRET-KEY": ALPACA_SECRET,
    }

    result = json.loads(
        fetch(url, headers=headers)
    )

    bars = result.get("bars", [])

    now = datetime.now(timezone.utc)
    completed = []

    for bar in bars:
        bar_time = datetime.fromisoformat(
            bar["t"].replace("Z", "+00:00")
        )

        if bar_time + timedelta(minutes=1) <= now:
            completed.append(bar)

    return completed


# =====================================================
# PRICE ANALYSIS
# =====================================================

def ema(values, period):
    if len(values) < period:
        return None

    result = sum(values[:period]) / period
    multiplier = 2 / (period + 1)

    for value in values[period:]:
        result = (
            value * multiplier
            + result * (1 - multiplier)
        )

    return result


def price_analysis(bars):
    if not bars:
        return None

    recent = bars[-30:]

    closes = [
        float(bar["c"])
        for bar in bars
    ]

    price = closes[-1]

    high = max(
        float(bar["h"])
        for bar in recent
    )

    low = min(
        float(bar["l"])
        for bar in recent
    )

    total_volume = sum(
        float(bar["v"])
        for bar in recent
    )

    if total_volume > 0:
        vwap = sum(
            (
                float(bar["h"])
                + float(bar["l"])
                + float(bar["c"])
            ) / 3 * float(bar["v"])
            for bar in recent
        ) / total_volume
    else:
        vwap = price

    ema9 = ema(closes[-30:], 9)
    ema20 = ema(closes[-40:], 20)

    support = min(
        price,
        max(
            low,
            min(vwap, ema9 if ema9 else vwap),
        ),
    )

    resistance = high

    return {
        "price": price,
        "vwap": vwap,
        "ema9": ema9,
        "ema20": ema20,
        "support": support,
        "resistance": resistance,
        "entry_low": min(support, price) * 0.995,
        "entry_high": max(support, price) * 1.005,
        "breakout": resistance * 1.005,
        "stop": support * 0.98,
        "target1": resistance * 1.03,
        "target2": resistance * 1.07,
    }


# =====================================================
# VOLUME SCAN
# =====================================================

def scan_ticker(ticker, info, alerts):
    try:
        bars = get_bars(ticker)

        print(
            "Bars:",
            ticker,
            len(bars),
        )

        if len(bars) < MIN_BARS + 1:
            print(
                "Not enough bars, keep watching:",
                ticker,
            )
            return

        price_info = price_analysis(bars)

        if not price_info:
            return

        # 20개가 없어도 확보된 과거 봉으로 평균 계산
        for i in range(
            max(1, len(bars) - RECENT_BARS),
            len(bars),
        ):
            current = bars[i]

            previous = bars[
                max(0, i - AVERAGE_BARS):i
            ]

            if len(previous) < MIN_BARS:
                continue

            volumes = [
                float(bar.get("v", 0))
                for bar in previous
            ]

            average = sum(volumes) / len(volumes)

            volume = float(
                current.get("v", 0)
            )

            price = float(
                current.get("c", 0)
            )

            if average <= 0:
                continue

            if not MIN_PRICE <= price <= MAX_PRICE:
                continue

            ratio = volume / average

            if ratio < WARNING_RATIO:
                continue

            bar_time = current["t"]
            key = ticker + "|" + bar_time

            tier = (
                2 if ratio >= STRONG_RATIO
                else 1
            )

            if tier <= alerts.get(key, 0):
                continue

            signal = (
                "🔥 강한 거래량 신호"
                if tier == 2
                else "🟢 거래량 증가 포착"
            )

            message = (
                f"{signal}\n"
                f"종목: {ticker}\n"
                f"현재 가격: ${price:.4f}\n"
                f"거래량: {ratio:.2f}배\n"
                f"1분 거래량: {volume:,.0f}주\n"
                f"비교 평균: {average:,.0f}주\n"
                f"봉 시간 UTC: {bar_time}\n\n"
                f"【뉴스·공시】\n"
                f"{info.get('title', '정보 없음')}\n"
            )

            if info.get("link"):
                message += info["link"] + "\n"

            message += "\n"

            message += format_analysis({
                "catalysts": info.get("catalysts", {}),
                "negative": info.get("negative", {}),
                "risks": info.get("risks", {}),
            })

            message += (
                "\n\n【가격 분석 참고】\n"
                f"매수 관심 구간: "
                f"${price_info['entry_low']:.3f}"
                f" ~ ${price_info['entry_high']:.3f}\n"
                f"돌파 확인 가격: "
                f"${price_info['breakout']:.3f}\n"
                f"최근 저항: "
                f"${price_info['resistance']:.3f}\n"
                f"손절 참고: "
                f"${price_info['stop']:.3f}\n"
                f"목표 참고 1차: "
                f"${price_info['target1']:.3f}\n"
                f"목표 참고 2차: "
                f"${price_info['target2']:.3f}\n"
                f"VWAP: ${price_info['vwap']:.3f}\n\n"
                "※ 가격은 최근 분봉 기준 참고치이며 "
                "매매 결과를 보장하지 않음.\n"
                "※ 거래량은 Alpaca IEX 데이터 기준."
            )

            send(message)

            alerts[key] = tier

            print(
                "ALERT:",
                ticker,
                ratio,
            )

    except Exception as e:
        print(
            "Scan error:",
            ticker,
            repr(e),
        )


# =====================================================
# MAIN
# =====================================================

def main():
    seen_data = load_json(
        SEEN_FILE,
        [],
    )

    if isinstance(seen_data, list):
        seen = set(seen_data)
    else:
        seen = set()

    watchlist = load_json(
        WATCH_FILE,
        {},
    )

    alerts = load_json(
        ALERT_FILE,
        {},
    )

    print("Starting stock alert bot")

    cik_map, name_map = get_sec_maps()

    collect_news(
        seen,
        watchlist,
        cik_map,
        name_map,
    )

    print(
        "Watching:",
        len(watchlist),
    )

    # 거래량 데이터가 부족해도 watchlist에서 제거하지 않음
    for ticker, info in list(watchlist.items()):
        scan_ticker(
            ticker,
            info,
            alerts,
        )

    save_json(
        SEEN_FILE,
        list(seen)[-5000:],
    )

    save_json(
        WATCH_FILE,
        watchlist,
    )

    if len(alerts) > 5000:
        alerts = dict(
            list(alerts.items())[-3000:]
        )

    save_json(
        ALERT_FILE,
        alerts,
    )

    print(
        "Scan finished. Watching:",
        len(watchlist),
    )


if __name__ == "__main__":
    main()
