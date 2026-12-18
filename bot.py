
import os
import re
import json
import html
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

# =========================================================
# 기본 설정
# =========================================================

TOKEN = os.environ["TELEGRAM_TOKEN"]
CHAT = os.environ["TELEGRAM_CHAT_ID"]
ALPACA_KEY = os.environ["ALPACA_API_KEY"]
ALPACA_SECRET = os.environ["ALPACA_SECRET_KEY"]

MIN_PRICE = 1.0
MAX_PRICE = 5.0

WARNING_RATIO = 2.0
STRONG_RATIO = 3.0

AVERAGE_BARS = 20
RECENT_BARS = 5

SEEN_FILE = "seen.json"
WATCH_FILE = "watchlist.json"
ALERT_FILE = "alerts.json"

SEC_USER_AGENT = os.getenv(
    "SEC_USER_AGENT",
    "StockAlertBot/1.0 contact: admin@example.com"
)

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

# =========================================================
# 급등 촉매 키워드
# =========================================================

CATALYSTS = {
    "인수합병·바이아웃": [
        "merger",
        "acquisition",
        "acquire",
        "acquired",
        "to be acquired",
        "takeover",
        "buyout",
        "going private",
        "definitive merger agreement",
        "definitive acquisition agreement",
        "business combination",
        "strategic alternatives",
        "strategic review",
        "letter of intent",
        "LOI",
        "tender offer",
        "cash consideration",
        "all-cash transaction",
    ],

    "임상 성공·긍정 결과": [
        "positive topline",
        "positive top-line",
        "positive clinical results",
        "positive clinical data",
        "met primary endpoint",
        "met the primary endpoint",
        "met secondary endpoint",
        "met the primary and secondary endpoints",
        "statistically significant",
        "clinically meaningful",
        "demonstrated efficacy",
        "clinical success",
        "successful clinical trial",
        "positive phase 1 results",
        "positive phase 2 results",
        "positive phase 3 results",
        "positive phase 4 results",
        "encouraging clinical data",
        "significant improvement",
    ],

    "임상 단계·진행": [
        "phase 1",
        "phase i",
        "phase 2",
        "phase ii",
        "phase 3",
        "phase iii",
        "phase 4",
        "phase iv",
        "phase 1/2",
        "phase 2/3",
        "phase 1b",
        "phase 2b",
        "phase 3b",
        "clinical trial",
        "clinical study",
        "first patient dosed",
        "first patient enrolled",
        "first patient treated",
        "patient enrollment completed",
        "completed enrollment",
        "clinical trial initiation",
        "initiated phase",
        "dosing initiated",
        "interim analysis",
        "interim results",
        "topline results",
        "data readout",
    ],

    "FDA·규제 승인": [
        "FDA approval",
        "FDA approves",
        "FDA approved",
        "FDA clearance",
        "FDA cleared",
        "FDA authorization",
        "FDA grants",
        "FDA accepts NDA",
        "FDA accepts BLA",
        "NDA approval",
        "BLA approval",
        "PDUFA",
        "priority review",
        "fast track designation",
        "breakthrough therapy designation",
        "orphan drug designation",
        "accelerated approval",
        "emergency use authorization",
        "510(k) clearance",
        "de novo authorization",
        "IND clearance",
        "IND accepted",
        "regulatory approval",
        "regulatory clearance",
    ],

    "대형 계약·수주": [
        "major contract",
        "large contract",
        "multi-million dollar contract",
        "multimillion-dollar contract",
        "multi-year contract",
        "government contract",
        "federal contract",
        "defense contract",
        "contract awarded",
        "awarded contract",
        "contract win",
        "selected by",
        "purchase order",
        "received an order",
        "commercial agreement",
        "supply agreement",
        "strategic agreement",
        "long-term agreement",
        "record order",
        "major customer",
    ],

    "파트너십·라이선스": [
        "strategic partnership",
        "partnership agreement",
        "global partnership",
        "exclusive partnership",
        "collaboration agreement",
        "strategic collaboration",
        "license agreement",
        "licensing agreement",
        "exclusive license",
        "technology licensing",
        "joint development",
        "co-development",
        "distribution agreement",
        "commercial partnership",
    ],

    "특허·신기술·제품": [
        "patent granted",
        "patent issued",
        "patent approved",
        "patent allowance",
        "patent allowed",
        "exclusive patent",
        "patent protection",
        "breakthrough technology",
        "technology breakthrough",
        "successful demonstration",
        "commercial launch",
        "product launch",
        "first commercial sale",
        "market launch",
        "new product",
        "new platform",
        "production milestone",
    ],

    "투자·자금·기업 이벤트": [
        "strategic investment",
        "strategic investor",
        "non-dilutive funding",
        "government grant",
        "research grant",
        "milestone payment",
        "upfront payment",
        "investment agreement",
        "joint venture",
        "spin-off",
        "asset acquisition",
        "debt restructuring",
        "debt elimination",
        "secured financing",
        "funding secured",
    ],
}

# 임상 단계만 언급된 경우는 단독 호재로 취급하지 않음.
# 아래 표현이 함께 발견되면 촉매로 인정.
CLINICAL_CONFIRMATION = [
    "positive",
    "success",
    "successful",
    "met primary",
    "met the primary",
    "met secondary",
    "statistically significant",
    "topline",
    "top-line",
    "efficacy",
    "first patient",
    "enrollment completed",
    "completed enrollment",
    "dosing initiated",
    "interim results",
    "interim analysis",
    "data readout",
    "initiated phase",
]

# =========================================================
# 부정적 결과 별도 표시
# =========================================================

NEGATIVE = {
    "임상 실패·부정 결과": [
        "failed to meet primary endpoint",
        "failed to meet the primary endpoint",
        "did not meet primary endpoint",
        "did not meet the primary endpoint",
        "missed primary endpoint",
        "clinical trial failure",
        "negative topline",
        "negative top-line",
        "negative clinical results",
        "negative clinical data",
        "trial failed",
        "study failed",
        "clinical hold",
        "partial clinical hold",
        "full clinical hold",
        "safety concerns",
        "adverse events",
        "discontinued development",
        "program discontinued",
    ],

    "FDA 거절·규제 문제": [
        "FDA rejection",
        "FDA rejects",
        "complete response letter",
        "CRL",
        "clinical hold",
        "FDA warning letter",
        "application rejected",
        "not approved",
        "approval delayed",
        "regulatory setback",
    ],

    "계약·거래 취소": [
        "agreement terminated",
        "terminated agreement",
        "deal terminated",
        "transaction terminated",
        "acquisition terminated",
        "merger terminated",
        "partnership terminated",
        "contract cancelled",
        "contract canceled",
        "withdraws guidance",
    ],
}

# =========================================================
# 워런트·전환사채 등 위험 정보
# =========================================================

RISK = {
    "워런트": [
        "warrant",
        "common warrant",
        "pre-funded warrant",
        "warrant exercise",
        "warrant inducement",
        "cashless exercise",
    ],

    "전환사채": [
        "convertible note",
        "convertible notes",
        "convertible debt",
        "convertible senior notes",
        "conversion price",
        "convertible debenture",
    ],

    "유상증자·공모": [
        "public offering",
        "registered direct offering",
        "private placement",
        "underwritten offering",
        "share offering",
        "follow-on offering",
        "offering price",
    ],

    "주식 희석": [
        "dilution",
        "dilutive",
        "issuance of shares",
        "additional shares",
        "potential shares",
        "common stock issuance",
    ],

    "ATM": [
        "at-the-market",
        "at the market offering",
        "ATM offering",
        "equity distribution agreement",
    ],

    "재판매 등록": [
        "resale registration",
        "selling shareholders",
        "registration statement",
        "selling stockholders",
    ],

    "역분할": [
        "reverse stock split",
        "reverse split",
        "share consolidation",
    ],

    "재무 위험": [
        "going concern",
        "substantial doubt",
        "default",
        "debt restructuring",
        "liquidity concerns",
        "insufficient cash",
    ],
}

IGNORED = {
    "USA", "CEO", "FDA", "SEC", "IPO", "LLC",
    "INC", "PLC", "NYSE", "NASDAQ", "THE",
    "FOR", "AND", "WITH", "FROM", "NEW",
    "ALL", "NOW", "ARE", "HAS", "WAS",
    "CAN", "OUR", "ITS", "YOU", "OUT",
    "API", "USD", "EUR", "AI", "TV",
    "NEWS", "EPS", "CFO", "COO", "CTO",
    "PHASE", "NDA", "BLA", "PDUFA",
}

EXCHANGE_RE = re.compile(
    r"\b(?:NASDAQ|NYSE(?:\s+AMERICAN|\s+MKT)?|"
    r"AMEX|OTCQB|OTCQX|OTC(?:\s+PINK)?)"
    r"\s*[:\-]\s*\$?([A-Z]{1,5})\b",
    re.I,
)

DOLLAR_RE = re.compile(r"\$([A-Z]{1,5})\b")
PAREN_RE = re.compile(r"\(([A-Z]{1,5})\)")
CIK_RE = re.compile(
    r"/Archives/edgar/data/(\d{1,10})/",
    re.I,
)

# =========================================================
# 기본 통신 및 파일 함수
# =========================================================

def fetch(url, headers=None, timeout=25):
    h = {
        "User-Agent": SEC_USER_AGENT,
        "Accept-Encoding": "gzip, deflate",
    }

    if headers:
        h.update(headers)

    req = urllib.request.Request(url, headers=h)

    with urllib.request.urlopen(req, timeout=timeout) as response:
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

    req = urllib.request.Request(
        f"https://api.telegram.org/bot{TOKEN}/sendMessage",
        data=data,
    )

    result = json.loads(
        urllib.request.urlopen(req, timeout=25).read()
    )

    if not result.get("ok"):
        raise RuntimeError(str(result))

    print("Telegram sent")


# =========================================================
# 텍스트 정리 및 RSS 파싱
# =========================================================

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

        if not desc:
            desc = clean(tag_text(element, "content"))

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


# =========================================================
# SEC 기업 데이터베이스
# =========================================================

def get_sec_maps():
    try:
        data = json.loads(
            fetch(
                "https://www.sec.gov/files/company_tickers.json"
            )
        )

        cik_map = {}
        name_map = {}

        for company in data.values():
            ticker = company.get("ticker", "").upper()
            name = company.get("title", "").upper()
            cik = str(company.get("cik_str", ""))

            if not ticker:
                continue

            if cik:
                cik_map[cik.lstrip("0")] = ticker

            if name:
                name_map[name] = ticker

        print("SEC company database:", len(cik_map))

        return cik_map, name_map

    except Exception as e:
        print("SEC map error:", repr(e))
        return {}, {}


def get_sec_ticker_from_cik(cik, cik_map):
    cik = str(cik).lstrip("0")

    if cik in cik_map:
        return cik_map[cik]

    try:
        cik10 = cik.zfill(10)

        url = (
            "https://data.sec.gov/submissions/"
            f"CIK{cik10}.json"
        )

        data = json.loads(fetch(url))

        tickers = data.get("tickers", [])

        if tickers:
            ticker = tickers[0].upper()
            cik_map[cik] = ticker

            print("SEC CIK ticker found:", cik, ticker)

            return ticker

    except Exception as e:
        print("SEC CIK lookup error:", cik, repr(e))

    return None


# =========================================================
# SEC 공시 본문 가져오기
# =========================================================

def get_sec_filing_text(link):
    if not link or "sec.gov" not in link.lower():
        return ""

    try:
        match = CIK_RE.search(link)

        if not match:
            return ""

        cik = match.group(1).lstrip("0")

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

        files = index_data.get("directory", {}).get(
            "item", []
        )

        candidates = []

        for file_info in files:
            name = file_info.get("name", "")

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

        raw = fetch(
            document_url,
            timeout=20,
        ).decode("utf-8", errors="ignore")

        text = clean(raw)

        print("SEC filing body fetched:", document)

        return text[:200000]

    except Exception as e:
        print("SEC filing body error:", repr(e))
        return ""


# =========================================================
# 티커 추출
# =========================================================

def normalize_company_text(text):
    text = re.sub(r"[^A-Z0-9 ]", " ", text.upper())
    return re.sub(r"\s+", " ", text).strip()


def find_ticker(item, cik_map, name_map):
    text = (
        item.get("title", "")
        + " "
        + item.get("desc", "")
    )

    link = item.get("link", "")
    item_id = item.get("id", "")

    # 1. SEC CIK로 티커 확인
    for source in (link, item_id):
        cik_match = CIK_RE.search(source)

        if cik_match:
            ticker = get_sec_ticker_from_cik(
                cik_match.group(1),
                cik_map,
            )

            if ticker:
                return ticker

    # 2. 거래소 표기
    match = EXCHANGE_RE.search(text)

    if match:
        ticker = match.group(1).upper()

        if ticker not in IGNORED:
            return ticker

    # 3. $TICKER 표기
    for ticker in DOLLAR_RE.findall(text):
        ticker = ticker.upper()

        if ticker not in IGNORED:
            return ticker

    # 4. (TICKER) 표기
    for ticker in PAREN_RE.findall(text):
        ticker = ticker.upper()

        if ticker not in IGNORED:
            return ticker

    # 5. SEC 기업명과 뉴스 본문 비교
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


# =========================================================
# 촉매 및 위험 요소 분석
# =========================================================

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


def analyze_catalysts(text):
    matches = find_matches(text, CATALYSTS)

    negative = find_matches(text, NEGATIVE)

    risks = find_matches(text, RISK)

    clinical_terms = matches.get(
        "임상 단계·진행",
        [],
    )

    other_catalysts = {
        key: value
        for key, value in matches.items()
        if key != "임상 단계·진행"
    }

    clinical_confirmation = [
        word for word in CLINICAL_CONFIRMATION
        if word.lower() in text.lower()
    ]

    # 임상 단계만 언급된 기사는 단독 촉매로 확정하지 않음.
    clinical_trigger = (
        bool(clinical_terms)
        and bool(clinical_confirmation)
    )

    triggered = bool(other_catalysts) or clinical_trigger

    return {
        "triggered": triggered,
        "catalysts": matches,
        "negative": negative,
        "risks": risks,
        "clinical_confirmation": clinical_confirmation,
    }


def format_analysis(info):
    lines = []

    catalysts = info.get("catalysts", {})

    lines.append("【급등 촉매 키워드】")

    if catalysts:
        for category, words in catalysts.items():
            lines.append(
                f"- {category}: {', '.join(words[:8])}"
            )
    else:
        lines.append("- 확인된 촉매 없음")

    negative = info.get("negative", {})

    lines.append("\n【부정적 결과·주의 사항】")

    if negative:
        for category, words in negative.items():
            lines.append(
                f"- {category}: {', '.join(words[:8])}"
            )
    else:
        lines.append("- 수집 문서에서 부정 키워드 미발견")

    risks = info.get("risks", {})

    lines.append("\n【기업 위험 정보】")

    if risks:
        for category, words in risks.items():
            lines.append(
                f"- {category}: {', '.join(words[:8])}"
            )
    else:
        lines.append(
            "- 관련 키워드 미발견 "
            "(위험 요소가 없다는 뜻은 아님)"
        )

    return "\n".join(lines)


# =========================================================
# 뉴스 수집 및 감시 종목 등록
# =========================================================

def get_article(link):
    if not link:
        return ""

    try:
        raw = fetch(
            link,
            timeout=20,
        ).decode("utf-8", errors="ignore")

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
            item_id = item["id"]

            if not item_id or item_id in seen:
                continue

            text = (
                item.get("title", "")
                + " "
                + item.get("desc", "")
            )

            is_sec = "sec.gov" in item.get(
                "link", ""
            ).lower()

            article = ""

            # SEC 공시는 공시 본문까지 가져온다.
            if is_sec:
                article = get_sec_filing_text(
                    item.get("link", "")
                )

            # 일반 뉴스는 본문까지 확인한다.
            if not article and item.get("link"):
                article = get_article(
                    item.get("link", "")
                )

            text += " " + article

            ticker = find_ticker(
                {
                    "title": item.get("title", ""),
                    "desc": text,
                    "link": item.get("link", ""),
                    "id": item_id,
                },
                cik_map,
                name_map,
            )

            if not ticker:
                print(
                    "Ticker not found:",
                    item.get("title", "")[:150],
                )

                # 티커를 못 찾은 뉴스는 다음 실행 때 재검사.
                continue

            analysis = analyze_catalysts(text)

            # 촉매가 없는 뉴스는 감시 종목으로 등록하지 않는다.
            if not analysis["triggered"]:
                print(
                    "No catalyst:",
                    ticker,
                    item.get("title", "")[:120],
                )

                seen.add(item_id)
                continue

            watchlist[ticker] = {
                "title": item.get("title", ""),
                "link": item.get("link", ""),
                "catalysts": analysis["catalysts"],
                "negative": analysis["negative"],
                "risks": analysis["risks"],
                "updated": datetime.now(
                    timezone.utc
                ).isoformat(),
            }

            seen.add(item_id)

            print(
                "Added:",
                ticker,
                "Catalysts:",
                list(analysis["catalysts"].keys()),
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


# =========================================================
# Alpaca 거래량 데이터
# =========================================================

def get_bars(ticker):
    end = datetime.now(timezone.utc)
    start = end - timedelta(minutes=180)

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


# =========================================================
# 가격 분석
# =========================================================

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

    closes = [float(b["c"]) for b in bars]
    recent = bars[-30:]

    price = closes[-1]

    recent_high = max(
        float(b["h"]) for b in recent
    )

    recent_low = min(
        float(b["l"]) for b in recent
    )

    total_volume = sum(
        float(b["v"]) for b in recent
    )

    if total_volume > 0:
        vwap = sum(
            (
                float(b["h"])
                + float(b["l"])
                + float(b["c"])
            ) / 3 * float(b["v"])
            for b in recent
        ) / total_volume
    else:
        vwap = price

    ema9 = ema(closes[-30:], 9)
    ema20 = ema(closes[-40:], 20)

    support = max(
        recent_low,
        min(
            vwap,
            ema9 if ema9 else vwap,
        ),
    )

    resistance = recent_high

    entry_low = min(support, price) * 0.995
    entry_high = max(support, price) * 1.005

    breakout = resistance * 1.005
    stop = support * 0.98

    target1 = resistance * 1.03
    target2 = resistance * 1.07

    return {
        "price": price,
        "vwap": vwap,
        "ema9": ema9,
        "ema20": ema20,
        "support": support,
        "resistance": resistance,
        "entry_low": entry_low,
        "entry_high": entry_high,
        "breakout": breakout,
        "stop": stop,
        "target1": target1,
        "target2": target2,
    }


# =========================================================
# 거래량 급증 감지 및 텔레그램 알림
# =========================================================

def scan_ticker(ticker, info, alerts):
    try:
        bars = get_bars(ticker)

        print(
            "Bars:",
            ticker,
            len(bars),
        )

        if len(bars) < AVERAGE_BARS + 1:
            print("Not enough bars:", ticker)
            return

        first = max(
            AVERAGE_BARS,
            len(bars) - RECENT_BARS,
        )

        analysis = price_analysis(bars)

        if not analysis:
            return

        for i in range(first, len(bars)):
            current = bars[i]

            previous = bars[
                i - AVERAGE_BARS:i
            ]

            volumes = [
                float(b.get("v", 0))
                for b in previous
            ]

            average = sum(volumes) / len(volumes)

            volume = float(
                current.get("v", 0)
            )

            bar_price = float(
                current.get("c", 0)
            )

            if average <= 0:
                continue

            if not MIN_PRICE <= bar_price <= MAX_PRICE:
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
                f"현재 가격: ${bar_price:.4f}\n"
                f"거래량: {ratio:.2f}배\n"
                f"1분 거래량: {volume:,.0f}주\n"
                f"직전 평균: {average:,.0f}주\n"
                f"봉 시간 UTC: {bar_time}\n\n"
                f"【뉴스 및 공시】\n"
                f"{info.get('title', '정보 없음')}\n"
            )

            if info.get("link"):
                message += info["link"] + "\n"

            analysis_info = {
                "catalysts": info.get("catalysts", {}),
                "negative": info.get("negative", {}),
                "risks": info.get("risks", {}),
            }

            message += "\n\n"
            message += format_analysis(
                analysis_info
            )

            message += (
                "\n\n【가격 분석 참고】\n"
                f"매수 관심 구간: "
                f"${analysis['entry_low']:.3f}"
                f" ~ ${analysis['entry_high']:.3f}\n"
                f"돌파 확인 가격: "
                f"${analysis['breakout']:.3f}\n"
                f"최근 저항: "
                f"${analysis['resistance']:.3f}\n"
                f"손절 참고: "
                f"${analysis['stop']:.3f}\n"
                f"목표 참고 1차: "
                f"${analysis['target1']:.3f}\n"
                f"목표 참고 2차: "
                f"${analysis['target2']:.3f}\n"
                f"VWAP: ${analysis['vwap']:.3f}\n"
            )

            message += (
                "\n※ 가격 구간은 최근 분봉 기반 참고치이며 "
                "미래 가격이나 실제 지지·저항을 보장하지 않음.\n"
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


# =========================================================
# 메인 실행
# =========================================================

def main():
    seen = set(
        load_json(SEEN_FILE, [])
    )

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
