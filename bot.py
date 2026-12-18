
import os
import re
import json
import html
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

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

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

GOOD = [
    "fda approval", "fda approves", "fda cleared",
    "fast track", "breakthrough therapy", "orphan drug",
    "phase 3", "phase 2", "phase 1",
    "positive topline", "positive top-line",
    "positive data", "positive results",
    "primary endpoint", "met primary endpoint",
    "clinical trial", "clinical study",
    "acquisition", "merger", "definitive agreement",
    "partnership", "license agreement", "collaboration",
    "strategic agreement", "contract awarded",
    "new contract", "patent granted", "510(k)",
    "ind clearance", "commercial launch",
    "purchase order", "received an order",
    "revenue growth", "record revenue",
    "earnings beat", "government contract",
    "selected by", "awarded contract",
]

RISK = {
    "워런트": [
        "warrant", "common warrant",
        "pre-funded warrant", "warrant exercise",
    ],
    "전환사채": [
        "convertible note", "convertible debt",
        "convertible senior notes",
        "conversion price",
    ],
    "유상증자·공모": [
        "public offering", "registered direct offering",
        "private placement", "underwritten offering",
        "share offering",
    ],
    "주식 희석": [
        "dilution", "dilutive", "issuance of shares",
        "additional shares", "potential shares",
    ],
    "ATM": [
        "at-the-market", "atm offering",
        "equity distribution agreement",
    ],
    "재판매 등록": [
        "resale registration", "selling shareholders",
        "registration statement",
    ],
    "역분할": [
        "reverse stock split", "reverse split",
    ],
    "재무 위험": [
        "going concern", "substantial doubt",
        "default", "debt restructuring",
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
}

EXCHANGE_RE = re.compile(
    r"\b(?:NASDAQ|NYSE(?:\s+AMERICAN|\s+MKT)?|"
    r"AMEX|OTCQB|OTCQX|OTC(?:\s+PINK)?)"
    r"\s*[:\-]\s*\$?([A-Z]{1,5})\b",
    re.I,
)

DOLLAR_RE = re.compile(r"\$([A-Z]{1,5})\b")
PAREN_RE = re.compile(r"\(([A-Z]{1,5})\)")
CIK_RE = re.compile(r"/Archives/edgar/data/(\d{1,10})/", re.I)


def fetch(url, headers=None, timeout=25):
    h = {"User-Agent": "StockAlertBot contact admin@example.com"}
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


def clean(value):
    value = re.sub(
        r"<(script|style).*?</\1>",
        " ",
        value or "",
        flags=re.I | re.S,
    )
    value = re.sub(r"<[^>]+>", " ", value)
    return re.sub(r"\s+", " ", html.unescape(value)).strip()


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


def get_sec_maps():
    try:
        data = json.loads(
            fetch("https://www.sec.gov/files/company_tickers.json")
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
        print("SEC map error:", e)
        return {}, {}


def get_article(link):
    if not link:
        return ""

    try:
        raw = fetch(link, timeout=15).decode(
            "utf-8", errors="ignore"
        )
        return clean(raw)[:100000]
    except Exception as e:
        print("Article error:", e)
        return ""


def find_ticker(item, cik_map, name_map):
    text = (
        item.get("title", "")
        + " "
        + item.get("desc", "")
    )

    link = item.get("link", "")

    match = EXCHANGE_RE.search(text)
    if match:
        return match.group(1).upper()

    cik_match = CIK_RE.search(link)
    if cik_match:
        cik = cik_match.group(1).lstrip("0")
        if cik in cik_map:
            return cik_map[cik]

    for ticker in DOLLAR_RE.findall(text):
        ticker = ticker.upper()
        if ticker not in IGNORED:
            return ticker

    for ticker in PAREN_RE.findall(text):
        ticker = ticker.upper()
        if ticker not in IGNORED:
            return ticker

    normalized = re.sub(
        r"[^A-Z0-9 ]",
        " ",
        text.upper(),
    )

    for name in sorted(name_map, key=len, reverse=True):
        if len(name) >= 8 and name in normalized:
            return name_map[name]

    return None


def find_risks(text):
    lower = text.lower()
    result = {}

    for category, words in RISK.items():
        found = [word for word in words if word in lower]

        if found:
            result[category] = found

    return result


def find_good(text):
    lower = text.lower()
    return [word for word in GOOD if word in lower]


def collect_news(seen, watchlist, cik_map, name_map):
    for url in FEEDS:
        try:
            items = read_feed(url)
            print("Feed OK:", url, len(items))
        except Exception as e:
            print("Feed error:", url, e)
            continue

        for item in items:
            item_id = item["id"]

            if not item_id or item_id in seen:
                continue

            text = item["title"] + " " + item["desc"]

            ticker = find_ticker(item, cik_map, name_map)

            article = ""

            if not ticker and item.get("link"):
                article = get_article(item["link"])
                text += " " + article

                ticker = find_ticker(
                    {
                        "title": item["title"],
                        "desc": article,
                        "link": item["link"],
                    },
                    cik_map,
                    name_map,
                )

            if not ticker:
                print("Ticker not found:", item["title"])
                # 티커가 안 나온 뉴스는 다음 실행 때 재검사
                continue

            good = find_good(text)
            risks = find_risks(text)

            # 호재 키워드가 없어도 티커와 공시가 확인되면
            # 종목을 감시 목록에 등록한다.
            watchlist[ticker] = {
                "title": item["title"],
                "link": item["link"],
                "good": good,
                "risks": risks,
                "updated": datetime.now(
                    timezone.utc
                ).isoformat(),
            }

            seen.add(item_id)

            print("Added:", ticker, "Good:", good)

            if risks:
                print("Risk information:", ticker, risks)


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

    result = json.loads(fetch(url, headers=headers))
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
    highs = [float(b["h"]) for b in bars]
    lows = [float(b["l"]) for b in bars]
    volumes = [float(b["v"]) for b in bars]

    price = closes[-1]

    recent = bars[-30:]
    recent_high = max(float(b["h"]) for b in recent)
    recent_low = min(float(b["l"]) for b in recent)

    total_volume = sum(volumes[-30:])

    if total_volume > 0:
        vwap = sum(
            (
                float(b["h"])
                + float(b["l"])
                + float(b["c"])
            ) / 3 * float(b["v"])
            for b in bars[-30:]
        ) / total_volume
    else:
        vwap = price

    ema9 = ema(closes[-30:], 9)
    ema20 = ema(closes[-40:], 20)

    support = max(
        recent_low,
        min(vwap, ema9 if ema9 else vwap),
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


def scan_ticker(ticker, info, alerts):
    try:
        bars = get_bars(ticker)

        print("Bars:", ticker, len(bars))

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

        price = analysis["price"]

        # 가격 분석은 참고용으로만 계산한다.
        # 거래량 신호는 기존 1~5달러 조건을 유지한다.

        for i in range(first, len(bars)):
            current = bars[i]
            previous = bars[i - AVERAGE_BARS:i]

            volumes = [
                float(b.get("v", 0))
                for b in previous
            ]

            average = sum(volumes) / len(volumes)
            volume = float(current.get("v", 0))
            bar_price = float(current.get("c", 0))

            if average <= 0:
                continue

            if not MIN_PRICE <= bar_price <= MAX_PRICE:
                continue

            ratio = volume / average

            if ratio < WARNING_RATIO:
                continue

            bar_time = current["t"]
            key = ticker + "|" + bar_time

            tier = 2 if ratio >= STRONG_RATIO else 1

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

            good = info.get("good", [])

            message += (
                "\n【호재 키워드】\n"
                + (
                    ", ".join(good)
                    if good else "확인된 키워드 없음"
                )
            )

            risks = info.get("risks", {})

            message += "\n\n【기업 위험 정보】\n"

            if risks:
                for category, words in risks.items():
                    message += (
                        f"- {category}: "
                        f"{', '.join(words)}\n"
                    )
            else:
                message += (
                    "현재 수집한 뉴스에서 관련 키워드 미발견\n"
                    "※ 위험 요소가 없다는 뜻은 아님\n"
                )

            message += (
                "\n【가격 분석 참고】\n"
                f"매수 관심 구간: "
                f"${analysis['entry_low']:.3f}"
                f" ~ ${analysis['entry_high']:.3f}\n"
                f"돌파 확인 가격: "
                f"${analysis['breakout']:.3f}\n"
                f"예상 저항: "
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
                "실제 지지·저항이나 미래 가격을 보장하지 않음."
            )

            send(message)

            alerts[key] = tier

            print("ALERT:", ticker, ratio)

    except Exception as e:
        print("Scan error:", ticker, repr(e))


def main():
    seen = set(load_json(SEEN_FILE, []))
    watchlist = load_json(WATCH_FILE, {})
    alerts = load_json(ALERT_FILE, {})

    print("Starting stock alert bot")

    cik_map, name_map = get_sec_maps()

    collect_news(
        seen,
        watchlist,
        cik_map,
        name_map,
    )

    print("Watching:", len(watchlist))

    for ticker, info in list(watchlist.items()):
        scan_ticker(ticker, info, alerts)

    save_json(
        SEEN_FILE,
        list(seen)[-5000:],
    )

    save_json(WATCH_FILE, watchlist)

    if len(alerts) > 5000:
        alerts = dict(
            list(alerts.items())[-3000:]
        )

    save_json(ALERT_FILE, alerts)

    print(
        "Scan finished. Watching:",
        len(watchlist),
    )


if __name__ == "__main__":
    main()
