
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
    "strategic agreement", "contract awarded", "new contract",
    "patent granted", "510(k)", "ind clearance",
    "commercial launch", "purchase order", "received an order",
]

BAD = [
    "public offering", "registered direct offering",
    "private placement", "warrant", "reverse stock split",
    "going concern", "minimum bid", "at-the-market",
    "dilutive", "dilution", "share offering",
    "convertible notes", "debt offering",
]

TICKER_RE = re.compile(
    r"\((?i:nasdaq|nyse american|nyse mkt|nyse|otcqb|otcqx|otc pink|otc)"
    r"[^:)]{0,25}:\s*([A-Z]{1,5})\)"
)

IGNORED = {
    "USA", "CEO", "FDA", "SEC", "IPO", "LLC",
    "INC", "PLC", "NYSE", "NASDAQ", "THE"
}


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)


def fetch(url, headers=None, timeout=25):
    h = {"User-Agent": "Mozilla/5.0 AlertBot/1.0"}
    if headers:
        h.update(headers)
    req = urllib.request.Request(url, headers=h)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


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
    fetch(req.full_url, headers={
        "Content-Type": "application/x-www-form-urlencoded"
    }) if False else urllib.request.urlopen(req, timeout=25).read()


def clean(value):
    value = re.sub(r"<[^>]+>", " ", value or "")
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
                link = child.attrib.get("href", "") or child.text or ""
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


def find_ticker(item):
    text = item["title"] + " " + item["desc"]
    match = TICKER_RE.search(text)
    if match:
        return match.group(1).upper()

    for ticker in re.findall(r"\(([A-Z]{1,5})\)", text):
        if ticker not in IGNORED:
            return ticker

    return None


def hits(text, words):
    lower = text.lower()
    return [word for word in words if word in lower]


def collect_news(seen, watchlist):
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

            seen.add(item_id)

            text = item["title"] + " " + item["desc"]
            good = hits(text, GOOD)
            bad = hits(text, BAD)

            if not good:
                continue

            ticker = find_ticker(item)
            if not ticker:
                print("Ticker not found:", item["title"])
                continue

            watchlist[ticker] = {
                "title": item["title"],
                "link": item["link"],
                "good": good,
                "bad": bad,
            }
            print("Added to watchlist:", ticker)


def get_bars(ticker):
    end = datetime.now(timezone.utc)
    start = end - timedelta(minutes=90)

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
        + "/bars?" + params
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


def scan_ticker(ticker, info, alerts):
    try:
        bars = get_bars(ticker)

        if len(bars) < AVERAGE_BARS + 1:
            print("Not enough bars:", ticker, len(bars))
            return

        first = max(AVERAGE_BARS, len(bars) - RECENT_BARS)

        for i in range(first, len(bars)):
            current = bars[i]
            previous = bars[i - AVERAGE_BARS:i]

            volumes = [float(b.get("v", 0)) for b in previous]
            average = sum(volumes) / len(volumes)

            volume = float(current.get("v", 0))
            price = float(current.get("c", 0))

            if average <= 0 or not MIN_PRICE <= price <= MAX_PRICE:
                continue

            ratio = volume / average
            if ratio < WARNING_RATIO:
                continue

            bar_time = current["t"]
            key = ticker + "|" + bar_time

            tier = 2 if ratio >= STRONG_RATIO else 1
            previous_tier = alerts.get(key, 0)

            if tier <= previous_tier:
                continue

            signal = (
                "🔥 강한 거래량 신호"
                if tier == 2 else "🟢 거래량 증가 포착"
            )

            message = (
                f"{signal}\n\n"
                f"종목: {ticker}\n"
                f"현재 가격: ${price:.4f}\n"
                f"1분 거래량: {volume:,.0f}주\n"
                f"직전 20개 1분봉 평균: {average:,.0f}주\n"
                f"평균 대비 거래량: {ratio:.2f}배\n"
                f"봉 시간(UTC): {bar_time}\n\n"
                f"호재 키워드: {', '.join(info['good'])}"
            )

            if info.get("bad"):
                message += (
                    "\n\n⚠️ 악재 키워드 확인:\n"
                    + ", ".join(info["bad"])
                )

            if info.get("link"):
                message += "\n\n" + info["link"]

            send(message)
            alerts[key] = tier
            print("ALERT:", ticker, ratio)

    except Exception as e:
        print("Scan error:", ticker, e)


def main():
    seen = set(load_json(SEEN_FILE, []))
    watchlist = load_json(WATCH_FILE, {})
    alerts = load_json(ALERT_FILE, {})

    collect_news(seen, watchlist)

    for ticker, info in list(watchlist.items()):
        scan_ticker(ticker, info, alerts)

    save_json(SEEN_FILE, list(seen)[-5000:])
    save_json(WATCH_FILE, watchlist)

    # 최근 알림 기록만 보관
    if len(alerts) > 5000:
        alerts = dict(list(alerts.items())[-3000:])

    save_json(ALERT_FILE, alerts)
    print("Scan finished. Watching:", len(watchlist))


if __name__ == "__main__":
    main()
