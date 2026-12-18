
import os
import re
import json
import html
import urllib.request
import urllib.parse
import urllib.error
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

TOKEN = os.environ["TELEGRAM_TOKEN"]
CHAT = os.environ["TELEGRAM_CHAT_ID"]

ALPACA_KEY = os.environ.get("ALPACA_API_KEY", "")
ALPACA_SECRET = os.environ.get("ALPACA_SECRET_KEY", "")

SEEN_FILE = "seen.json"

# 집중 탐색 가격대
MIN_PRICE = 1.00
MAX_PRICE = 5.00

# 거래량 기준
VOLUME_WARNING = 2.0
VOLUME_STRONG = 3.0

# IEX 최근 1분 거래량을 직전 20개 1분 봉 평균과 비교
AVERAGE_BARS = 20

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

GOOD = [
    "fda approval", "fda approves", "fda cleared",
    "fast track", "breakthrough therapy",
    "orphan drug", "phase 3", "phase 2", "phase 1",
    "positive topline", "positive top-line",
    "positive data", "positive results",
    "primary endpoint", "met primary endpoint",
    "clinical trial", "clinical study",
    "acquisition", "merger", "definitive agreement",
    "partnership", "license agreement", "collaboration",
    "strategic agreement", "contract awarded",
    "new contract", "patent granted",
    "510(k)", "ind clearance", "commercial launch",
    "purchase order", "received an order",
]

BAD = [
    "public offering", "registered direct offering",
    "private placement", "warrant", "reverse stock split",
    "going concern", "minimum bid", "at-the-market",
    "dilutive", "dilution", "share offering",
    "convertible notes", "debt offering",
]


def fetch(url, headers=None, timeout=20):
    h = {
        "User-Agent": "Mozilla/5.0 AlertBot/1.0",
        "Accept": "*/*",
    }
    if headers:
        h.update(headers)

    req = urllib.request.Request(url, headers=h)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def clean(value):
    value = re.sub(r"<[^>]+>", " ", value or "")
    return re.sub(r"\s+", " ", html.unescape(value)).strip()


def tag_text(element, name):
    for child in element.iter():
        if child.tag.split("}")[-1] == name:
            return child.text or ""
    return ""


def read_feed(url):
    items = []
    data = fetch(url)
    root = ET.fromstring(data)

    for element in root.iter():
        tag = element.tag.split("}")[-1]
        if tag not in ("item", "entry"):
            continue

        title = clean(tag_text(element, "title"))
        desc = clean(tag_text(element, "description"))
        if not desc:
            desc = clean(tag_text(element, "summary"))

        link = ""
        for child in element:
            if child.tag.split("}")[-1] == "link":
                link = child.attrib.get("href", "") or (child.text or "")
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


TICKER_RE = re.compile(
    r"\((?i:nasdaq|nyse american|nyse mkt|nyse|otcqb|otcqx|otc pink|otc)"
    r"[^:)]{0,25}:\s*([A-Z]{1,5})\)"
)



def find_ticker(item):
    text = item["title"] + " " + item["desc"]

    # 거래소 이름과 함께 표시된 티커
    match = TICKER_RE.search(text)
    if match:
        return match.group(1).upper()

    # 뉴스 제목에 단독 괄호로 표시된 티커
    matches = re.findall(r"\(([A-Z]{1,5})\)", text)

    ignored = {
        "USA", "CEO", "FDA", "SEC", "IPO",
        "LLC", "INC", "PLC", "NYSE", "NASDAQ"
    }

    for ticker in matches:
        if ticker not in ignored:
            return ticker

    return None


def get_volume_info(ticker):
    if not ALPACA_KEY or not ALPACA_SECRET:
        print("Alpaca API credentials missing")
        return None

    end = datetime.now(timezone.utc)
    start = end - timedelta(minutes=60)

    params = urllib.parse.urlencode({
        "timeframe": "1Min",
        "start": start.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "end": end.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "limit": 50,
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

    try:
        data = json.loads(fetch(url, headers=headers))
        bars = data.get("bars", [])

        if len(bars) < AVERAGE_BARS + 1:
            print("Not enough bars:", ticker, len(bars))
            return None

        latest = bars[-1]
        previous = bars[-(AVERAGE_BARS + 1):-1]

        volumes = [float(bar.get("v", 0)) for bar in previous]
        average = sum(volumes) / len(volumes)

        current_volume = float(latest.get("v", 0))
        ratio = current_volume / average if average else 0

        price = float(latest.get("c", 0))

        return {
            "price": price,
            "volume": current_volume,
            "average": average,
            "ratio": ratio,
        }

    except Exception as e:
        print("Alpaca error:", ticker, e)
        return None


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

    urllib.request.urlopen(request, timeout=20)


def keyword_hits(text, words):
    lower = text.lower()
    return [word for word in words if word in lower]


def process(item):
    text = item["title"] + " " + item["desc"]

    good = keyword_hits(text, GOOD)
    bad = keyword_hits(text, BAD)

    if not good:
        return

    ticker = find_ticker(item)

    if not ticker:
        print("Ticker not found:", item["title"])
        return

    quote = get_volume_info(ticker)

    if not quote:
        print("No quote:", ticker)
        return

    price = quote["price"]
    ratio = quote["ratio"]

    # $1~$5 가격대만 알림
    if price < MIN_PRICE or price > MAX_PRICE:
        print("Outside price range:", ticker, price)
        return

    # 평소 거래량의 2배 미만이면 알림 제외
    if ratio < VOLUME_WARNING:
        print("Volume below threshold:", ticker, ratio)
        return

    if ratio >= VOLUME_STRONG:
        signal = "🔥 강한 거래량 신호"
    else:
        signal = "🟢 거래량 증가 포착"

    message = (
        f"{signal}\n\n"
        f"종목: {ticker}\n"
        f"현재 가격: ${price:.4f}\n"
        f"최근 1분 거래량: {quote['volume']:,.0f}\n"
        f"직전 평균 거래량: {quote['average']:,.0f}\n"
        f"평소 대비 거래량: {ratio:.2f}배\n\n"
        f"호재 키워드: {', '.join(good)}"
    )

    if bad:
        message += (
            "\n\n⚠️ 악재 키워드 확인 필요:\n"
            + ", ".join(bad)
        )

    message += "\n\n" + item["link"]

    send(message)


def main():
    first_run = not os.path.exists(SEEN_FILE)

    if first_run:
        seen_list = []
    else:
        try:
            with open(SEEN_FILE, "r", encoding="utf-8") as f:
                seen_list = json.load(f)
        except Exception:
            seen_list = []

    seen = set(seen_list)
    new_items = []

    for url in FEEDS:
        try:
            items = read_feed(url)
            print("Feed OK:", url, len(items))

        except Exception as e:
            print("Feed error:", url, e)
            continue

        for item in items:
            item_id = item["id"]

            if item_id and item_id not in seen:
                seen.add(item_id)
                seen_list.append(item_id)
                new_items.append(item)

    if first_run:
        send(
            "✅ 봇 연결 성공!\n"
            "뉴스 감시를 시작합니다.\n\n"
            "가격대: $1~$5\n"
            "거래량 2배: 일반 포착\n"
            "거래량 3배: 강한 신호\n"
            "시세 데이터: Alpaca IEX"
        )

    else:
        for item in new_items:
            try:
                process(item)
            except Exception as e:
                print("Item error:", e)

    with open(SEEN_FILE, "w", encoding="utf-8") as f:
        json.dump(seen_list[-5000:], f)


if __name__ == "__main__":
    main()
