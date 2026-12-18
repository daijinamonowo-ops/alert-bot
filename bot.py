import os, re, json, html
import urllib.request, urllib.parse
import xml.etree.ElementTree as ET

TOKEN = os.environ["TELEGRAM_TOKEN"]
CHAT = os.environ["TELEGRAM_CHAT_ID"]
SEEN_FILE = "seen.json"
MAX_PRICE = 20  # 이 가격보다 비싼 종목은 제외

FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.globenewswire.com/RssFeed/orgclass/1/feedTitle/GlobeNewswire%20-%20News%20about%20Public%20Companies",
]

GOOD = ["fda approv", "fast track", "breakthrough", "orphan drug",
        "phase 3", "phase 2", "phase 1", "topline", "top-line",
        "positive data", "positive results", "primary endpoint",
        "definitive agreement", "acquisition", "merger", "partnership",
        "license agreement", "collaboration", "contract", "patent",
        "510(k)", "ind clearance", "clearance", "approval",
        "order", "launch"]

BAD = ["public offering", "registered direct", "private placement",
       "warrant", "reverse stock split", "delist", "going concern",
       "minimum bid", "at-the-market", "deficiency", "dilut"]


def fetch(url, timeout=20):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (alert-bot)"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def clean(t):
    t = re.sub(r"<[^>]+>", " ", t or "")
    return re.sub(r"\s+", " ", html.unescape(t)).strip()


def read_feed(url):
    items = []
    root = ET.fromstring(fetch(url))
    for it in root.iter("item"):
        link = (it.findtext("link") or "").strip()
        items.append({
            "id": (it.findtext("guid") or link).strip(),
            "title": clean(it.findtext("title")),
            "desc": clean(it.findtext("description")),
            "link": link,
        })
    return items


TICKER_RE = re.compile(
    r"\((?i:nasdaq|nyse american|nyse mkt|nyse|otcqb|otcqx|otc pink|otc)[^:)]{0,25}:\s*([A-Z]{1,5})\)"
)


def find_ticker(item):
    m = TICKER_RE.search(item["title"] + " " + item["desc"])
    if m:
        return m.group(1)
    try:
        page = clean(fetch(item["link"]).decode("utf-8", "ignore"))[:20000]
        m = TICKER_RE.search(page)
        if m:
            return m.group(1)
    except Exception as e:
        print("page error", e)
    return None


def get_quote(ticker):
    try:
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{ticker}?range=10d&interval=1d"
        r = json.loads(fetch(url))["chart"]["result"][0]
        q = r["indicators"]["quote"][0]
        closes = [c for c in q["close"] if c]
        vols = [v for v in q["volume"] if v]
        price = r["meta"]["regularMarketPrice"]
        pct = (price / closes[-2] - 1) * 100 if len(closes) >= 2 else None
        ratio = None
        if len(vols) >= 2:
            avg = sum(vols[:-1]) / len(vols[:-1])
            ratio = vols[-1] / avg if avg else None
        return price, pct, ratio
    except Exception as e:
        print("quote error", ticker, e)
        return None


def send(text):
    data = urllib.parse.urlencode({
        "chat_id": CHAT, "text": text, "disable_web_page_preview": "true"
    }).encode()
    urllib.request.urlopen(
        urllib.request.Request(f"https://api.telegram.org/bot{TOKEN}/sendMessage", data=data),
        timeout=20)


def hits(text, words):
    t = text.lower()
    return [w for w in words if w in t]


def process(it):
    text = it["title"] + " " + it["desc"]
    good, bad = hits(text, GOOD), hits(text, BAD)
    if not good:
        return
    ticker = find_ticker(it)
    line = "시세 정보 없음"
    if ticker:
        q = get_quote(ticker)
        if q:
            price, pct, ratio = q
            if price > MAX_PRICE:
                return
            line = f"현재 ${price:.4f}"
            if pct is not None:
                line += f" ({pct:+.1f}%)"
            if ratio:
                line += f" | 거래량 평소의 {ratio:.1f}배"
    msg = f"🟢 [호재 후보] {ticker or '티커 미확인'}\n{it['title']}\n\n키워드: {', '.join(good)}\n{line}"
    if bad:
        msg += f"\n⚠️ 악재 키워드 같이 있음: {', '.join(bad)}"
    msg += f"\n{it['link']}"
    send(msg)


def main():
    first_run = not os.path.exists(SEEN_FILE)
    seen_list = [] if first_run else json.load(open(SEEN_FILE))
    seen = set(seen_list)
    new_items = []
    for url in FEEDS:
        try:
            items = read_feed(url)
        except Exception as e:
            print("feed error", url, e)
            continue
        for it in items:
            if it["id"] and it["id"] not in seen:
                seen.add(it["id"])
                seen_list.append(it["id"])
                new_items.append(it)
    if first_run:
        send("✅ 봇 연결 성공! 지금부터 새 호재 공시·뉴스가 나오면 알려드립니다.")
    else:
        for it in new_items:
            try:
                process(it)
            except Exception as e:
                print("item error", e)
    json.dump(seen_list[-5000:], open(SEEN_FILE, "w"))


main()
