import os
import re
import json
import html
import time
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

# ============================================================
# SETTINGS
# ============================================================
TELEGRAM_TOKEN = os.environ["TELEGRAM_TOKEN"]
TELEGRAM_CHAT_ID = os.environ["TELEGRAM_CHAT_ID"]
ALPACA_KEY = os.environ.get("ALPACA_API_KEY", "")
ALPACA_SECRET = os.environ.get("ALPACA_SECRET_KEY", "")
SEC_USER_AGENT = os.environ.get("SEC_USER_AGENT", "PennyStockNewsAlert contact admin@example.com")

MIN_PRICE = 0.10
MAX_PRICE = 5.00

SEEN_FILE = "seen.json"
WATCHLIST_FILE = "watchlist.json"
ALERTS_FILE = "alerts.json"

RSS_FEEDS = [
    "https://www.prnewswire.com/rss/news-releases-list.rss",
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type=8-K&company=&dateb=&owner=include&count=100&output=atom",
]

# Catalyst wording: a detected catalyst is sent even if volume is low or unavailable.
CATALYSTS = {
    "임상/FDA": [
        "positive topline", "positive results", "met primary endpoint",
        "primary endpoint", "clinical trial results", "phase 1", "phase 2",
        "phase 3", "phase 4", "fda approval", "fda clears", "fda clearance",
        "fda accepts", "nda accepted", "bla accepted", "fast track",
        "breakthrough therapy", "orphan drug", "clinical hold lifted",
        "first patient dosed", "enrollment completed", "interim analysis",
        "임상", "임상시험", "주요 평가변수", "1차 평가지표", "fda 승인",
        "패스트트랙", "희귀의약품",
    ],
    "계약/수주": [
        "contract award", "awarded a contract", "wins contract",
        "purchase order", "government contract", "multi-year contract",
        "definitive agreement", "selected by", " 공급 계약", "계약 수주",
        "정부 계약", "대형 계약",
    ],
    "인수합병/매각": [
        "acquisition", "to acquire", "acquires", "merger agreement",
        "business combination", "take-private", "strategic alternatives",
        "buyout", "definitive merger", "인수합병", "합병 계약", "매각",
    ],
    "기술/AI/반도체": [
        "commercial launch", "commercial deployment", "production agreement",
        "mass production", "patent granted", "breakthrough technology",
        "ai chip", "semiconductor", "robotics", "artificial intelligence",
        "상용화", "양산", "특허 등록", "기술 개발 성공",
    ],
    "파트너십/라이선스": [
        "strategic partnership", "licensing agreement", "license agreement",
        "collaboration agreement", "distribution agreement",
        "exclusive partnership", "research collaboration",
        "전략적 제휴", "라이선스 계약", "공동 개발",
    ],
    "에너지/광물/우주/방산": [
        "discovery", "high-grade", "resource estimate", "mineral resource",
        "drilling results", "oil discovery", "gas discovery",
        " nasa contract", "space contract", "defense contract",
        "방산 계약", "광물 발견", "자원량", "시추 결과",
    ],
    "실적/자금/사업성과": [
        "record revenue", "record sales", "raises guidance",
        "raises full-year outlook", "profitability", "turned profitable",
        "major investment", "strategic investment", "funding commitment",
        "매출 급증", "흑자 전환", "실적 개선", "대규모 투자",
    ],
}

RISK_TERMS = {
    "워런트": ["warrant", "warrants", "exercise price"],
    "전환사채/전환증권": ["convertible note", "convertible debenture", "convertible preferred"],
    "유상증자/공모": ["public offering", "registered direct offering", "underwritten offering", "private placement"],
    "ATM/희석": ["at-the-market", "atm offering", "equity distribution agreement", "dilution", "dilutive"],
    "주식 재매각": ["resale registration", "selling stockholders", "shelf registration"],
    "역분할": ["reverse stock split", "reverse split"],
    "상장/거래 위험": ["deficiency notice", "minimum bid price", "delisting", "trading suspension", "going concern"],
    "소송/규제": ["securities class action", "subpoena", "sec investigation", "regulatory investigation"],
}

NEGATIVE_TERMS = [
    "offering", "going concern", "bankruptcy", "chapter 11", "delisting",
    "trading suspension", "clinical hold", "failed to meet", "missed primary endpoint",
    "terminated", "default", "restructuring",
]

def log(*args):
    print(datetime.now(timezone.utc).isoformat(), *args, flush=True)

def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default

def save_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)

def fetch(url, headers=None, timeout=20):
    req_headers = {"User-Agent": SEC_USER_AGENT, "Accept": "*/*"}
    if headers:
        req_headers.update(headers)
    req = urllib.request.Request(url, headers=req_headers)
    with urllib.request.urlopen(req, timeout=timeout) as response:
        return response.read()

def clean_text(value):
    value = re.sub(r"<script.*?</script>", " ", value or "", flags=re.I | re.S)
    value = re.sub(r"<style.*?</style>", " ", value, flags=re.I | re.S)
    value = re.sub(r"<[^>]+>", " ", value)
    value = html.unescape(value)
    return re.sub(r"\s+", " ", value).strip()

def send_telegram(message):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    payload = urllib.parse.urlencode({
        "chat_id": TELEGRAM_CHAT_ID,
        "text": message,
        "parse_mode": "HTML",
        "disable_web_page_preview": "true",
    }).encode()
    data = fetch(url, headers={"Content-Type": "application/x-www-form-urlencoded"}, timeout=20)
    # POST separately; urllib Request must carry payload.
    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/x-www-form-urlencoded"})
    with urllib.request.urlopen(req, timeout=20) as response:
        result = json.loads(response.read().decode("utf-8"))
    if not result.get("ok"):
        raise RuntimeError(f"Telegram API error: {result}")
    return result

def load_sec_tickers():
    urls = [
        "https://www.sec.gov/files/company_tickers_exchange.json",
        "https://www.sec.gov/files/company_tickers.json",
    ]
    mapping = {}
    for url in urls:
        try:
            raw = json.loads(fetch(url, headers={"Accept": "application/json"}, timeout=30).decode("utf-8"))
            rows = raw.get("data", []) if isinstance(raw, dict) and "data" in raw else list(raw.values()) if isinstance(raw, dict) else raw
            for row in rows:
                if isinstance(row, dict):
                    ticker = str(row.get("ticker", "")).upper().strip()
                    name = str(row.get("name", "")).strip()
                elif isinstance(row, (list, tuple)) and len(row) >= 3:
                    ticker = str(row[2]).upper().strip()
                    name = str(row[1]).strip()
                else:
                    continue
                if ticker and re.fullmatch(r"[A-Z][A-Z0-9.-]{0,9}", ticker):
                    mapping[ticker] = name
            if mapping:
                break
        except Exception as e:
            log("SEC ticker list fetch failed:", e)
    log("SEC ticker symbols loaded:", len(mapping))
    return mapping

def find_tickers(text, ticker_map):
    found = set()
    upper = (text or "").upper()
    # Explicit $TICKER references
    for match in re.findall(r"\$([A-Z][A-Z0-9.-]{0,9})\b", upper):
        if match in ticker_map:
            found.add(match)
    # SEC filing title often includes CIK in parentheses; resolve CIK using ticker file.
    cik_match = re.search(r"\((\d{6,10})\)\s*\(Filer\)", text or "", re.I)
    if cik_match:
        cik = cik_match.group(1).lstrip("0")
        for ticker, name in ticker_map.items():
            # Name matching below remains the primary fallback.
            pass
    # Company-name match, longest names first to reduce partial matches.
    for ticker, name in sorted(ticker_map.items(), key=lambda x: len(x[1]), reverse=True):
        if len(name) >= 5 and re.search(r"(?<![A-Z0-9])" + re.escape(name.upper()) + r"(?![A-Z0-9])", upper):
            found.add(ticker)
    return sorted(found)

def detect_catalysts(text):
    low = (text or "").lower()
    matches = []
    for category, terms in CATALYSTS.items():
        hits = [term for term in terms if term.lower() in low]
        if hits:
            matches.append((category, hits[:4]))
    return matches

def detect_risks(text):
    low = (text or "").lower()
    found = []
    for label, terms in RISK_TERMS.items():
        hits = [term for term in terms if term.lower() in low]
        if hits:
            found.append(f"{label} ({', '.join(hits[:3])})")
    return found

def fetch_rss_items(url):
    raw = fetch(url, timeout=25)
    root = ET.fromstring(raw)
    items = []
    for node in root.iter():
        if node.tag.endswith("item") or node.tag.endswith("entry"):
            fields = {}
            for child in list(node):
                tag = child.tag.split("}")[-1].lower()
                if tag == "link":
                    fields[tag] = child.attrib.get("href") or child.text or ""
                else:
                    fields[tag] = "".join(child.itertext()).strip()
            title = fields.get("title", "")
            description = fields.get("description", "") or fields.get("summary", "") or fields.get("content", "")
            link = fields.get("link", "")
            guid = fields.get("guid", "") or fields.get("id", "") or link or title
            published = fields.get("pubdate", "") or fields.get("published", "") or fields.get("updated", "")
            items.append({
                "id": guid,
                "title": clean_text(title),
                "description": clean_text(description),
                "link": link,
                "published": clean_text(published),
                "source": "SEC 공시" if "sec.gov" in url else "뉴스",
            })
    return items

def get_alpaca_snapshot(ticker):
    if not ALPACA_KEY or not ALPACA_SECRET:
        return None
    url = f"https://data.alpaca.markets/v2/stocks/{urllib.parse.quote(ticker)}/bars?timeframe=1Min&limit=100&feed=iex"
    try:
        raw = fetch(url, headers={
            "APCA-API-KEY-ID": ALPACA_KEY,
            "APCA-API-SECRET-KEY": ALPACA_SECRET,
            "Accept": "application/json",
        }, timeout=15)
        data = json.loads(raw.decode("utf-8"))
        bars = data.get("bars", [])
        if not bars:
            return {"note": "거래 데이터 없음"}
        closes = [float(b.get("c", 0)) for b in bars if b.get("c") is not None]
        volumes = [float(b.get("v", 0)) for b in bars if b.get("v") is not None]
        price = closes[-1] if closes else None
        latest_vol = volumes[-1] if volumes else 0
        baseline = volumes[-21:-1]
        avg = sum(baseline) / len(baseline) if baseline else 0
        ratio = latest_vol / avg if avg > 0 else None
        if ratio is None:
            volume_signal = "비교 데이터 부족"
        elif ratio >= 3:
            volume_signal = "강한 거래량(평균 대비 3배 이상)"
        elif ratio >= 2:
            volume_signal = "거래량 증가(평균 대비 2배 이상)"
        else:
            volume_signal = "아직 뚜렷한 거래량 증가 없음"
        return {
            "price": price,
            "volume": latest_vol,
            "avg_volume": avg if avg else None,
            "ratio": ratio,
            "signal": volume_signal,
            "price_range": "관심 가격대" if price is not None and MIN_PRICE <= price <= MAX_PRICE else "설정 가격대 밖",
        }
    except Exception as e:
        log("Alpaca lookup failed:", ticker, e)
        return {"note": "시세 조회 실패"}

def format_alert(number, ticker, item, catalyst_matches, risks, snapshot):
    title = html.escape(item["title"][:350])
    source = html.escape(item["source"])
    lines = [
        f"🚨 <b>ALERT #{number}</b>",
        f"<b>${html.escape(ticker)}</b>",
        f"<b>{title}</b>",
        f"출처: {source}",
    ]
    if item.get("published"):
        lines.append(f"발표: {html.escape(item['published'][:100])}")
    if item.get("link"):
        lines.append(f'원문: <a href="{html.escape(item["link"], quote=True)}">열기</a>')
    lines.append("")
    lines.append("🔥 <b>급등 촉매 키워드</b>")
    for category, hits in catalyst_matches:
        lines.append(f"• {html.escape(category)}: {html.escape(', '.join(hits))}")
    if risks:
        lines.append("")
        lines.append("⚠️ <b>희석·악재·주의 정보</b>")
        lines.extend("• " + html.escape(r) for r in risks)
    else:
        lines.extend(["", "⚠️ 희석·악재 키워드: 기사 본문에서 확인되지 않음"])
    lines.append("")
    lines.append("📊 <b>거래 정보 (알림 제외 조건 아님)</b>")
    if snapshot and snapshot.get("price") is not None:
        lines.append(f"• 현재가: ${snapshot['price']:.4f}")
        lines.append(f"• 최근 1분 거래량: {snapshot.get('volume', 0):,.0f}주")
        if snapshot.get("ratio") is not None:
            lines.append(f"• 직전 20개 1분봉 평균 대비: {snapshot['ratio']:.2f}배")
        lines.append(f"• 거래량 상태: {html.escape(snapshot.get('signal', '확인 불가'))}")
        lines.append(f"• 가격 범위($0.10~$5): {html.escape(snapshot.get('price_range', '확인 불가'))}")
    else:
        note = snapshot.get("note") if snapshot else "시세 데이터 연결 안 됨"
        lines.append(f"• {html.escape(note)}")
    lines.extend([
        "",
        "※ 뉴스·공시 촉매가 감지되어 발송된 알림입니다. 거래량·가격은 종목을 제외하는 필터로 사용하지 않습니다.",
        "※ 키워드 감지 결과이므로 원문과 실제 공시 내용을 확인하세요.",
    ])
    return "\n".join(lines)

def main():
    seen = load_json(SEEN_FILE, {})
    if not isinstance(seen, dict):
        seen = {}
    watchlist = load_json(WATCHLIST_FILE, {})
    if not isinstance(watchlist, dict):
        watchlist = {}
    alerts = load_json(ALERTS_FILE, {})
    if not isinstance(alerts, dict):
        alerts = {}
    counter = int(alerts.get("counter", 0))
    sent = alerts.get("sent", {})
    if not isinstance(sent, dict):
        sent = {}

    ticker_map = load_sec_tickers()
    if not ticker_map:
        raise RuntimeError("SEC ticker 목록을 불러오지 못했습니다.")

    total_items = 0
    sent_count = 0
    for feed in RSS_FEEDS:
        try:
            items = fetch_rss_items(feed)
            log("Feed OK:", feed, len(items))
        except Exception as e:
            log("Feed failed:", feed, e)
            continue

        for item in items:
            total_items += 1
            item_id = str(item.get("id") or item.get("link") or item.get("title"))
            if not item_id or item_id in seen:
                continue

            # SEC 8-K headline usually contains company name and filing type.
            combined = (item.get("title", "") + " " + item.get("description", "")).strip()
            tickers = find_tickers(combined, ticker_map)
            if not tickers:
                log("Ticker not found:", item.get("title", "")[:160])
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue

            for ticker in tickers:
                catalyst_matches = detect_catalysts(combined)
                # An 8-K filing is a disclosure, but only catalyst-related filing text is alerted.
                # Generic 8-K headlines alone do not qualify.
                if not catalyst_matches:
                    log("No catalyst keyword:", ticker, item.get("title", "")[:120])
                    continue

                watchlist[ticker] = {
                    "added_at": datetime.now(timezone.utc).isoformat(),
                    "source": item.get("source"),
                    "title": item.get("title", ""),
                    "link": item.get("link", ""),
                }
                dedupe_key = f"{item_id}|{ticker}"
                if dedupe_key in sent:
                    continue

                snapshot = get_alpaca_snapshot(ticker)
                counter += 1
                message = format_alert(counter, ticker, item, catalyst_matches, detect_risks(combined), snapshot)
                send_telegram(message)
                sent[dedupe_key] = datetime.now(timezone.utc).isoformat()
                sent_count += 1
                log(f"Sent ALERT #{counter}:", ticker, item.get("title", "")[:120])
                time.sleep(0.4)

            seen[item_id] = datetime.now(timezone.utc).isoformat()

    alerts["counter"] = counter
    alerts["sent"] = sent
    save_json(SEEN_FILE, seen)
    save_json(WATCHLIST_FILE, watchlist)
    save_json(ALERTS_FILE, alerts)
    log("Finished. Items:", total_items, "Alerts sent:", sent_count, "Watching:", len(watchlist))

if __name__ == "__main__":
    main()
