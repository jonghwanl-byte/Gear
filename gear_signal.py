#!/usr/bin/env python3
"""
Gear — 국내 상장 국가지수 ETF 추세 신호 (이전 이름 TAA Satellite, 파일 이름 taa_signal.py)

[규칙]
  일봉 이동평균선 20/60/120/200일 네 개를 저마다 켜짐/꺼짐으로 본다.
    꺼짐 -> 켜짐 : 종가 > 이동평균선 x (1 + 밴드)
    켜짐 -> 꺼짐 : 종가 < 이동평균선 x (1 - 밴드)
    그 사이      : 전날 상태 그대로
  밴드는 주식형 ±3%, 국고채30년 ±2%.
  단수 = 켜진 이동평균선 수(0~4단), 목표 비중 = 단수 x 5% (한도 20%).
  [주식형만] 변동성 손절: 산 뒤 최고 종가에서 얼마나 빠졌는지를 본다. 손절폭 = 2 x 하루 변동성(60일) x √20.
    손절폭이 15% 이하인 보통 때 : 손절폭만큼 빠지면 모두 판다(0단).
    손절폭이 15%보다 넓은 때    : 1차로 15% 빠지면 단수를 절반으로(홀수면 올림) 줄이고,
                                  2차로 손절폭과 25% 가운데 좁은 만큼 빠지면 나머지를 모두 판다(0단).
    손절 뒤에는 이동평균선 네 개가 모두 꺼졌다가 다시 켜질 때 원래대로 돌아간다. 국고채30년은 손절이 없다.
  주봉 20/60주선은 참고 표시만 한다 (비중에 넣지 않는다).

[매매] 한국장 종가로 신호를 계산하고, 다음 거래일 오후 2시쯤 매매한다. 비운 비중은 파킹형 ETF에 둔다.
  여섯 종목의 목표를 더해 100%를 넘으면 모두 같은 비율로 줄인다.

[환경변수]
  TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID  (필수)
  PORTFOLIO_VALUE  (선택) 평가액(원). 있으면 목표 금액과 수량도 표시
  ALWAYS_SEND      (선택) "false"면 비중 변동·임박·오류가 있을 때만 전송 (기본 true)
  PRICE_SOURCE     (선택) 자료를 받는 순서. 기본 "pykrx,naver,history"
  CSV_DIR          (선택) 지정하면 {코드}_d.csv 또는 {코드}.csv(Date, Close)를 읽는다. 시험용
  DRY_RUN          (선택) "true"면 텔레그램으로 보내지 않고 출력만
"""
import contextlib
import html
import io
import json
import os
import re
import sys
import time
from datetime import date, datetime, timedelta, timezone

import numpy as np
import pandas as pd
import requests

# ===== 1. 설정 구역 (조건을 바꿀 때는 여기만 고친다) =========================
STRATEGY_NAME = "Gear"
RULE_VERSION = "2026-12-27-2"               # 조건을 바꾸면 그 날짜로 고친다. 같은 날 또 바꾸면 -2를 붙인다 (메시지 맨 아래에 나온다)
NOTICE = ("새 규칙: 주식형 밴드 ±3%, 손절은 고점 대비 15%에서 절반·최대 25%에서 나머지(보통 때는 더 좁은 손절폭에서 한 번에 모두). "
          "첫날은 ▲▼가 없어도 종목마다 목표 비중에 맞춰 주세요.")
NOTICE_UNTIL = date(2027, 1, 15)            # 이날까지 메시지 맨 위에 안내를 붙인다

STOCK_BAND = 0.03                           # 주식형 밴드: 확정 ±3%
# STOCK_BAND = 0.02                         # 이전 값 ±2% (되돌릴 때)
BOND_BAND = 0.02                            # 국고채 밴드: ±3%로 넓히면 나빠져서 ±2% 유지

ASSETS = {                                  # 코드: (이름, 밴드, 변동성 손절 사용)
    "069500": ("KODEX 200", STOCK_BAND, True),
    "229200": ("KODEX 코스닥150", STOCK_BAND, True),
    "283580": ("KODEX 중국본토CSI300", STOCK_BAND, True),
    "241180": ("TIGER 니케이225", STOCK_BAND, True),
    "453810": ("KODEX 인도Nifty50", STOCK_BAND, True),
    "385560": ("KBSTAR KIS국고채30년", BOND_BAND, False),
}
DAILY_MA = (20, 60, 120, 200)
CAP = 0.20                                  # 자산별 한도. 1단 = 한도 ÷ 4 = 5%
STOP_K, STOP_VOL_WIN, STOP_HOR = 2.0, 60, 20    # 손절폭 = 2 x 하루 변동성(60일) x √20
STOP_HALF = 0.15                            # 1차 손절선은 15%를 넘지 않는다: 단수를 절반으로 (확정 2026-12-27)
STOP_MAX = 0.25                             # 2차 손절선은 25%를 넘지 않는다: 나머지를 모두 매도 (확정 2026-12-27)
# STOP_HALF = STOP_MAX = 9.0                # 이전 값: 상한 없이 한 번에 모두 매도 (되돌릴 때). 두 값이 같으면 한 번에 판다

WEEKLY_MA = (20, 60)                        # 참고 표시용
NEAR = 0.005                                # 켜지거나 꺼지는 선까지 0.5%p 이내면 '전환 임박'
STALE_DAYS = 6                              # 마지막 자료가 이보다 오래되면 경고 (연휴 감안)
START = "20050101"
RETRIES = 3
TG_MAX_LEN = 3800
KST = timezone(timedelta(hours=9))


def env(key, default=""):
    return (os.environ.get(key) or default).strip()


# ===== 2. 자료 받기 =======================================================
# 네이버(pykrx 기본값도 네이버 자료다)와 yfinance 모두 분배금을 반영한 가격이라 백테스트 파일과 기준이 같다.
# 분배금을 뺀 차트(토스 등)의 이동평균선과는 조금 다를 수 있다.
def _clean(s):
    if s is None or len(s) == 0:
        return None
    if isinstance(s, pd.DataFrame):
        s = s.iloc[:, 0]
    s = pd.to_numeric(s, errors="coerce").dropna()
    s = s[s > 0]
    if len(s) == 0:
        return None
    if getattr(s.index, "tz", None) is not None:
        s.index = s.index.tz_localize(None)
    return s[~s.index.duplicated(keep="last")].sort_index()


def _via_csv(code):
    for name in (f"{code}_d.csv", f"{code}.csv"):
        path = os.path.join(env("CSV_DIR"), name)
        if os.path.exists(path):
            d = pd.read_csv(path, parse_dates=["Date"], encoding="utf-8-sig").set_index("Date")
            return _clean(d["Close"])
    return None


def _via_pykrx(code):
    """수정 종가. 응답이 3000행에서 잘려 6년씩 나눠 받는다."""
    from pykrx import stock
    today = datetime.now(KST)
    s = datetime.strptime(START, "%Y%m%d").replace(tzinfo=KST)
    frames = []
    while s <= today:
        e = min(s.replace(year=s.year + 6), today)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                df = stock.get_market_ohlcv_by_date(
                    s.strftime("%Y%m%d"), e.strftime("%Y%m%d"), code)
            if df is not None and len(df) and "종가" in df.columns:
                frames.append(df)
        except Exception:                                   # noqa: BLE001
            pass
        s = e + timedelta(days=1)
    if not frames:
        return None
    df = pd.concat(frames)
    df.index = pd.to_datetime(df.index)
    return _clean(df["종가"])


def _via_naver(code):
    today = datetime.now(KST).strftime("%Y%m%d")
    r = requests.get(
        "https://api.finance.naver.com/siseJson.naver"
        f"?symbol={code}&requestType=1&startTime={START}&endTime={today}&timeframe=day",
        timeout=30, headers={"User-Agent": "Mozilla/5.0",
                             "Referer": "https://finance.naver.com/"})
    r.raise_for_status()
    txt = re.sub(r",\s*]", "]", r.text.strip().replace("'", '"'))
    rows = json.loads(txt)
    if len(rows) < 2:
        return None
    df = pd.DataFrame(rows[1:], columns=rows[0])
    df.index = pd.to_datetime(df["날짜"].astype(str), format="%Y%m%d")
    return _clean(df["종가"])


def _via_history(code):
    import yfinance as yf
    df = yf.Ticker(f"{code}.KS").history(period="max", interval="1d", auto_adjust=True)
    return _clean(df["Close"]) if df is not None and "Close" in df else None


SOURCES = {"pykrx": _via_pykrx, "naver": _via_naver, "history": _via_history}


def _drop_incomplete(s):
    """장중에 받아 아직 끝나지 않은 오늘 봉(15:40 이전)은 뺀다."""
    now = datetime.now(KST)
    if len(s) and s.index[-1].date() == now.date() and (now.hour, now.minute) < (15, 40):
        return s.iloc[:-1]
    return s


def fetch_one(code):
    """(가격, 경로, 오류) — 순서대로 시도하고 가장 긴 자료를 쓴다."""
    need = max(DAILY_MA) + 60
    if env("CSV_DIR"):
        return _via_csv(code), "csv", None
    order = [x.strip().lower() for x in env("PRICE_SOURCE", "pykrx,naver,history").split(",")]
    order = [x for x in order if x in SOURCES] or ["pykrx", "naver", "history"]
    best, src, errs = None, None, []
    for name in order:
        for k in range(1, RETRIES + 1):
            try:
                s = SOURCES[name](code)
                if s is not None and len(s) and (best is None or len(s) > len(best)):
                    best, src = s, name
                break
            except Exception as e:                          # noqa: BLE001
                errs.append(f"{name}: {e}")
                if k < RETRIES:
                    time.sleep(3 * k)
        if best is not None and len(best) >= need:
            break
    return (_drop_incomplete(best) if best is not None else None), src, ("; ".join(errs) if errs else None)


# ===== 3. 신호 계산 =======================================================
def states(close, ma, band, start=0):
    """이동평균선 하나의 켜짐(1)/꺼짐(0). 꺼짐에서 시작하고 +밴드를 넘어야 켜진다."""
    s, out = 0.0, np.full(len(close), np.nan)
    for i, (x, m) in enumerate(zip(close, ma)):
        if np.isnan(m) or i < start:
            continue
        if x > m * (1 + band):
            s = 1.0
        elif x < m * (1 - band):
            s = 0.0
        out[i] = s
    return out


def base_weight_series(c, band):
    """켜진 일봉 이동평균선 비율(0~1). 200일선이 준비되기 전에는 0."""
    first = max(DAILY_MA) - 1
    w = np.vstack([states(c.values, c.rolling(n).mean().values, band, first) for n in DAILY_MA]).mean(axis=0)
    return np.where(np.isnan(w), 0.0, w)


def apply_vol_stop(c, base):
    """변동성 손절. 날마다 처음부터 다시 계산하므로 따로 저장하는 상태가 없다.
    반환: (비중, 지금 단계 0 보통 / 1 절반 / 2 모두 매도, 산 뒤 최고 종가, 1차 손절선, 2차 손절선)"""
    px, n = c.values, len(DAILY_MA)
    sig = pd.Series(px).pct_change().rolling(STOP_VOL_WIN).std().values
    w = np.zeros(len(px))
    peak, stage, prev, first, last = 0.0, 0, 0.0, np.nan, np.nan
    for t in range(len(px)):
        b = base[t]
        if b == 0:
            stage, peak = 0, 0.0
        elif stage < 2:
            peak = px[t] if prev == 0 else max(peak, px[t])
            width = STOP_K * sig[t] * np.sqrt(STOP_HOR) if not np.isnan(sig[t]) else 9.0
            first, last = min(STOP_HALF, width), min(STOP_MAX, width)
            if px[t] <= peak * (1 - last):
                stage = 2
            elif px[t] <= peak * (1 - first):
                stage = 1
        half = np.ceil(round(b * n) / 2) / n                # 절반, 홀수면 올림 (4단→2단, 3단→2단, 2단→1단, 1단은 그대로)
        w[t] = (b, half, 0.0)[stage]
        prev = b
    return w, stage, peak, first, last


def weight_series(c, band, use_stop):
    """날마다의 비중(0, 0.25, 0.5, 0.75, 1). 1이 4단이다."""
    base = base_weight_series(c, band)
    return apply_vol_stop(c, base) if use_stop else (base, 0, np.nan, np.nan, np.nan)


def analyze(c, wins, band, start=0):
    rows = []
    for n in wins:
        ma = c.rolling(n).mean()
        st = states(c.values, ma.values, band, start)
        ok = len(c) >= n
        x = c.iloc[-1]
        rows.append(dict(
            n=n, st=st[-1],
            gap=x / ma.iloc[-1] - 1 if ok else np.nan,
            dd=x / c.iloc[-n:].max() - 1 if ok else np.nan,
            up=x / c.iloc[-n:].min() - 1 if ok else np.nan))
    return rows


def near_flip(a, band):
    if np.isnan(a["gap"]) or np.isnan(a["st"]):
        return False
    dist = a["gap"] + band if a["st"] == 1 else band - a["gap"]
    return dist <= NEAR


# ===== 4. 메시지 ==========================================================
def dot(s):
    return "-" if s != s else ("●" if s == 1 else "○")


def fmt(v):
    return "  n/a" if v != v else f"{v * 100:+.1f}%"


def build_report():
    today = datetime.now(KST).date()
    top = [f"<b>📊 {STRATEGY_NAME} 신호</b> (밴드 주식 ±{STOCK_BAND * 100:g}% · 국고채 ±{BOND_BAND * 100:g}%)", ""]
    if NOTICE and today <= NOTICE_UNTIL:
        top += [f"📝 {html.escape(NOTICE)}", ""]
    bot = ["<b>📋 상세</b>", "<pre>"]
    notable, n_ok, total = False, 0, 0.0
    pv = float(env("PORTFOLIO_VALUE", "0") or 0)

    for code, (name, band, use_stop) in ASSETS.items():
        c, src, err = fetch_one(code)
        if c is None or len(c) < max(DAILY_MA) + 2:
            top += [f"<b>{html.escape(name)}</b> ({code})",
                    f"⚠ 자료 오류: {html.escape(str(err or '자료 부족'))[:120]}", ""]
            notable = True
            continue
        n_ok += 1
        print(f"[자료] {code} {src} {c.index[0].date()}~{c.index[-1].date()} {len(c)}일 종가 {c.iloc[-1]:,.0f}", file=sys.stderr)
        D = analyze(c, DAILY_MA, band, max(DAILY_MA) - 1)
        W = analyze(c.resample("W-FRI").last().dropna(), WEEKLY_MA, band)
        w, stage, peak, first, last_stop = weight_series(c, band, use_stop)
        tw, pw = w[-1] * CAP, w[-2] * CAP
        total += tw
        gear, pgear = round(w[-1] * len(DAILY_MA)), round(w[-2] * len(DAILY_MA))
        d1 = c.iloc[-1] / c.iloc[-2] - 1
        arrow = "▲" if d1 > 0 else "▼" if d1 < 0 else ""
        last = c.index[-1].date()

        top.append(f"<b>{html.escape(name)}</b> ({code}) {last:%m/%d}")
        top.append(f"일 {''.join(dot(a['st']) for a in D)}  "
                   f"주 {''.join(dot(a['st']) for a in W)}  "
                   f"전일대비 {arrow}{abs(d1) * 100:.1f}%")
        if gear != pgear:
            top.append(f"<b>{'▲' if gear > pgear else '▼'} {pgear}단 → {gear}단 ({pw * 100:.0f}% → {tw * 100:.0f}%)</b>")
            notable = True
        else:
            top.append(f"{gear}단 · 목표 {tw * 100:.0f}% (한도 {CAP * 100:.0f}% 중)  변동없음")
        if pv > 0:
            amt = pv * tw
            top.append(f"   ≈ {amt:,.0f}원 / {int(amt // c.iloc[-1])}주")
        if use_stop:
            if stage == 2:
                top.append(f"🛑 손절 상태 (고점대비 {c.iloc[-1] / peak - 1:+.1%}, 손절선 -{last_stop:.1%}) — 이평선이 모두 꺼진 뒤 다시 매수")
                notable = True
            elif gear > 0:
                if stage == 1:
                    lit = sum(a["st"] == 1 for a in D)
                    if lit == 1:
                        top.append("🟠 1차 손절 상태 — 1단은 그대로 보유. 이평선이 모두 꺼질 때까지는 더 켜져도 절반만 삽니다")
                    else:
                        top.append(f"🟠 1차 손절 상태 — 이평선이 모두 꺼질 때까지 절반만 보유 (켜진 {lit}단 → {gear}단)")
                line = last_stop if stage == 1 else first       # 다음에 걸릴 손절선
                if stage == 1:
                    label = f"2차 손절선 -{last_stop:.1%}(나머지 매도)"
                elif first < last_stop and gear == 1:           # 1단은 절반으로 나눌 수 없어 1차에서는 팔지 않는다
                    label = f"손절선 1차 -{first:.1%}(1단은 그대로) · 2차 -{last_stop:.1%}(모두 매도)"
                elif first < last_stop:
                    label = f"손절선 1차 -{first:.1%}(절반) · 2차 -{last_stop:.1%}(나머지)"
                else:
                    label = f"손절선 -{last_stop:.1%}(모두 매도)"
                dd = c.iloc[-1] / peak - 1
                room = line + dd
                close_to = room <= 0.2 * line
                top.append(f"{label} / 고점대비 {dd:+.1%} (여유 {room * 100:.1f}%p)" + ("  ⚠ 손절 임박" if close_to else ""))
                notable = notable or close_to
        else:
            top.append("손절 없음 (관찰 중)")
        near = [a for a in D if near_flip(a, band)]
        if near:
            top.append("⚠ 전환 임박: " + ", ".join(f"일{a['n']}" for a in near))
            notable = True
        if (today - last).days >= STALE_DAYS:
            top.append(f"⚠ 자료가 오래됨 (마지막 {last})")
            notable = True
        top.append("")

        bot.append(f"{name} ({code})")
        bot.append("      고점대비  저점대비  MA대비")
        for tag, rows in (("일", D), ("주", W)):
            for a in rows:
                bot.append(f"{tag}{a['n']:<3}{fmt(a['dd']):>8}{fmt(a['up']):>9}{fmt(a['gap']):>8}")
        bot.append("")

    if n_ok < len(ASSETS):
        top += ["<b>⚠ 자료 오류가 난 종목은 오늘 매매하지 말고 그대로 두세요</b>", ""]
    if total > 1 + 1e-9:                    # 여섯 종목이 거의 다 켜진 날에만 나온다
        top += [f"<b>⚠ 목표를 모두 더하면 {total * 100:.0f}%</b> — 100%에 맞게 모든 종목을 같은 비율로 줄이세요", ""]
    top.append("● 켜짐  ○ 꺼짐  - 자료부족 (일 20/60/120/200 · 주 20/60)")
    top.append(f"단수 = 켜진 일봉 이평선 수, 1단 = {CAP / len(DAILY_MA) * 100:g}% (1차 손절이면 절반, 손절이면 0단) · 주봉은 참고")
    top.append("비운 비중은 파킹형 ETF에 둡니다")
    top.append(f"규칙 버전 {RULE_VERSION}")
    bot.append("</pre>")
    return "\n".join(top) + "\n━━━━━━━━━━\n" + "\n".join(bot), notable, n_ok


# ===== 5. 텔레그램 ========================================================
def send_telegram(text):
    token, chat = env("TELEGRAM_BOT_TOKEN"), env("TELEGRAM_CHAT_ID")
    if not token or not chat:
        print("TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID가 없어 보내지 않음", file=sys.stderr)
        return False
    chunks, buf, in_pre = [], "", False
    for line in text.split("\n"):
        if len(buf) + len(line) + 8 > TG_MAX_LEN:
            chunks.append(buf + ("</pre>" if in_pre else ""))
            buf = "<pre>" if in_pre else ""
        if "<pre>" in line:
            in_pre = True
        if "</pre>" in line:
            in_pre = False
        buf += line + "\n"
    if buf.strip():
        chunks.append(buf)
    ok = True
    for ch in chunks:
        try:
            r = requests.post(f"https://api.telegram.org/bot{token}/sendMessage",
                              json={"chat_id": chat, "text": ch, "parse_mode": "HTML",
                                    "disable_web_page_preview": True}, timeout=20)
            if r.status_code != 200:
                print(f"텔레그램 실패 {r.status_code}: {r.text}", file=sys.stderr)
                ok = False
        except Exception as e:                              # noqa: BLE001
            print(f"텔레그램 오류: {type(e).__name__}", file=sys.stderr)
            ok = False
        time.sleep(0.5)
    return ok


def main():
    report, notable, n_ok = build_report()
    print(html.unescape(re.sub(r"</?(b|i|pre|code)>", "", report)))
    dry = env("DRY_RUN").lower() == "true"
    if n_ok == 0:
        print("\n모든 종목의 자료를 받지 못함", file=sys.stderr)
        if not dry:
            send_telegram(report)
        sys.exit(1)
    if dry:
        print("\n[DRY_RUN] 보내지 않음")
        return
    if env("ALWAYS_SEND", "true").lower() == "false" and not notable:
        print("\n알릴 변동이 없어 보내지 않음 (ALWAYS_SEND=false)")
        return
    if not send_telegram(report):
        sys.exit(1)
    print("\n텔레그램 전송 완료")


if __name__ == "__main__":
    main()
