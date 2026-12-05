#!/usr/bin/env python3
"""
Crypto Alertas PRO - alertas intradia (15m / 30m / 4h) de posibles entradas LONG y SHORT.

Una alerta sale SOLO si:
  1) Coinciden al menos VOTOS_MIN de 10 indicadores: Tendencia EMA20/50, RSI, MACD, ADX/DI, Volumen OBV,
     Supertrend, StochRSI, MFI, VWAP, Bollinger (las monedas = tu lista + las 20 mas operadas de Binance)
  2) La tendencia mayor (4h: EMA50/EMA200) esta a favor
  3) No hay un evento economico de alto impacto cerca (USD, EUR, GBP, JPY, CNY)
  4) Las noticias cripto de las ultimas horas no van en contra

Solo libreria estandar de Python 3.8+. Datos: Binance (publico), Forex Factory (calendario), RSS de
CoinDesk/Cointelegraph/Decrypt, Fear & Greed (alternative.me). No opera por vos, solo avisa.

USO
  python3 crypto_alertas_pro.py --backtest   # PRIMERO: prueba que parametros funcionaron (train/test)
  python3 crypto_alertas_pro.py --once       # estado actual: votos, noticias, calendario
  python3 crypto_alertas_pro.py              # modo vigilancia (alertas en consola + Telegram)
  python3 crypto_alertas_pro.py --selftest   # prueba interna con datos sinteticos

TELEGRAM (opcional): variables de entorno TELEGRAM_TOKEN y TELEGRAM_CHAT_ID
  (token con @BotFather; chat id en https://api.telegram.org/bot<TOKEN>/getUpdates)

NO ES ASESORAMIENTO FINANCIERO. Los SHORT requieren futuros/perpetuos (apalancamiento = riesgo de perder
mas que lo invertido). Un backtest pasado no garantiza resultados futuros.
"""
import contextlib
import io
import json
import os
import re
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from bisect import bisect_right
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime

# ================================ CONFIGURACION ===============================
SIMBOLOS_BASE = ["BTCUSDT", "ETHUSDT", "SOLUSDT", "ADAUSDT", "LINKUSDT", "LTCUSDT", "BNBUSDT"]
AUTO_TOP = True          # suma automaticamente las monedas con mas volumen en Binance (se actualiza cada dia)
TOP_N = 20               # cuantas de las mas operadas (USDT) se agregan a tu lista base
SIMBOLOS_EXTRA = ["XRPUSDT", "DOGEUSDT", "AVAXUSDT", "TRXUSDT", "DOTUSDT", "TONUSDT", "NEARUSDT", "SUIUSDT",
                  "AAVEUSDT", "UNIUSDT", "ATOMUSDT", "INJUSDT", "ARBUSDT", "OPUSDT", "APTUSDT"]  # si falla la API
STABLES = {"USDC", "FDUSD", "TUSD", "USDP", "DAI", "EUR", "AEUR", "USDE", "PYUSD", "XUSD", "BUSD", "USD1",
           "WBTC", "WBETH", "BFUSD", "EURI", "USDT", "RLUSD", "U", "USDG", "USDS", "USD0", "USDD", "FRAX",
           "LUSD", "GUSD", "USDX", "PAXG", "XAUT", "USDSB", "AUSD", "SUSDE", "BUIDL", "USTC"}
MIN_STOP_PCT = 0.003     # ignora senales cuyo stop sea < 0.3% del precio (las comisiones se lo comen; filtra stablecoins)
SIMBOLOS = list(SIMBOLOS_BASE)
TEMPORALIDADES = ["15m", "30m", "4h"]
VOTOS_MIN = 8            # cuantos de los 10 indicadores deben coincidir (10 = todos; 7 = mas senales)
RR = 2.0                 # objetivo = RR veces el riesgo
ATR_STOP = 1.5           # stop = ATR_STOP * ATR desde la entrada
USAR_SHORT = True
FILTRO_4H = True         # exige tendencia mayor 4h a favor (para 15m y 30m)
CADA_SEGUNDOS = 60

ADX_MIN = 20
RSI_MAX_LONG = 75        # no comprar si ya esta muy sobrecomprado
RSI_MIN_SHORT = 25       # no vender si ya esta muy sobrevendido

# Calendario economico
PAISES = ["USD", "EUR", "GBP", "JPY", "CNY"]
MIN_ANTES, MIN_DESPUES = 30, 15      # ventana de pausa alrededor de eventos de ALTO impacto

# Noticias
NOTICIAS_HORAS = 8
VETO_NOTICIAS = 4        # puntaje a partir del cual se bloquea la direccion contraria

# Backtest
BT_VELAS = 3000
BT_COMISION = 0.001      # 0.1% por lado (comision + deslizamiento aproximado)
BT_MAX_VELAS_TRADE = 100
BT_MIN_TRADES = 8

HOSTS = ["https://api.binance.com", "https://data-api.binance.vision"]
FEEDS = ["https://www.coindesk.com/arc/outboundfeeds/rss/",
         "https://cointelegraph.com/rss",
         "https://decrypt.co/feed"]
CALENDARIO_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"
# ==============================================================================

TF_MS = {"15m": 900000, "30m": 1800000, "1h": 3600000, "4h": 14400000}
WARM = 100
UA = {"User-Agent": "Mozilla/5.0 (crypto-alertas)"}


# ------------------------------- INDICADORES ---------------------------------
def ema(v, n):
    k, e, out = 2 / (n + 1), v[0], []
    for x in v:
        e = x * k + e * (1 - k)
        out.append(e)
    return out


def rsi(c, n=14):
    out = [50.0] * len(c)
    if len(c) <= n:
        return out
    g = [max(c[i] - c[i - 1], 0) for i in range(1, len(c))]
    p = [max(c[i - 1] - c[i], 0) for i in range(1, len(c))]
    ag, al = sum(g[:n]) / n, sum(p[:n]) / n
    for i in range(n, len(c)):
        if i > n:
            ag = (ag * (n - 1) + g[i - 1]) / n
            al = (al * (n - 1) + p[i - 1]) / n
        out[i] = 100.0 if al == 0 else 100 - 100 / (1 + ag / al)
    return out


def atr(h, l, c, n=14):
    tr = [h[0] - l[0]] + [max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1]))
                          for i in range(1, len(c))]
    a = sum(tr[:n]) / n
    out = [a] * len(c)
    for i in range(n, len(c)):
        a = (a * (n - 1) + tr[i]) / n
        out[i] = a
    return out


def adx(h, l, c, n=14):
    N = len(c)
    pdi, mdi, ax = [0.0] * N, [0.0] * N, [0.0] * N
    if N < 2 * n + 2:
        return pdi, mdi, ax
    tr, pdm, mdm = [0.0] * N, [0.0] * N, [0.0] * N
    for i in range(1, N):
        up, dn = h[i] - h[i - 1], l[i - 1] - l[i]
        pdm[i] = up if (up > dn and up > 0) else 0.0
        mdm[i] = dn if (dn > up and dn > 0) else 0.0
        tr[i] = max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1]))
    st, sp, sm = sum(tr[1:n + 1]), sum(pdm[1:n + 1]), sum(mdm[1:n + 1])
    dx = [0.0] * N
    for i in range(n, N):
        if i > n:
            st = st - st / n + tr[i]
            sp = sp - sp / n + pdm[i]
            sm = sm - sm / n + mdm[i]
        pdi[i] = 100 * sp / st if st else 0.0
        mdi[i] = 100 * sm / st if st else 0.0
        s = pdi[i] + mdi[i]
        dx[i] = 100 * abs(pdi[i] - mdi[i]) / s if s else 0.0
    a = sum(dx[n:2 * n]) / n
    ax[2 * n - 1] = a
    for i in range(2 * n, N):
        a = (a * (n - 1) + dx[i]) / n
        ax[i] = a
    return pdi, mdi, ax


def sma(v, n):
    out, s = [], 0.0
    for i, x in enumerate(v):
        s += x
        if i >= n:
            s -= v[i - n]
        out.append(s / min(i + 1, n))
    return out


def supertrend(h, l, c, n=10, m=3.0):
    """Direccion del Supertrend: +1 alcista, -1 bajista."""
    a, N = atr(h, l, c, n), len(c)
    d, fub, flb = [1] * N, [0.0] * N, [0.0] * N
    for i in range(N):
        hl2 = (h[i] + l[i]) / 2
        ub, lb = hl2 + m * a[i], hl2 - m * a[i]
        if i == 0:
            fub[i], flb[i] = ub, lb
            continue
        fub[i] = ub if (ub < fub[i - 1] or c[i - 1] > fub[i - 1]) else fub[i - 1]
        flb[i] = lb if (lb > flb[i - 1] or c[i - 1] < flb[i - 1]) else flb[i - 1]
        if d[i - 1] == 1 and c[i] < flb[i]:
            d[i] = -1
        elif d[i - 1] == -1 and c[i] > fub[i]:
            d[i] = 1
        else:
            d[i] = d[i - 1]
    return d


def stoch_rsi(r, n=14, k=3, d=3):
    st = [0.5] * len(r)
    for i in range(n - 1, len(r)):
        w = r[i - n + 1:i + 1]
        lo, hi = min(w), max(w)
        st[i] = (r[i] - lo) / (hi - lo) if hi > lo else 0.5
    kk = sma(st, k)
    return kk, sma(kk, d)


def mfi(h, l, c, v, n=14):
    N = len(c)
    tp = [(h[i] + l[i] + c[i]) / 3 for i in range(N)]
    out = [50.0] * N
    for i in range(n, N):
        pos = neg = 0.0
        for j in range(i - n + 1, i + 1):
            f = tp[j] * v[j]
            if tp[j] > tp[j - 1]:
                pos += f
            elif tp[j] < tp[j - 1]:
                neg += f
        out[i] = 100.0 if neg == 0 else 100 - 100 / (1 + pos / neg)
    return out


def vwap_rolling(h, l, c, v, n=48):
    num = [((h[i] + l[i] + c[i]) / 3) * v[i] for i in range(len(c))]
    sn, sv = sma(num, n), sma(v, n)
    return [a / b if b else c[i] for i, (a, b) in enumerate(zip(sn, sv))]


def bollinger(c, n=20, k=2.0):
    mid = sma(c, n)
    pb = [0.5] * len(c)
    for i in range(n - 1, len(c)):
        w = c[i - n + 1:i + 1]
        sd = (sum((x - mid[i]) ** 2 for x in w) / n) ** 0.5
        up, lo = mid[i] + k * sd, mid[i] - k * sd
        pb[i] = (c[i] - lo) / (up - lo) if up > lo else 0.5
    return mid, pb


def calcular(velas):
    """Calcula los 10 votos por vela (+1 long, -1 short, 0 neutro) y el ATR."""
    c = [x["c"] for x in velas]
    h = [x["h"] for x in velas]
    l = [x["l"] for x in velas]
    v = [x["v"] for x in velas]
    N = len(c)
    e12, e20, e26, e50 = ema(c, 12), ema(c, 20), ema(c, 26), ema(c, 50)
    macd = [a - b for a, b in zip(e12, e26)]
    sig = ema(macd, 9)
    hist = [a - b for a, b in zip(macd, sig)]
    r = rsi(c)
    pdi, mdi, ad = adx(h, l, c)
    obv, acc = [], 0.0
    for i in range(N):
        if i > 0:
            acc += v[i] if c[i] > c[i - 1] else (-v[i] if c[i] < c[i - 1] else 0)
        obv.append(acc)
    obe = ema(obv, 20)
    stdir = supertrend(h, l, c)
    sk, sd = stoch_rsi(r)
    mf = mfi(h, l, c, v)
    vw = vwap_rolling(h, l, c, v)
    bmid, bpb = bollinger(c)
    votos = [[0] * N_IND for _ in range(N)]
    longv, shortv = [0] * N, [0] * N
    for i in range(1, N):
        t = 1 if (e20[i] > e50[i] and c[i] > e50[i]) else -1 if (e20[i] < e50[i] and c[i] < e50[i]) else 0
        m = 1 if (50 < r[i] < RSI_MAX_LONG and r[i] > r[i - 1]) else \
            -1 if (RSI_MIN_SHORT < r[i] < 50 and r[i] < r[i - 1]) else 0
        mc = 1 if (hist[i] > 0 and hist[i] > hist[i - 1]) else -1 if (hist[i] < 0 and hist[i] < hist[i - 1]) else 0
        fx = 1 if (ad[i] >= ADX_MIN and pdi[i] > mdi[i]) else -1 if (ad[i] >= ADX_MIN and mdi[i] > pdi[i]) else 0
        ob = 1 if obv[i] > obe[i] else -1 if obv[i] < obe[i] else 0
        sr = 1 if (sk[i] > sd[i] and sk[i] < 0.8) else -1 if (sk[i] < sd[i] and sk[i] > 0.2) else 0
        mfv = 1 if (50 < mf[i] < 80 and mf[i] > mf[i - 1]) else -1 if (20 < mf[i] < 50 and mf[i] < mf[i - 1]) else 0
        vwv = 1 if c[i] > vw[i] else -1 if c[i] < vw[i] else 0
        bbv = 1 if (c[i] > bmid[i] and bpb[i] < 0.95) else -1 if (c[i] < bmid[i] and bpb[i] > 0.05) else 0
        votos[i] = [t, m, mc, fx, ob, stdir[i], sr, mfv, vwv, bbv]
        longv[i] = sum(1 for x in votos[i] if x > 0)
        shortv[i] = sum(1 for x in votos[i] if x < 0)
    return {"votos": votos, "longv": longv, "shortv": shortv, "atr": atr(h, l, c), "rsi": r, "adx": ad}


NOMBRES_IND = ["Tendencia EMA20/50", "RSI", "MACD", "ADX/DI", "Volumen OBV",
               "Supertrend", "StochRSI", "MFI", "VWAP", "Bollinger"]
N_IND = len(NOMBRES_IND)


def sesgo_4h(v4):
    """Devuelve (tiempos_de_cierre, sesgo) de la tendencia mayor: +1 alcista, -1 bajista, 0 mixto."""
    c = [x["c"] for x in v4]
    e50, e200 = ema(c, 50), ema(c, 200)
    ct, bs = [], []
    for i, x in enumerate(v4):
        ct.append(x["t"] + TF_MS["4h"])
        if i < 200:
            bs.append(0)
        else:
            bs.append(1 if (c[i] > e200[i] and e50[i] > e200[i]) else -1 if (c[i] < e200[i] and e50[i] < e200[i]) else 0)
    return ct, bs


def alinear_sesgo(velas, htf, tf):
    """Sesgo 4h conocido al cierre de cada vela (sin mirar el futuro)."""
    if not FILTRO_4H and tf != "4h":
        return [None] * len(velas)
    ct, bs = htf
    d = TF_MS[tf]
    out = []
    for x in velas:
        k = bisect_right(ct, x["t"] + d) - 1
        out.append(bs[k] if k >= 0 else 0)
    return out


def direccion_ok(sesgo, d):
    return sesgo is None or sesgo == d


# --------------------------------- BACKTEST ----------------------------------
def simular(velas, cal, sesgo, i0, i1, votos_min, rr, atr_m, short=True):
    trades, i = [], max(i0, WARM)
    n = len(velas)
    while i < min(i1, n - 2):
        d = 0
        if cal["longv"][i] >= votos_min and cal["longv"][i - 1] < votos_min and direccion_ok(sesgo[i], 1):
            d = 1
        elif short and cal["shortv"][i] >= votos_min and cal["shortv"][i - 1] < votos_min and direccion_ok(sesgo[i], -1):
            d = -1
        if not d:
            i += 1
            continue
        entrada = velas[i + 1]["o"]
        riesgo = atr_m * cal["atr"][i]
        if riesgo <= 0 or riesgo / entrada < MIN_STOP_PCT:
            i += 1
            continue
        stop, obj = entrada - d * riesgo, entrada + d * rr * riesgo
        coste = 2 * BT_COMISION * entrada / riesgo
        res, j = None, i + 1
        for j in range(i + 1, min(i + 1 + BT_MAX_VELAS_TRADE, n)):
            hi, lo = velas[j]["h"], velas[j]["l"]
            toca_stop = lo <= stop if d == 1 else hi >= stop
            toca_obj = hi >= obj if d == 1 else lo <= obj
            if toca_stop:            # si toca ambos en la misma vela, asumimos stop (conservador)
                res = -1.0
                break
            if toca_obj:
                res = rr
                break
        if res is None:
            res = d * (velas[j]["c"] - entrada) / riesgo
        trades.append(res - coste)
        i = j + 1
    return trades


def metricas(tr):
    if not tr:
        return {"n": 0, "win": 0.0, "exp": 0.0, "pf": 0.0, "tot": 0.0}
    gan = sum(x for x in tr if x > 0)
    per = -sum(x for x in tr if x < 0)
    return {"n": len(tr), "win": 100 * sum(1 for x in tr if x > 0) / len(tr), "exp": sum(tr) / len(tr),
            "pf": (gan / per) if per else float("inf"), "tot": sum(tr)}


def linea(m):
    pf = "inf" if m["pf"] == float("inf") else f"{m['pf']:.2f}"
    return f"n={m['n']:3d} acierto={m['win']:4.0f}% esperanza={m['exp']:+.2f}R PF={pf} total={m['tot']:+.1f}R"


def backtest():
    print(f"BACKTEST ({BT_VELAS} velas, comision {BT_COMISION * 100:.1f}%/lado). Se elige con el 60% inicial (train)")
    print("y se verifica en el 40% final (test), que el modelo no vio. Resultado en R (1R = riesgo por operacion).\n")
    try:
        actualizar_simbolos()
    except Exception as e:
        print(f"(no pude actualizar la lista de monedas: {e})")
    print(f"Monedas: {', '.join(s.replace('USDT', '') for s in SIMBOLOS)}\n")
    grid = [(vm, rr, am) for vm in (7, 8, 9) for rr in (1.5, 2.0, 3.0) for am in (1.5, 2.0)]
    htf_cache, resumen = {}, []
    for s in SIMBOLOS:
        try:
            htf_cache[s] = sesgo_4h(bajar_velas(s, "4h", 1000))
        except Exception as e:
            print(f"{s}: error bajando 4h ({e})")
            continue
        for tf in TEMPORALIDADES:
            try:
                velas = bajar_velas(s, tf, BT_VELAS)
            except Exception as e:
                print(f"{s} {tf}: error ({e})")
                continue
            if len(velas) < 400:
                continue
            cal = calcular(velas)
            ses = alinear_sesgo(velas, htf_cache[s], tf)
            corte = WARM + int((len(velas) - WARM) * 0.6)
            mejor = None
            for vm, rr, am in grid:
                m = metricas(simular(velas, cal, ses, WARM, corte, vm, rr, am, USAR_SHORT))
                if m["n"] >= BT_MIN_TRADES and (mejor is None or m["exp"] > mejor[0]["exp"]):
                    mejor = (m, vm, rr, am)
            if not mejor:
                print(f"{s:8} {tf:4} pocas operaciones en train (<{BT_MIN_TRADES}); poca muestra para concluir")
                continue
            m_tr, vm, rr, am = mejor
            m_te = metricas(simular(velas, cal, ses, corte, len(velas), vm, rr, am, USAR_SHORT))
            print(f"{s:8} {tf:4} params votos>={vm} RR={rr} ATR={am}")
            print(f"           train: {linea(m_tr)}")
            print(f"           test : {linea(m_te)}")
            resumen.append((s, tf, vm, rr, am, m_tr, m_te))
            time.sleep(0.2)
    if resumen:
        print("\nRESUMEN (solo cuentan los que ganan tambien en TEST, con 5+ operaciones):")
        buenos = [x for x in resumen if x[6]["exp"] > 0 and x[6]["n"] >= 5]
        for s, tf, vm, rr, am, _, te in sorted(buenos, key=lambda x: -x[6]["exp"]):
            print(f"  {s:8} {tf:4} votos>={vm} RR={rr} ATR={am}  test {linea(te)}")
        if not buenos:
            print("  Ninguna combinacion mantuvo ventaja en test. Eso tambien es informacion valiosa.")
        print("\nOJO: pocas operaciones = resultados poco fiables. Si train es muy bueno y test malo, es sobreajuste.")


# ---------------------------------- DATOS ------------------------------------
def pedir(path, params):
    err = None
    for host in HOSTS:
        try:
            with urllib.request.urlopen(f"{host}{path}?{urllib.parse.urlencode(params)}", timeout=15) as r:
                return json.loads(r.read())
        except Exception as e:
            err = e
    raise RuntimeError(f"Binance no responde: {err}")


def bajar_velas(simbolo, tf, n):
    out, end = [], None
    while len(out) < n:
        lim = min(1000, n - len(out))
        p = {"symbol": simbolo, "interval": tf, "limit": lim}
        if end:
            p["endTime"] = end
        d = pedir("/api/v3/klines", p)
        if not d:
            break
        out = d + out
        end = d[0][0] - 1
        if len(d) < lim:
            break
    ahora = int(time.time() * 1000)
    return [{"t": k[0], "o": float(k[1]), "h": float(k[2]), "l": float(k[3]), "c": float(k[4]),
             "v": float(k[5])} for k in out if k[6] < ahora]   # solo velas cerradas


def http_texto(url, timeout=15):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=timeout) as r:
        return r.read()


_cache = {}


def cacheado(clave, seg, fn):
    t, val = _cache.get(clave, (0, None))
    if time.time() - t > seg:
        try:
            val = fn()
        except Exception as e:
            if clave not in _cache:
                print(f"  (aviso: no pude cargar {clave}: {e})")
            val = val if val is not None else None
        _cache[clave] = (time.time(), val)
    return val


# ------------------------------ CALENDARIO -----------------------------------
def cargar_calendario():
    data = json.loads(http_texto(CALENDARIO_URL))
    ev = []
    for e in data:
        if e.get("impact") != "High" or e.get("country") not in PAISES:
            continue
        try:
            ev.append({"t": datetime.fromisoformat(e["date"]), "pais": e["country"], "titulo": e.get("title", ""),
                       "prev": e.get("forecast", "")})
        except Exception:
            continue
    return ev


def evento_cerca(eventos, ahora=None):
    """Devuelve el evento de alto impacto que bloquea ahora, o None."""
    ahora = ahora or datetime.now(timezone.utc)
    for e in eventos or []:
        if e["t"] - timedelta(minutes=MIN_ANTES) <= ahora <= e["t"] + timedelta(minutes=MIN_DESPUES):
            return e
    return None


def proximos(eventos, horas=24, ahora=None):
    ahora = ahora or datetime.now(timezone.utc)
    return sorted([e for e in eventos or [] if ahora <= e["t"] <= ahora + timedelta(hours=horas)], key=lambda e: e["t"])


# ------------------------------- NOTICIAS ------------------------------------
BULL = ["surg", "rall", "soar", "jump", "gain", "approv", "inflow", "adopt", "record", "breakout", "bullish",
        "upgrad", "partner", "accumul", "rebound", "recover", "launch", "integrat", "outperform"]
BEAR = ["crash", "plung", "drop", "fall", "slump", "hack", "exploit", "ban", "lawsuit", "sues", "liquidat",
        "outflow", "bearish", "selloff", "sell-off", "fraud", "delist", "collaps", "fear", "tumbl", "probe",
        "investigat", "stolen", "shutdown", "bankrupt"]
NOMBRES = {"BTC": ["bitcoin", "btc"], "ETH": ["ethereum", "ether", "eth"], "SOL": ["solana", "sol"],
           "ADA": ["cardano", "ada"], "LINK": ["chainlink", "link"], "LTC": ["litecoin", "ltc"],
           "BNB": ["bnb", "binance"]}


def cargar_noticias():
    items = []
    for url in FEEDS:
        try:
            root = ET.fromstring(http_texto(url))
        except Exception:
            continue
        for it in root.iter("item"):
            titulo = (it.findtext("title") or "").strip()
            try:
                ts = parsedate_to_datetime(it.findtext("pubDate"))
                if ts.tzinfo is None:
                    ts = ts.replace(tzinfo=timezone.utc)
            except Exception:
                ts = datetime.now(timezone.utc)
            if titulo:
                items.append((ts, titulo))
    return items


def puntaje_titular(titulo):
    toks = re.findall(r"[a-z\-]+", titulo.lower())
    b = sum(1 for k in BULL if any(t.startswith(k) for t in toks))
    m = sum(1 for k in BEAR if any(t.startswith(k) for t in toks))
    return max(-2, min(2, b - m)), toks


def puntaje_noticias(items, simbolo, ahora=None):
    """Puntaje = noticias de la moneda + 0.3 * clima general. Devuelve (puntaje, titular_relevante)."""
    ahora = ahora or datetime.now(timezone.utc)
    base = simbolo.replace("USDT", "")
    nombres = NOMBRES.get(base, [base.lower()])
    coin = mercado = 0.0
    top = None
    for ts, titulo in items or []:
        if ahora - ts > timedelta(hours=NOTICIAS_HORAS):
            continue
        p, toks = puntaje_titular(titulo)
        mercado += p
        if any(n in toks for n in nombres):
            coin += p
            if top is None or abs(p) > abs(top[0]):
                top = (p, titulo)
    return coin + 0.3 * mercado, (top[1] if top else None)


def fear_greed():
    d = json.loads(http_texto("https://api.alternative.me/fng/?limit=1"))["data"][0]
    return int(d["value"]), d["value_classification"]


# --------------------------------- ALERTAS -----------------------------------
def evaluar(simbolo, tf, velas, cal, ses_ult, eventos, noticias):
    """Devuelve lista de (direccion, motivo_bloqueo_o_None) para la ultima vela cerrada."""
    i = len(velas) - 1
    res = []
    if cal["atr"][i] * ATR_STOP / velas[i]["c"] < MIN_STOP_PCT:
        return res       # movimiento demasiado chico (stablecoin o mercado muerto): no vale la pena
    for d, serie in ((1, cal["longv"]), (-1, cal["shortv"])):
        if d == -1 and not USAR_SHORT:
            continue
        if serie[i] >= VOTOS_MIN and serie[i - 1] < VOTOS_MIN:
            if not direccion_ok(ses_ult, d):
                res.append((d, "tendencia 4h en contra"))
                continue
            ev = evento_cerca(eventos)
            if ev:
                res.append((d, f"evento {ev['pais']} {ev['titulo']}"))
                continue
            p, _ = puntaje_noticias(noticias, simbolo)
            if (d == 1 and p <= -VETO_NOTICIAS) or (d == -1 and p >= VETO_NOTICIAS):
                res.append((d, f"noticias en contra (puntaje {p:+.1f})"))
                continue
            res.append((d, None))
    return res


def fmt(p):
    return f"{p:,.2f}" if p >= 1 else f"{p:.5f}"


def armar(simbolo, tf, d, velas, cal, eventos, noticias, fng):
    i = len(velas) - 1
    p, a = velas[i]["c"], cal["atr"][i]
    stop = p - d * ATR_STOP * a
    obj = p + d * RR * ATR_STOP * a
    ok = [NOMBRES_IND[k] for k, x in enumerate(cal["votos"][i]) if x == d]
    pn, top = puntaje_noticias(noticias, simbolo)
    prox = proximos(eventos, 12)
    txt = (f"{'🟢 LONG' if d == 1 else '🔴 SHORT'} {simbolo} [{tf}]\n"
           f"Precio {fmt(p)} | RSI {cal['rsi'][i]:.0f} | ADX {cal['adx'][i]:.0f}\n"
           f"Confluencia {len(ok)}/{N_IND}: {', '.join(ok)}\n"
           f"Stop {fmt(stop)} ({(stop / p - 1) * 100:+.1f}%) | Objetivo {fmt(obj)} ({(obj / p - 1) * 100:+.1f}%) | RR {RR}\n"
           f"Noticias: {pn:+.1f}" + (f" - {top[:90]}" if top else "") + "\n")
    if fng:
        txt += f"Fear&Greed: {fng[0]} ({fng[1]})\n"
    if prox:
        e = prox[0]
        txt += f"Proximo evento: {e['pais']} {e['titulo']} {e['t'].astimezone().strftime('%a %H:%M')}\n"
    return txt + "Alerta tecnica, no recomendacion."


def telegram(texto):
    tok, chat = os.environ.get("TELEGRAM_TOKEN"), os.environ.get("TELEGRAM_CHAT_ID")
    if not tok or not chat:
        return
    try:
        body = urllib.parse.urlencode({"chat_id": chat, "text": texto}).encode()
        urllib.request.urlopen(f"https://api.telegram.org/bot{tok}/sendMessage", body, timeout=15)
    except Exception as e:
        print(f"  (Telegram fallo: {e})")


PROX = {}


def actualizar_simbolos():
    """Tu lista base + las TOP_N monedas USDT con mas volumen en 24h (edita SIMBOLOS en el lugar)."""
    base = list(SIMBOLOS_BASE)
    if AUTO_TOP:
        try:
            ok = []
            for x in pedir("/api/v3/ticker/24hr", {}):
                s = x["symbol"]
                if s.endswith("USDT") and s[:-4] not in STABLES:
                    ok.append((float(x["quoteVolume"]), s))
            ok.sort(reverse=True)
            extra = [s for _, s in ok[:TOP_N]]
        except Exception as e:
            print(f"  (no pude leer el ranking de volumen, uso lista fija: {e})")
            extra = SIMBOLOS_EXTRA
        base += [s for s in extra if s not in base]
    SIMBOLOS[:] = base
    return base


def escanear(vistos, detalle=False, max_edad_min=None):
    cacheado("simbolos", 86400, actualizar_simbolos)
    eventos =cacheado("calendario", 1800, cargar_calendario)
    noticias = cacheado("noticias", 600, cargar_noticias)
    fng = cacheado("fng", 3600, fear_greed)
    if detalle:
        print(f"Fear & Greed: {fng[0]} ({fng[1]})" if fng else "Fear & Greed: n/d")
        ev = evento_cerca(eventos)
        print("PAUSA por evento: " + f"{ev['pais']} {ev['titulo']}" if ev else "Sin evento de alto impacto en este momento.")
        for e in proximos(eventos, 48)[:6]:
            print(f"  proximo: {e['t'].astimezone().strftime('%a %d %H:%M')} {e['pais']} {e['titulo']}")
        print()
    for s in SIMBOLOS:
        try:
            htf = cacheado(f"4h_{s}", 600, lambda s=s: sesgo_4h(bajar_velas(s, "4h", 400)))
            for tf in TEMPORALIDADES:
                nxt = PROX.get((s, tf))
                if not detalle and nxt and time.time() * 1000 < nxt:
                    continue     # todavia no cerro una vela nueva: no hace falta volver a pedir datos
                velas = bajar_velas(s, tf, 400)
                if velas:
                    PROX[(s, tf)] = velas[-1]["t"] + 2 * TF_MS[tf] + 3000
                if len(velas) < 210 or htf is None:
                    continue
                cal = calcular(velas)
                ses = alinear_sesgo(velas, htf, tf)[-1]
                i = len(velas) - 1
                if detalle:
                    pn, top = puntaje_noticias(noticias, s)
                    sx = {1: "alcista", -1: "bajista", 0: "mixta", None: "-"}[ses]
                    print(f"{s:8} {tf:4} L{cal['longv'][i]}/{N_IND} S{cal['shortv'][i]}/{N_IND} 4h:{sx:8} RSI {cal['rsi'][i]:4.0f} "
                          f"ADX {cal['adx'][i]:3.0f} noticias {pn:+.1f}")
                for d, bloqueo in evaluar(s, tf, velas, cal, ses, eventos, noticias):
                    if max_edad_min and time.time() * 1000 - (velas[-1]["t"] + TF_MS[tf]) > max_edad_min * 60000:
                        continue     # senal vieja (el script no corrio a tiempo): no avisa
                    clave =(s, tf, d, velas[-1]["t"])
                    if clave in vistos:
                        continue
                    vistos.add(clave)
                    hora = datetime.now().strftime("%H:%M:%S")
                    if bloqueo:
                        print(f"{hora} {s} {tf} {'LONG' if d == 1 else 'SHORT'} bloqueado: {bloqueo}")
                        continue
                    msg = armar(s, tf, d, velas, cal, eventos, noticias, fng)
                    print("\a" + hora + "\n" + msg + "\n")
                    telegram(msg)
        except Exception as e:
            print(f"{s}: error ({e})")


# --------------------------------- SELFTEST ----------------------------------
def selftest():
    assert all(abs(x - 5) < 1e-9 for x in ema([5.0] * 50, 20))
    assert rsi([float(i) for i in range(100)])[-1] > 99

    def serie(f, n=400, vol=lambda i: 100.0 + i * 0.2):
        return [{"t": i * 900000, "o": f(i), "h": f(i) + 0.3, "l": f(i) - 0.3, "c": f(i), "v": vol(i)} for i in range(n)]

    import math
    sube = serie(lambda i: 100 + i * 0.1 + 3.0 * math.sin(i / 5) + 1.2 * math.sin(i / 1.7))
    cs = calcular(sube)
    print("  max votos long en subida:", max(cs["longv"][WARM:]), "de", N_IND)
    assert max(cs["longv"][WARM:]) >= 8, "una subida con ondas debe dar >=8 votos long alguna vez"
    # indicadores nuevos
    hh = [x["h"] for x in sube]
    ll = [x["l"] for x in sube]
    cc = [x["c"] for x in sube]
    vv = [x["v"] for x in sube]
    assert supertrend([100 + i for i in range(100)], [99 + i for i in range(100)], [99.5 + i for i in range(100)])[-1] == 1
    k, d = stoch_rsi(rsi(cc))
    assert all(-1e-9 <= x <= 1 + 1e-9 for x in k)
    assert all(0 <= x <= 100 for x in mfi(hh, ll, cc, vv))
    assert all(abs(x - 7) < 1e-9 for x in vwap_rolling([7] * 60, [7] * 60, [7] * 60, [1] * 60))
    mid, pb = bollinger(cc)
    assert abs(mid[-1] - sum(cc[-20:]) / 20) < 1e-9
    baja = [{"t": x["t"], "o": 300 - x["c"], "h": 300 - x["l"], "l": 300 - x["h"], "c": 300 - x["c"],
             "v": x["v"]} for x in sube]
    cb = calcular(baja)
    assert max(cb["shortv"][WARM:]) >= 8

    # simulacion: tendencia alcista con ruido -> corre sin errores y devuelve numeros coherentes
    ses = [None] * len(sube)
    tr = simular(sube, cs, ses, WARM, len(sube), 7, 2.0, 1.5)
    m = metricas(tr)
    assert m["n"] >= 0 and all(-3 < x < 3.5 for x in tr)

    # sesgo 4h sin mirar el futuro
    v4 = [{"t": i * TF_MS["4h"], "o": 100 + i, "h": 101 + i, "l": 99 + i, "c": 100 + i, "v": 1.0} for i in range(300)]
    htf = sesgo_4h(v4)
    assert htf[1][250] == 1 and htf[1][50] == 0
    al = alinear_sesgo(sube[:10], htf, "15m")
    assert len(al) == 10

    # calendario: veto alrededor de un evento
    ahora = datetime(2026, 1, 7, 13, 0, tzinfo=timezone.utc)
    ev = [{"t": ahora + timedelta(minutes=20), "pais": "USD", "titulo": "CPI", "prev": ""}]
    assert evento_cerca(ev, ahora) is not None
    assert evento_cerca(ev, ahora - timedelta(minutes=30)) is None
    assert evento_cerca(ev, ahora + timedelta(minutes=40)) is None

    # noticias
    n = [(ahora - timedelta(hours=1), "Bitcoin crash as exchange hack sparks fear"),
         (ahora - timedelta(hours=2), "Bitcoin ETF inflows surge to record"),
         (ahora - timedelta(hours=30), "Bitcoin plunges")]
    p, top = puntaje_noticias(n, "BTCUSDT", ahora)
    assert top is not None and -3 < p < 3
    p2, _ = puntaje_noticias([(ahora, "Solana rally as adoption surges"), (ahora, "Solana upgrade approved")], "SOLUSDT", ahora)
    assert p2 >= 3
    largo = "\n".join(f"linea {i} " + "x" * 80 for i in range(200))
    ps = partir(largo, 3500)
    assert len(ps) > 1 and all(len(p) <= 3600 for p in ps) and "".join(ps) == largo + ("" if largo.endswith("\n") else "")[:0] or "".join(ps).replace("\n", "") == largo.replace("\n", "")
    buf = io.StringIO()
    with contextlib.redirect_stdout(Tee(buf)):
        print("hola tee")
    assert "hola tee" in buf.getvalue()
    print("selftest OK")


class Tee:
    """Escribe en varios destinos a la vez (pantalla y memoria)."""

    def __init__(self, *destinos):
        self.d = destinos

    def write(self, x):
        for a in self.d:
            a.write(x)

    def flush(self):
        for a in self.d:
            a.flush()


def partir(texto, n=3500):
    """Parte un texto largo en mensajes de Telegram (limite 4096 caracteres)."""
    partes, actual = [], ""
    for linea in texto.splitlines(keepends=True):
        if len(actual) + len(linea) > n and actual:
            partes.append(actual)
            actual = ""
        actual += linea
    if actual.strip():
        partes.append(actual)
    return partes


ESTADO_ARCHIVO = "estado.json"
VENTANA_MIN = 60     # en modo --ciclo, solo avisa senales de velas cerradas hace menos de 60 min


def ciclo():
    """Una sola pasada (para correr cada 15 min en la nube). Recuerda lo ya avisado en estado.json."""
    vistos = set()
    try:
        with open(ESTADO_ARCHIVO) as fh:
            for k in json.load(fh):
                p = k.split("|")
                vistos.add((p[0], p[1], int(p[2]), int(p[3])))
    except Exception:
        pass
    escanear(vistos, max_edad_min=VENTANA_MIN)
    corte = (time.time() - 3 * 86400) * 1000
    with open(ESTADO_ARCHIVO, "w") as fh:
        json.dump(sorted(f"{s}|{tf}|{d}|{t}" for s, tf, d, t in vistos if t > corte), fh)


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        selftest()
    elif "--ciclo" in sys.argv:
        ciclo()
    elif "--backtest" in sys.argv:
        buf = io.StringIO()
        with contextlib.redirect_stdout(Tee(sys.stdout, buf)):
            backtest()
        if "--telegram" in sys.argv:
            txt = buf.getvalue()
            k = txt.find("RESUMEN")
            cuerpo = txt[k:] if k >= 0 else txt[-3000:]
            for p in partir("📊 BACKTEST terminado\n" + cuerpo):
                telegram(p)
    elif "--once" in sys.argv:
        escanear(set(), detalle=True)
    else:
        vistos = set()
        cacheado("simbolos", 86400, actualizar_simbolos)
        print(f"Vigilando {len(SIMBOLOS)} monedas ({', '.join(s.replace('USDT', '') for s in SIMBOLOS)}) en "
              f"{', '.join(TEMPORALIDADES)} (votos >= {VOTOS_MIN}/{N_IND}). Ctrl+C para salir.")
        telegram("✅ Crypto Alertas PRO iniciado")
        while True:
            escanear(vistos)
            time.sleep(CADA_SEGUNDOS)
