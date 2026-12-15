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
SIMBOLOS_BASE = ["BTCUSDT", "ETHUSDT", "SOLUSDT", "ADAUSDT", "LINKUSDT", "LTCUSDT", "BNBUSDT",
                 "XRPUSDT", "DOGEUSDT", "AVAXUSDT", "DOTUSDT", "TONUSDT", "NEARUSDT", "SUIUSDT",
                 "AAVEUSDT", "UNIUSDT", "ATOMUSDT", "INJUSDT", "ARBUSDT", "OPUSDT", "APTUSDT"]
AUTO_TOP = False         # True = suma ademas las mas operadas de Binance (puede traer monedas raras)
TOP_N = 20               # cuantas de las mas operadas (USDT) se agregan a tu lista base
SIMBOLOS_EXTRA = ["XRPUSDT", "DOGEUSDT", "AVAXUSDT", "DOTUSDT", "TONUSDT", "NEARUSDT", "SUIUSDT",
                  "AAVEUSDT", "UNIUSDT", "ATOMUSDT", "INJUSDT", "ARBUSDT", "OPUSDT", "APTUSDT"]  # si falla la API
STABLES = {"USDC", "FDUSD", "TUSD", "USDP", "DAI", "EUR", "AEUR", "USDE", "PYUSD", "XUSD", "BUSD", "USD1",
           "WBTC", "WBETH", "BFUSD", "EURI", "USDT", "RLUSD", "U", "USDG", "USDS", "USD0", "USDD", "FRAX",
           "LUSD", "GUSD", "USDX", "PAXG", "XAUT", "USDSB", "AUSD", "SUSDE", "BUIDL", "USTC"}
MIN_STOP_PCT = 0.003     # ignora senales cuyo stop sea < 0.3% del precio (las comisiones se lo comen; filtra stablecoins)
SIMBOLOS = list(SIMBOLOS_BASE)
TEMPORALIDADES = ["15m", "30m", "4h"]
VOTOS_MIN = 8            # cuantos de los 10 indicadores deben coincidir (10 = todos; 7 = mas senales)
RR = 2.0                 # objetivo = RR veces el riesgo
ATR_STOP = 2.0          # stop a 2 veces el ATR (mas lejos = menos stops por ruido)
USAR_SHORT = True
FILTRO_4H = True         # exige tendencia mayor 4h a favor (para 15m y 30m)
CADA_SEGUNDOS = 60
MAX_POR_HORA = 4         # tope de seguridad (no es objetivo): salen solo las que superan MIN_CALIDAD
MIN_CALIDAD_FINDE = 75   # los fines de semana (poca liquidez) se exige mas
BTC_IMPULSO_1H = 1.2      # si Bitcoin se mueve mas de este % en 1 hora, el bot se pausa
BTC_IMPULSO_VELA = 0.7   # o mas de este % en una sola vela de 15m
OBJ_MIN_PROB = 0.30      # el objetivo tiene que haberse alcanzado en al menos 30% de los casos recientes
MIN_CALIDAD = 65         # puntaje minimo (0-100): si nada lo supera, no llega nada
CAPITAL = 100.0          # tu capital en USDT (solo para calcular el tamano de la posicion)
RIESGO_PCT = 0.5         # % del capital que arriesgas por operacion
LEV_MAX = 3              # apalancamiento maximo sugerido
MARGEN_MAX_PCT = 25      # % maximo del capital como margen en una sola operacion
PRUEBA_RESTA = 15        # senales de prueba: hasta 15 puntos por debajo del minimo (marcadas, para medir, NO operar)
MAX_PRUEBA_DIA = 6       # maximo de senales de prueba por dia
COOLDOWN_H = 4           # no repite la misma moneda y direccion durante estas horas
SILENCIO_DESDE, SILENCIO_HASTA = 23, 8   # hora Argentina: de 23:00 a 08:00 no manda nada (dormis)
VOLATIL_DESDE, VOLATIL_HASTA = 10.5, 13.0  # hora Argentina: apertura de EE.UU. y datos de las 10:30, el tramo mas movido
VOLATIL_RESTA = 10       # puntos que resta en ese tramo (15m resta otro tanto)
EXT_VELAS, EXT_ATR = 8, 4.5   # "entrada tardia": si en las ultimas 8 velas ya se movio mas de 4.5 ATR en esa direccion
EXT_RESTA = 12           # puntos que resta una entrada tardia (otros 8 si es SHORT de 15:00 a 22:00 Argentina)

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

TF_MS = {"15m": 900000, "30m": 1800000, "1h": 3600000, "4h": 14400000, "1d": 86400000}
WARM = 100
UA = {"User-Agent": "Mozilla/5.0 (crypto-alertas)"}
try:
    from zoneinfo import ZoneInfo
    TZ_LON, TZ_NY, TZ_TOK = ZoneInfo("Europe/London"), ZoneInfo("America/New_York"), ZoneInfo("Asia/Tokyo")
except Exception:    # sin base de zonas horarias: usa horas fijas (invierno)
    TZ_LON, TZ_NY, TZ_TOK = timezone.utc, timezone(timedelta(hours=-5)), timezone(timedelta(hours=9))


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
    e20, e50 = ema(c, 20), ema(c, 50)      # tendencia de unos dias (mas rapida que EMA50/200, que mira semanas)
    ct, bs = [], []
    for i, x in enumerate(v4):
        ct.append(x["t"] + TF_MS["4h"])
        if i < 60:
            bs.append(0)
        else:
            bs.append(1 if (c[i] > e50[i] and e20[i] > e50[i]) else -1 if (c[i] < e50[i] and e20[i] < e50[i]) else 0)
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
    return sesgo is None or sesgo == 0 or sesgo == d      # solo se bloquea si la tendencia 4h es claramente contraria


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


def semaforo(m):
    if m["n"] >= 30 and m["exp"] >= 0.15 and m["pf"] >= 1.3:
        return "🟢"
    if m["n"] >= 15 and m["exp"] > 0.05:
        return "🟡"
    return "⚪"


def texto_resumen(resumen):
    """Resumen en lenguaje simple. resumen = [(simbolo, tf, votos, rr, atr, m_train, m_test), ...]"""
    tests = [x[6] for x in resumen]
    n_comb = len(tests)
    gan = sum(1 for m in tests if m["exp"] > 0)
    n_tr = sum(m["n"] for m in tests)
    tot = sum(m["tot"] for m in tests)
    exp = tot / n_tr if n_tr else 0.0
    top = sorted(resumen, key=lambda x: -x[6]["exp"])[:5]
    verdes = [x for x in resumen if semaforo(x[6]) == "🟢"]
    L = ["RESUMEN SIMPLE",
         f"Probe {n_comb} combinaciones (moneda + temporalidad) con datos que el bot NO habia visto.",
         f"- Ganaron: {gan} de {n_comb}. Perdieron: {n_comb - gan}.",
         f"- Promedio de TODAS juntas: {exp:+.2f}R por operacion ({n_tr} operaciones en total).",
         "(1R = lo que arriesgas en cada operacion. +0.10R = ganas el 10% de lo que arriesgas, en promedio.)",
         "", "Las 5 mejores:"]
    for s, tf, vm, rr, am, _, te in top:
        L.append(f"{semaforo(te)} {s.replace('USDT', '')} {tf}: {te['n']} operaciones, acierta {te['win']:.0f}%, "
                 f"total {te['tot']:+.1f}R")
    L += ["", "🟢 evidencia razonable | 🟡 prometedora | ⚪ sin evidencia (puede ser suerte)", ""]
    if verdes:
        L.append("VEREDICTO: hay al menos una combinacion con evidencia razonable. Seguir probando en simulacion.")
    elif exp > 0.05:
        L.append("VEREDICTO: resultados mixtos y poco concluyentes. Seguir probando en simulacion, sin dinero real.")
    else:
        L.append("VEREDICTO: sin ventaja demostrada. En conjunto da casi cero o negativo. No operar con dinero real.")
    return "\n".join(L)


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
        print("\n" + texto_resumen(resumen))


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
HORIZ_BARS = {"15m": 12, "30m": 24, "1h": 24, "4h": 18}
BTC_ESTADO = [0]
BTC_IMPULSO = [0]


def objetivo_realista(velas, d, dist, horizonte, hist=300):
    """Mira las ultimas velas: que parte de las veces el precio se movio al menos `dist` en la direccion d
    dentro del horizonte tipico de la operacion. Si casi nunca, el objetivo es poco realista para esta moneda."""
    n = len(velas)
    tot = hits = 0
    for j in range(max(0, n - 1 - hist), n - 1 - horizonte):
        c = velas[j]["c"]
        seg = velas[j + 1:j + 1 + horizonte]
        mov = (max(x["h"] for x in seg) - c) if d == 1 else (c - min(x["l"] for x in seg))
        tot += 1
        hits += mov >= dist
    return tot == 0 or hits / tot >= OBJ_MIN_PROB


def tendencia_btc():
    """(tendencia 1h, impulso). Tendencia: +1 alcista, -1 bajista, 0 mixta. Impulso: +1/-1 si Bitcoin se esta
    moviendo bruscamente (sube o baja rapido), 0 si esta tranquilo. Las demas monedas lo siguen mucho."""
    v = bajar_velas("BTCUSDT", "1h", 120)
    if len(v) < 60:
        return 0, 0
    c = [x["c"] for x in v]
    e20, e50 = ema(c, 20), ema(c, 50)
    tend = 1 if (c[-1] > e50[-1] and e20[-1] > e50[-1]) else -1 if (c[-1] < e50[-1] and e20[-1] < e50[-1]) else 0
    imp = 0
    q = bajar_velas("BTCUSDT", "15m", 12)
    if len(q) >= 6:
        r1h = (q[-1]["c"] / q[-5]["o"] - 1) * 100          # ultima hora (4 velas)
        r1v = max(((x["c"] / x["o"] - 1) * 100 for x in q[-4:]), key=abs)   # la vela mas brusca de la ultima hora
        if abs(r1h) >= BTC_IMPULSO_1H or abs(r1v) >= BTC_IMPULSO_VELA:
            imp = 1 if (r1h if abs(r1h) >= abs(r1v) else r1v) > 0 else -1
    return tend, imp


def tendencia_diaria(simbolo):
    """Tendencia del grafico diario: +1 alcista, -1 bajista, 0 mixta (EMA20 y EMA50)."""
    v = bajar_velas(simbolo, "1d", 120)
    if len(v) < 60:
        return 0
    c = [x["c"] for x in v]
    e20, e50 = ema(c, 20), ema(c, 50)
    return 1 if (c[-1] > e50[-1] and e20[-1] > e50[-1]) else -1 if (c[-1] < e50[-1] and e20[-1] < e50[-1]) else 0


def evaluar(simbolo, tf, velas, cal, ses_ult, eventos, noticias, btc=0, imp=0):
    """Devuelve lista de (direccion, motivo_bloqueo_o_None) para la ultima vela cerrada."""
    i = len(velas) - 1
    res = []
    if cal["atr"][i] * ATR_STOP / velas[i]["c"] < MIN_STOP_PCT:
        return res       # movimiento demasiado chico (stablecoin o mercado muerto): no vale la pena
    for d, serie in ((1, cal["longv"]), (-1, cal["shortv"])):
        if d == -1 and not USAR_SHORT:
            continue
        if serie[i] >= VOTOS_MIN and serie[i - 1] < VOTOS_MIN:
            pen = []             # contratendencias: restan puntos y avisan, no bloquean
            if not direccion_ok(ses_ult, d):
                pen.append("4h")
            ev = evento_cerca(eventos)
            if ev:
                res.append((d, f"evento {ev['pais']} {ev['titulo']}", []))
                continue
            p, _ = puntaje_noticias(noticias, simbolo)
            if (d == 1 and p <= -VETO_NOTICIAS) or (d == -1 and p >= VETO_NOTICIAS):
                res.append((d, f"noticias en contra (puntaje {p:+.1f})", []))
                continue
            if imp:
                res.append((d, "Bitcoin en movimiento brusco (espero que se calme)", []))
                continue
            if simbolo != "BTCUSDT" and btc == -d:
                pen.append("btc")
            if exceso_movimiento(velas, cal["atr"], d) > EXT_ATR:
                pen.append("ext")    # entrada tardia: el movimiento ya ocurrio
            dist = RR * ATR_STOP * cal["atr"][i]
            if not objetivo_realista(velas, d, dist, HORIZ_BARS.get(tf, 12)):
                pen.append("obj")    # objetivo dificil: resta puntos y avisa, no bloquea
            res.append((d, None, pen))
    return res


def fmt(p):
    return f"{p:,.2f}" if p >= 1 else f"{p:.5f}"


def sesion_mercado(ahora=None):
    """(puntos 0-10, nombre, en_apertura). Londres 08:00-16:30, Nueva York 09:30-16:00, Tokio 09:00-15:00 (hora local)."""
    ahora = ahora or datetime.now(timezone.utc)

    def abierto(tz, h1, m1, h2, m2):
        t = ahora.astimezone(tz)
        if t.weekday() >= 5:
            return False, False
        ini = t.replace(hour=h1, minute=m1, second=0, microsecond=0)
        fin = t.replace(hour=h2, minute=m2, second=0, microsecond=0)
        return ini <= t < fin, ini <= t < ini + timedelta(minutes=30)

    lon, a1 = abierto(TZ_LON, 8, 0, 16, 30)
    ny, a2 = abierto(TZ_NY, 9, 30, 16, 0)
    tok, a3 = abierto(TZ_TOK, 9, 0, 15, 0)
    ap = a1 or a2 or a3
    if lon and ny:
        return 10, "Londres + Nueva York (maxima liquidez)", ap
    if ny:
        return 8, "Nueva York", ap
    if lon:
        return 6, "Londres", ap
    if tok:
        return 4, "Tokio", ap
    if ahora.weekday() >= 5:
        return 0, "Fin de semana (poca liquidez)", ap
    return 0, "Fuera del horario de los grandes mercados", ap


def hora_ar(ahora=None):
    """Hora Argentina como numero (10.5 = 10:30)."""
    t = (ahora or datetime.now(timezone.utc)).astimezone(AR)
    return t.hour + t.minute / 60


def en_silencio(ahora=None):
    h = hora_ar(ahora)
    return h >= SILENCIO_DESDE or h < SILENCIO_HASTA


def tramo_volatil(ahora=None):
    ahora = ahora or datetime.now(timezone.utc)
    return ahora.astimezone(AR).weekday() < 5 and VOLATIL_DESDE <= hora_ar(ahora) < VOLATIL_HASTA


def exceso_movimiento(velas, atr, d):
    """Cuantos ATR se movio el precio en la direccion d en las ultimas EXT_VELAS velas (entrada tardia si es mucho)."""
    i = len(velas) - 1
    if i < EXT_VELAS or not atr[i]:
        return 0.0
    return (velas[i]["c"] - velas[i - EXT_VELAS]["c"]) * d / atr[i]


TIPO_OP = {"15m": ("⚡ SCALPING", "minutos a 2-3 horas. Cerrala hoy mismo"),
           "30m": ("📅 INTRADIA", "de 2 a 12 horas. Cerrala en el dia"),
           "1h": ("📅 INTRADIA", "de 4 a 24 horas"),
           "4h": ("🗓️ SWING", "de 1 a 3 dias. Es la mas lenta y la mas solida")}
PESO_TF = {"15m": 3, "30m": 6, "1h": 8, "4h": 10}


def puntaje_calidad(simbolo, tf, d, velas, cal, noticias, ahora=None, fng=None, diario=0, pen=()):
    """Calidad de la senal de 0 a 100: votos 35, fuerza ADX 15, temporalidad 10, noticias 10, stop razonable 10,
    volumen 10, horario de mercados 10 (menos 10 si es la apertura de Londres, Nueva York o Tokio)."""
    i = len(velas) - 1
    n_ok = sum(1 for x in cal["votos"][i] if x == d)
    pts = 35 * n_ok / N_IND
    pts += 15 * min(cal["adx"][i], 40) / 40
    pts += PESO_TF.get(tf, 3)
    pn, _ = puntaje_noticias(noticias, simbolo)
    pts += 10 * (max(-3, min(3, pn * d)) + 3) / 6
    stop_pct = ATR_STOP * cal["atr"][i] / velas[i]["c"] * 100
    pts += 10 if 0.5 <= stop_pct <= 3 else 5 if stop_pct <= 5 else 0
    v = [x["v"] for x in velas[-21:-1]]
    vr = velas[i]["v"] / (sum(v) / len(v)) if v and sum(v) else 1.0
    pts += 10 * min(vr, 2) / 2
    ses, _, ap = sesion_mercado(ahora)
    pts += ses - (10 if ap else 0)
    if "4h" in pen:
        pts -= 12            # va contra la tendencia de 4h
    if "btc" in pen:
        pts -= 10            # va contra Bitcoin
    if "obj" in pen:
        pts -= 10            # el objetivo rara vez se alcanzo en el historial reciente
    if "ext" in pen:
        pts -= EXT_RESTA     # entrada tardia
        if d == -1 and 15 <= hora_ar(ahora) < 22:
            pts -= 8         # SHORT por la tarde/noche tras una caida fuerte: suele frenar y rebotar
    if tramo_volatil(ahora):
        pts -= VOLATIL_RESTA + (VOLATIL_RESTA if tf == "15m" else 0)   # tramo mas movido del dia
    if diario == -d:
        pts -= 15            # va contra la tendencia del grafico diario
    if fng and ((d == -1 and fng[0] <= 15) or (d == 1 and fng[0] >= 85)):
        pts -= 10            # vender con miedo extremo / comprar con euforia extrema: riesgo de rebote brusco
    return int(round(max(0, min(100, pts))))


HIST_ARCHIVO = "historial.json"
HIST_VENCE_DIAS = 3      # una senal que no toca ni stop ni objetivo en 3 dias se da por vencida
HIST_GUARDA_DIAS = 60


def registrar(est, c, tipo, ahora):
    """Anota una senal enviada (real o de prueba) con entrada, stop y objetivo, para revisar despues si se cumplio."""
    if "p" not in c or "riesgo" not in c:
        return
    est.setdefault("hist_nuevas", []).append({
        "id": f"{c['sym']}|{c['tf']}|{c['d']}|{c['t']}", "sym": c["sym"], "tf": c["tf"], "d": c["d"], "tipo": tipo,
        "score": c["score"], "ts": int(ahora), "t": c["t"], "pen": c.get("pen", []),
        "entrada": c["p"], "stop": c["p"] - c["d"] * c["riesgo"], "obj": c["p"] + c["d"] * RR * c["riesgo"],
        "res": None, "mfe": 0.0, "mae": 0.0, "ult": c["p"], "fin": None})


def velas_desde(simbolo, tf, t0):
    """Velas cerradas que empiezan en t0 (ms) o despues."""
    d = pedir("/api/v3/klines", {"symbol": simbolo, "interval": tf, "startTime": int(t0), "limit": 1000})
    ahora = int(time.time() * 1000)
    return [{"t": k[0], "h": float(k[2]), "l": float(k[3]), "c": float(k[4])} for k in d if k[6] < ahora]


def seguir(h, velas, ahora):
    """Recorre las velas posteriores a la senal. Si en una misma vela toca stop y objetivo, cuenta el stop (lo prudente)."""
    e, d = h["entrada"], h["d"]
    for v in velas:
        if h["res"] or v["t"] <= h["t"]:
            continue
        fav = ((v["h"] if d == 1 else v["l"]) - e) * d / e * 100
        adv = (e - (v["l"] if d == 1 else v["h"])) * d / e * 100
        h["mfe"], h["mae"] = max(h["mfe"], fav), max(h["mae"], adv)
        h["ult"] = v["c"]
        if (d == 1 and v["l"] <= h["stop"]) or (d == -1 and v["h"] >= h["stop"]):
            h["res"], h["fin"] = "stop", v["t"]
        elif (d == 1 and v["h"] >= h["obj"]) or (d == -1 and v["l"] <= h["obj"]):
            h["res"], h["fin"] = "obj", v["t"]
    if not h["res"] and ahora - h["ts"] > HIST_VENCE_DIAS * 86400:
        h["res"], h["fin"] = "vencida", int(ahora * 1000)
    return h


def actualizar_historial(hist, ahora=None, traer=None):
    ahora = ahora or time.time()
    traer = traer or velas_desde
    for h in [h for h in hist if not h["res"]][:40]:
        try:
            seguir(h, traer(h["sym"], h["tf"], h["t"] + TF_MS[h["tf"]]), ahora)
        except Exception as ex:
            print(f"historial {h['id']}: {ex}")
    return hist


def r_de(h):
    """Resultado en R: objetivo = +RR, stop = -1, abierta = ganancia o perdida de hoy medida en riesgos."""
    if h["res"] == "obj":
        return float(RR)
    if h["res"] == "stop":
        return -1.0
    riesgo = abs(h["stop"] - h["entrada"]) / h["entrada"] * 100
    return (h["ult"] - h["entrada"]) * h["d"] / h["entrada"] * 100 / riesgo


def texto_registro(hist, ahora=None, dias=7):
    ahora = ahora or time.time()
    L = [f"📒 Registro de senales (ultimos {dias} dias)"]
    hay = False
    for tipo, nombre in (("real", "Reales"), ("prueba", "De prueba")):
        hs = [h for h in hist if h["tipo"] == tipo and ahora - h["ts"] < dias * 86400]
        if not hs:
            continue
        hay = True
        n = lambda r: sum(1 for h in hs if h["res"] == r)
        ab = sum(1 for h in hs if not h["res"])
        L.append(f"{nombre}: {len(hs)} | 🎯 {n('obj')} objetivo | 🛑 {n('stop')} stop | ⏳ {ab} abiertas"
                 + (f" | {n('vencida')} vencidas" if n("vencida") else "") + f" | balance {sum(r_de(h) for h in hs):+.1f}R")
    if not hay:
        return L[0] + "\nTodavia no hay senales registradas."
    L.append("(R = lo que arriesgabas: objetivo +2R, stop -1R)")
    ult = sorted([h for h in hist if h["tipo"] == "real"], key=lambda h: -h["ts"])[:5]
    for h in ult:
        est = {"obj": "🎯 objetivo", "stop": "🛑 stop", "vencida": "⌛ vencida", None: "⏳ abierta"}[h["res"]]
        L.append(f"• {h['sym'].replace('USDT', '')} {h['tf']} {'COMPRA' if h['d'] == 1 else 'VENTA'} "
                 f"{datetime.fromtimestamp(h['ts'], AR).strftime('%d/%m %H:%M')}: {est} ({r_de(h):+.1f}R)")
    return "\n".join(L)


def cargar_historial():
    try:
        with open(HIST_ARCHIVO) as fh:
            return json.load(fh)
    except Exception:
        return []


def guardar_historial(hist, ahora=None):
    ahora = ahora or time.time()
    hist = [h for h in hist if ahora - h["ts"] < HIST_GUARDA_DIAS * 86400]
    with open(HIST_ARCHIVO, "w") as fh:
        json.dump(hist, fh)


def procesar_candidatos(cands, est, ahora=None):
    """Elige las mejores senales respetando el maximo por hora y la pausa por moneda. est se guarda entre corridas."""
    ahora = ahora or time.time()
    est["enviadas"] = [t for t in est.get("enviadas", []) if ahora - t < 3600]
    est["cooldown"] = {k: t for k, t in est.get("cooldown", {}).items() if ahora - t < COOLDOWN_H * 3600}
    libres = MAX_POR_HORA - len(est["enviadas"])
    elegidas = []
    hora = datetime.now().strftime("%H:%M:%S")
    finde = datetime.fromtimestamp(ahora, timezone.utc).weekday() >= 5
    umbral = MIN_CALIDAD_FINDE if finde else MIN_CALIDAD
    for c in sorted(cands, key=lambda c: -c["score"]):
        clave = f"{c['sym']}|{c['d']}"
        etiqueta = f"{hora} {c['sym']} {c['tf']} {'LONG' if c['d'] == 1 else 'SHORT'} calidad {c['score']}"
        if c["score"] < umbral:
            n_pruebas = len([t for t in est.get("pruebas", []) if ahora - t < 86400])
            if c["score"] >= umbral - PRUEBA_RESTA and clave not in est["cooldown"] and n_pruebas < MAX_PRUEBA_DIA:
                texto = ("🧪 SEÑAL DE PRUEBA · NO OPERAR\nCalidad media: la mando solo para medir si el bot acierta. "
                         "Si llega una de ALTA calidad, esa si es para operar.\n\n" + c["msg"])
                print("\a" + hora + "\n" + texto + "\n")
                telegram(texto)
                est["pruebas"] = [t for t in est.get("pruebas", []) if ahora - t < 86400] + [ahora]
                est["cooldown"][clave] = ahora
                registrar(est, c, "prueba", ahora)
            else:
                print(f"{etiqueta}: descartada (menos de {umbral}{' por ser fin de semana' if finde else ''})")
        elif clave in est["cooldown"]:
            print(f"{etiqueta}: descartada (ya avise de esta moneda hace poco)")
        elif libres <= 0:
            print(f"{etiqueta}: descartada (limite de {MAX_POR_HORA} por hora)")
        else:
            print("\a" + hora + "\n" + c["msg"] + "\n")
            telegram(c["msg"])
            est["enviadas"].append(ahora)
            est["cooldown"][clave] = ahora
            registrar(est, c, "real", ahora)
            libres -= 1
            elegidas.append(c)
    return elegidas


AR = timezone(timedelta(hours=-3))
FNG_ES = {"Extreme Fear": "miedo extremo", "Fear": "miedo", "Neutral": "neutral", "Greed": "codicia",
          "Extreme Greed": "codicia extrema"}


def tamano_posicion(stop_frac, factor=1.0):
    """Cuanto abrir para perder solo RIESGO_PCT del capital si toca el stop, sin pasar el margen maximo."""
    riesgo = CAPITAL * RIESGO_PCT / 100 * factor
    margen_max = CAPITAL * MARGEN_MAX_PCT / 100
    nocional = min(riesgo / max(stop_frac, 1e-9), margen_max * LEV_MAX)
    lev = max(1, min(LEV_MAX, int(nocional / margen_max + 0.999)))
    perdida = nocional * stop_frac
    return (f"💼 Con {CAPITAL:.0f} USDT: usa {nocional / lev:.0f} USDT de margen con {lev}x "
            f"(posicion de {nocional:.0f} USDT). Si toca el stop perdes ~{perdida:.2f} USDT.")


def frescura(velas, tf, p, riesgo):
    """Aviso de que la senal se calculo al cerrar la vela: puede tener minutos de antiguedad."""
    try:
        edad = (time.time() * 1000 - (velas[-1]["t"] + TF_MS[tf])) / 60000
    except Exception:
        return []
    if not 0 <= edad <= 180:
        return []
    lo, hi = p - 0.25 * riesgo, p + 0.25 * riesgo
    return [f"⏱️ Senal de hace ~{int(edad)} min. Mira el precio antes de entrar: solo vale si sigue entre {fmt(lo)} y {fmt(hi)}.",
            "👉 Poné el stop apenas entres.", ""]


def armar(simbolo, tf, d, velas, cal, eventos, noticias, fng, score=None, diario=0, pen=()):
    """Mensaje facil de leer: que, cuanto arriesgas, cuanto podes ganar y que tan fuerte es la senal."""
    i = len(velas) - 1
    p, a = velas[i]["c"], cal["atr"][i]
    riesgo = ATR_STOP * a
    stop, obj = p - d * riesgo, p + d * RR * riesgo
    votos = cal["votos"][i]
    n_ok = sum(1 for x in votos if x == d)
    barra = "".join("✅" if x == d else "⬜" for x in votos)
    faltan = [NOMBRES_IND[k] for k, x in enumerate(votos) if x != d]
    fuerza = "🔥 muy fuerte" if n_ok == N_IND else "👍 fuerte" if n_ok >= N_IND - 1 else "🤏 media"
    base = simbolo.replace("USDT", "")
    pn, top = puntaje_noticias(noticias, simbolo)
    ntxt = "positivas 📈" if pn >= 2 else "negativas 📉" if pn <= -2 else "neutras"
    titulo = "🟢 POSIBLE COMPRA" if d == 1 else "🔴 POSIBLE VENTA (short)"
    L = [f"{titulo} · {base} · velas de {tf}", f"🕒 {datetime.now(AR).strftime('%d/%m %H:%M')} (hora Argentina)", "",
         f"{TIPO_OP.get(tf, ('', ''))[0]} · duracion tipica: {TIPO_OP.get(tf, ('', ''))[1]}", "",
         f"💵 Precio ahora: {fmt(p)}",
         f"🛑 Stop: {fmt(stop)} ({(stop / p - 1) * 100:+.1f}%). Si llega ahi, la idea fallo.",
         f"🎯 Objetivo: {fmt(obj)} ({(obj / p - 1) * 100:+.1f}%)",
         f"⚖️ Arriesgas {abs(stop / p - 1) * 100:.1f}% para ganar {abs(obj / p - 1) * 100:.1f}%", "",
         tamano_posicion(abs(stop / p - 1), 0.5 if pen else 1.0), "",
         *(["⚠️ OJO, mas riesgo: " + " y ".join({"4h": "va contra la tendencia de 4h", "btc": "va contra Bitcoin", "obj": "el objetivo rara vez se alcanzo en el historial reciente de esta moneda", "ext": "el precio ya se movio mucho en esta direccion (entrada tardia)"}[x] for x in pen) + ". Por eso la posicion sugerida es la mitad.", ""] if pen else []),
         *frescura(velas, tf, p, riesgo),
         f"📊 Fuerza de la senal: {fuerza} ({n_ok}/{N_IND})", barra]
    if score is not None:
        L.append(f"⭐ Calidad de la senal: {score}/100")
    if faltan:
        L.append("No coinciden: " + ", ".join(faltan))
    L += ["", f"📰 Noticias: {ntxt}"]
    if top:
        L.append(f"   “{top[:90]}”")
    if fng:
        L.append(f"🌡️ Animo del mercado: {FNG_ES.get(fng[1], fng[1])} ({fng[0]}/100)")
    L.append("📆 Tendencia diaria: " + {1: "alcista", -1: "bajista", 0: "mixta"}[diario] + (" ⚠️ va en contra" if diario == -d else " 👍 a favor" if diario == d else ""))
    if simbolo != "BTCUSDT":
        L.append("₿ Bitcoin (1h): " + {1: "alcista", -1: "bajista", 0: "mixto"}[BTC_ESTADO[0]]
                 + (" 👍 a favor" if BTC_ESTADO[0] == d else " ⚠️ en contra" if BTC_ESTADO[0] == -d else ""))
    _, ses_nombre, ap = sesion_mercado()
    L.append(f"🌍 Mercados: {ses_nombre}")
    if ap:
        L.append("⚠️ Recien abrio un mercado: puede haber movimientos bruscos.")
    if fng and ((d == -1 and fng[0] <= 15) or (d == 1 and fng[0] >= 85)):
        L.append("⚠️ Animo extremo del mercado: ojo con rebotes bruscos en contra.")
    prox = proximos(eventos, 12)
    if prox:
        e = prox[0]
        L.append(f"⚠️ Evento: {e['pais']} {e['titulo']} {e['t'].astimezone(AR).strftime('%d/%m %H:%M')}")
    else:
        L.append("✅ Sin eventos economicos importantes en las proximas 12 h")
    if d == -1:
        L.append("ℹ️ Vender en corto solo se puede en futuros (apalancado = mas riesgo).")
    L += ["", "Alerta tecnica, no es una recomendacion. Vos decidis cuanto arriesgar."]
    return "\n".join(L)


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


def resumen_escaneo(stats, cands, umbral, acc=None):
    """Texto corto para el celular: que reviso el bot y que tan cerca estuvo de avisar."""
    filas = stats["filas"]
    nom = {1: "alcista", -1: "bajista", 0: "mixta", None: "-"}
    L = ["🔎 Resumen del bot", f"🕒 {datetime.now(AR).strftime('%d/%m %H:%M')} (hora Argentina)", ""]
    if not filas:
        L.append("⚠️ No pude revisar ninguna moneda (sin datos de Binance).")
    else:
        L.append(f"✅ Revise {len(set(f[0] for f in filas))} monedas y {len(filas)} graficos.")
    L.append("₿ Bitcoin (1h): " + {1: "alcista", -1: "bajista", 0: "mixto"}.get(BTC_ESTADO[0], "mixto"))
    if BTC_IMPULSO[0]:
        L.append("⏸️ PAUSA: Bitcoin se esta moviendo muy rapido. Espero a que se calme.")
    L.append("🌍 Mercados: " + sesion_mercado()[1])
    L.append(f"🎯 Se exige calidad {umbral}/100 y {VOTOS_MIN} de {N_IND} indicadores.")
    L.append("")
    if cands:
        L.append("Senales detectadas, ordenadas por calidad:")
        for c in sorted(cands, key=lambda c: -c["score"])[:4]:
            L.append(f"• {c['sym'].replace('USDT', '')} {c['tf']} {'COMPRA' if c['d'] == 1 else 'VENTA'}: {c['score']}/100"
                     + (" ✅ enviada" if c["score"] >= umbral else " (no llego al minimo)"))
    else:
        L.append("Senales nuevas detectadas: ninguna.")
    if stats["bloqueos"]:
        L.append("Bloqueadas por filtros: " + ", ".join(f"{k} ({v})" for k, v in stats["bloqueos"].items()))
    if acc:
        L.append("")
        L.append(f"📈 Ultimas 24 h: {acc['det']} senales detectadas, {acc['env']} enviadas.")
        if acc["bloq"]:
            L.append("Frenadas por: " + ", ".join(f"{k} ({v})" for k, v in sorted(acc["bloq"].items(), key=lambda kv: -kv[1])))
        if acc["baja"]:
            L.append(f"Con calidad insuficiente: {acc['baja']} (mejor puntaje: {acc['mejor']}/100)")
    cerca = sorted(filas, key=lambda f: -max(f[2], f[3]))[:5]
    if cerca:
        L.append("")
        L.append("Mas cerca de avisar (indicadores a favor):")
        for sym, tf, lv, sv, ses in cerca:
            d = "COMPRA" if lv >= sv else "VENTA"
            L.append(f"• {sym.replace('USDT', '')} {tf}: {max(lv, sv)}/{N_IND} para {d} (tendencia 4h {nom.get(ses, '-')})")
    if stats["errores"]:
        L.append("")
        L.append(f"⚠️ Errores en {len(stats['errores'])} monedas, por ejemplo: {stats['errores'][0][:80]}")
    return "\n".join(L)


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


def escanear(vistos, detalle=False, max_edad_min=None, candidatos=None, stats=None):
    cacheado("simbolos", 86400, actualizar_simbolos)
    eventos =cacheado("calendario", 1800, cargar_calendario)
    noticias = cacheado("noticias", 600, cargar_noticias)
    fng = cacheado("fng", 3600, fear_greed)
    btc, imp = cacheado("btc1h", 600, tendencia_btc) or (0, 0)
    BTC_ESTADO[0], BTC_IMPULSO[0] = btc, imp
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
            diario = cacheado(f"1d_{s}", 3600, lambda s=s: tendencia_diaria(s)) or 0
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
                if stats is not None:
                    stats["filas"].append((s, tf, cal["longv"][i], cal["shortv"][i], ses))
                if detalle:
                    pn, top = puntaje_noticias(noticias, s)
                    sx = {1: "alcista", -1: "bajista", 0: "mixta", None: "-"}[ses]
                    print(f"{s:8} {tf:4} L{cal['longv'][i]}/{N_IND} S{cal['shortv'][i]}/{N_IND} 4h:{sx:8} RSI {cal['rsi'][i]:4.0f} "
                          f"ADX {cal['adx'][i]:3.0f} noticias {pn:+.1f}")
                for d, bloqueo, pen in evaluar(s, tf, velas, cal, ses, eventos, noticias, btc, imp):
                    if max_edad_min and time.time() * 1000 - (velas[-1]["t"] + TF_MS[tf]) > max_edad_min * 60000:
                        continue     # senal vieja (el script no corrio a tiempo): no avisa
                    clave =(s, tf, d, velas[-1]["t"])
                    if clave in vistos:
                        continue
                    vistos.add(clave)
                    hora = datetime.now().strftime("%H:%M:%S")
                    if bloqueo:
                        print(f"{hora} {s} {tf} {'LONG' if d == 1 else 'SHORT'} bloqueado: {bloqueo}")
                        if stats is not None:
                            m = bloqueo.split(" (")[0] if not bloqueo.startswith("evento") else "evento economico cerca"
                            stats["bloqueos"][m] = stats["bloqueos"].get(m, 0) + 1
                        continue
                    sc = puntaje_calidad(s, tf, d, velas, cal, noticias, fng=fng, diario=diario, pen=pen)
                    msg = armar(s, tf, d, velas, cal, eventos, noticias, fng, sc, diario, pen)
                    if candidatos is not None:
                        candidatos.append({"score": sc, "sym": s, "tf": tf, "d": d, "msg": msg, "t": velas[-1]["t"],
                                           "p": velas[-1]["c"], "riesgo": ATR_STOP * cal["atr"][-1], "pen": list(pen)})
                        continue
                    print("\a" + hora + "\n" + msg + "\n")
                    telegram(msg)
        except Exception as e:
            print(f"{s}: error ({e})")
            if stats is not None:
                stats["errores"].append(f"{s}: {e}")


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
    fake = [("ADAUSDT", "30m", 7, 1.5, 2.0, {}, {"n": 44, "win": 45.0, "exp": 0.04, "pf": 1.08, "tot": 2.0}),
            ("BTCUSDT", "15m", 8, 2.0, 1.5, {}, {"n": 30, "win": 30.0, "exp": -0.2, "pf": 0.7, "tot": -6.0})]
    t = texto_resumen(fake)
    assert "RESUMEN SIMPLE" in t and "VEREDICTO" in t and "ADA 30m" in t
    assert semaforo({"n": 40, "exp": 0.2, "pf": 1.5}) == "🟢" and semaforo({"n": 5, "exp": 0.3, "pf": 3}) == "⚪"
    # horarios de mercado (diciembre: Londres = UTC, Nueva York = UTC-5)
    assert sesion_mercado(datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc))[0] == 10     # miercoles, Londres+NY
    assert sesion_mercado(datetime(2026, 12, 5, 5, 0, tzinfo=timezone.utc))[0] == 0       # sabado
    assert sesion_mercado(datetime(2026, 12, 7, 14, 35, tzinfo=timezone.utc))[2] is True  # 5 min tras apertura NY
    assert sesion_mercado(datetime(2026, 12, 7, 8, 5, tzinfo=timezone.utc))[2] is True    # 5 min tras apertura Londres
    assert sesion_mercado(datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc))[2] is False
    sc_mejor = puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc))
    sc_finde = puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], datetime(2026, 12, 5, 5, 0, tzinfo=timezone.utc))
    assert 0 <= sc_finde < sc_mejor <= 100, (sc_finde, sc_mejor)
    assert objetivo_realista(sube, 1, 0.0001, 24) is True
    assert objetivo_realista(sube, 1, 1e9, 24) is False
    # limite por hora y pausa por moneda
    est = {}
    cc = [{"score": x, "sym": n, "tf": "15m", "d": 1, "msg": f"m{n}"} for x, n in ((90, "A"), (85, "B"), (80, "C"), (50, "D"))]
    t0 = 1_800_000_000.0
    env = procesar_candidatos(cc, est, t0)
    assert [c["sym"] for c in env] == ["A", "B", "C"], env
    assert procesar_candidatos([cc[2]], est, t0 + 600) == []                       # presupuesto de la hora agotado
    assert len(est.get("pruebas", [])) == 1, est      # D (calidad 50) salio como senal de prueba, no como alerta
    env2 = procesar_candidatos([dict(cc[0]), {"score": 88, "sym": "E", "tf": "30m", "d": -1, "msg": "mE"}], est, t0 + 3700)  # A en pausa, E sale
    assert [c["sym"] for c in env2] == ["E"], env2
    rs = resumen_escaneo({"filas": [("SOLUSDT", "30m", 6, 2, -1), ("ETHUSDT", "15m", 1, 7, 1)], "bloqueos": {"Bitcoin va en contra": 2},
                          "errores": ["XRPUSDT: boom"]}, [{"score": 60, "sym": "SOLUSDT", "tf": "30m", "d": 1}], 65,
                         {"det": 9, "env": 0, "baja": 3, "mejor": 62, "bloq": {"tendencia 4h en contra": 4}})
    assert "Ultimas 24 h" in rs and "mejor puntaje: 62" in rs
    assert "Resumen del bot" in rs and "SOL 30m" in rs and "Bitcoin va en contra" in rs and "XRPUSDT" in rs, rs
    assert puntaje_calidad("SOLUSDT", "30m", -1, baja, cb, [], datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc), (6, "Extreme Fear")) <= \
        puntaje_calidad("SOLUSDT", "30m", -1, baja, cb, [], datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc), (50, "Neutral"))
    vf = [dict(x, t=int(time.time() * 1000) // 900000 * 900000 - 900000 * (len(sube) - k)) for k, x in enumerate(sube)]
    assert "Senal de hace" in "\n".join(frescura(vf, "15m", 100.0, 1.0))
    assert puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], datetime(2026, 12, 2, 16, 0, tzinfo=timezone.utc), pen=("4h", "btc")) < sc_mejor
    mp = armar("SOLUSDT", "30m", 1, sube, cs, [], [], None, 70, 0, ("4h",))
    assert "mas riesgo" in mp and "tendencia de 4h" in mp
    # horario silencioso (23-08 Argentina), tramo volatil (10:30-13:00) y entrada tardia
    assert en_silencio(datetime(2026, 12, 8, 2, 0, tzinfo=timezone.utc)) and en_silencio(datetime(2026, 12, 8, 10, 59, tzinfo=timezone.utc))
    assert not en_silencio(datetime(2026, 12, 8, 11, 0, tzinfo=timezone.utc)) and not en_silencio(datetime(2026, 12, 8, 1, 59, tzinfo=timezone.utc))
    assert tramo_volatil(datetime(2026, 12, 8, 14, 0, tzinfo=timezone.utc)) and not tramo_volatil(datetime(2026, 12, 8, 16, 30, tzinfo=timezone.utc))
    assert not tramo_volatil(datetime(2026, 12, 12, 14, 0, tzinfo=timezone.utc))     # sabado
    fuera = datetime(2026, 12, 8, 19, 0, tzinfo=timezone.utc)      # 16:00 Argentina
    dentro = datetime(2026, 12, 8, 14, 0, tzinfo=timezone.utc)     # 11:00 Argentina
    assert puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], dentro) < puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], fuera)
    assert puntaje_calidad("SOLUSDT", "15m", 1, sube, cs, [], dentro) < puntaje_calidad("SOLUSDT", "30m", 1, sube, cs, [], dentro)
    assert puntaje_calidad("SOLUSDT", "30m", -1, baja, cb, [], fuera, pen=("ext",)) < puntaje_calidad("SOLUSDT", "30m", -1, baja, cb, [], fuera) - EXT_RESTA + 1
    caida = [{"t": i * 900000, "o": 100.0 - i, "h": 100.5 - i, "l": 99.5 - i, "c": 100.0 - i, "v": 1.0} for i in range(30)]
    assert exceso_movimiento(caida, [1.0] * 30, -1) > EXT_ATR and exceso_movimiento(caida, [1.0] * 30, 1) < 0
    assert "entrada tardia" in armar("SOLUSDT", "30m", -1, baja, cb, [], [], None, 70, 0, ("ext",))
    BTC_ESTADO[0] = -1
    assert "bajista ⚠️ en contra" in armar("SOLUSDT", "30m", 1, sube, cs, [], [], None, 70) and "bajista 👍 a favor" in armar("SOLUSDT", "30m", -1, baja, cb, [], [], None, 70)
    BTC_ESTADO[0] = 0
    msg = armar("SOLUSDT", "15m", 1, sube, cs, [], [], (9, "Extreme Fear"), 82)
    assert "POSIBLE COMPRA" in msg and "SOL" in msg and "Stop" in msg and "Objetivo" in msg and "miedo extremo" in msg
    msg2 = armar("ADAUSDT", "30m", -1, baja, cb, [], [], None)
    assert "POSIBLE VENTA" in msg2 and "futuros" in msg2
    print(msg)
    # --- registro de senales: entrada/stop/objetivo, seguimiento y balance en R ---
    est_h = {}
    cand_h = {"score": 80, "sym": "XUSDT", "tf": "4h", "d": -1, "msg": "m", "t": 1000, "p": 100.0, "riesgo": 3.0, "pen": []}
    registrar(est_h, cand_h, "real", 2000.0)
    registrar(est_h, dict(cand_h, d=1, sym="YUSDT", t=1000), "prueba", 2000.0)
    registrar(est_h, {"score": 1, "sym": "Z", "tf": "4h", "d": 1, "msg": "m"}, "real", 2000.0)   # sin precio: no se anota
    hh = est_h["hist_nuevas"]
    assert len(hh) == 2 and hh[0]["stop"] == 103.0 and hh[0]["obj"] == 94.0 and hh[1]["stop"] == 97.0 and hh[1]["obj"] == 106.0
    def v(t, h_, l_, c_): return {"t": t, "h": h_, "l": l_, "c": c_}
    hh[0] = seguir(hh[0], [v(1000, 200, 1, 100), v(15401000, 101, 93, 95)], 3000.0)   # la vela de la senal se ignora; la siguiente toca el objetivo
    assert hh[0]["res"] == "obj" and r_de(hh[0]) == RR and abs(hh[0]["mfe"] - 7.0) < 1e-9
    hh[1] = seguir(hh[1], [v(15401000, 101, 96, 99)], 3000.0)                           # toca el stop
    assert hh[1]["res"] == "stop" and r_de(hh[1]) == -1.0
    a_ = registrar(est_h, cand_h, "real", 2000.0) or est_h["hist_nuevas"][-1]
    a_ = seguir(a_, [v(15401000, 100.5, 97.5, 98.5)], 3000.0)                            # sigue abierta, va ganando
    assert a_["res"] is None and abs(r_de(a_) - 0.5) < 1e-9
    ambos = registrar(est_h, cand_h, "real", 2000.0) or est_h["hist_nuevas"][-1]
    ambos = seguir(ambos, [v(15401000, 104, 90, 98)], 3000.0)                            # stop y objetivo en la misma vela: cuenta stop
    assert ambos["res"] == "stop"
    viejo = registrar(est_h, cand_h, "real", 2000.0) or est_h["hist_nuevas"][-1]
    viejo = seguir(viejo, [], 2000.0 + 4 * 86400)
    assert viejo["res"] == "vencida"
    abiertas = [dict(h, res=None, fin=None) for h in est_h["hist_nuevas"][:1]]
    act = actualizar_historial(abiertas, 3000.0, traer=lambda s_, tf_, t0_: [v(t0_, 100.5, 93.0, 94.0)])
    assert act[0]["res"] == "obj"
    txt_h = texto_registro(est_h["hist_nuevas"], 3000.0)
    assert "Reales" in txt_h and "De prueba" in txt_h and "objetivo" in txt_h and "R" in txt_h
    assert "Todavia no hay" in texto_registro([], 3000.0)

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


def cargar_estado():
    try:
        with open(ESTADO_ARCHIVO) as fh:
            datos = json.load(fh)
    except Exception:
        datos = {}
    if isinstance(datos, list):          # formato viejo
        datos = {"vistos": datos}
    vistos = set()
    for k in datos.get("vistos", []):
        try:
            p = k.split("|")
            vistos.add((p[0], p[1], int(p[2]), int(p[3])))
        except Exception:
            pass
    return vistos, datos


def guardar_estado(vistos, est):
    corte = (time.time() - 3 * 86400) * 1000
    est["vistos"] = sorted(f"{s}|{tf}|{d}|{t}" for s, tf, d, t in vistos if t > corte)
    with open(ESTADO_ARCHIVO, "w") as fh:
        json.dump(est, fh)


def ciclo():
    """Una sola pasada (para correr cada 15 min en la nube). Recuerda lo avisado en estado.json."""
    vistos, est = cargar_estado()
    cands = []
    stats = {"filas": [], "bloqueos": {}, "errores": []}
    escanear(vistos, max_edad_min=VENTANA_MIN, candidatos=cands, stats=stats)
    ahora = time.time()
    finde = datetime.now(timezone.utc).weekday() >= 5
    umbral = MIN_CALIDAD_FINDE if finde else MIN_CALIDAD
    manual = os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
    silencio = en_silencio() and not manual
    elegidas = [] if silencio else procesar_candidatos(cands, est)   # de noche mira y anota, pero no avisa
    # acumulado de 24 horas para el resumen
    acc = est.get("acc") or {}
    if not acc or ahora - acc.get("desde", 0) > 86400:
        acc = {"desde": ahora, "det": 0, "env": 0, "baja": 0, "mejor": 0, "bloq": {}}
    acc["det"] += len(cands) + sum(stats["bloqueos"].values())
    acc["env"] += len(elegidas)
    acc["baja"] += sum(1 for c in cands if c["score"] < umbral)
    acc["mejor"] = max([acc["mejor"]] + [c["score"] for c in cands if c["score"] < umbral])
    for k, v in stats["bloqueos"].items():
        acc["bloq"][k] = acc["bloq"].get(k, 0) + v
    est["acc"] = acc
    hist = cargar_historial() + est.pop("hist_nuevas", [])
    actualizar_historial(hist, ahora)
    guardar_historial(hist, ahora)
    hoy = datetime.now(AR).strftime("%Y-%m-%d")
    diario = hora_ar() >= SILENCIO_HASTA and est.get("dia_resumen") != hoy   # primer resumen del dia, ya despierto
    if manual or diario:
        telegram(resumen_escaneo(stats, cands, umbral, acc) + "\n\n" + texto_registro(hist, ahora))
        if diario:
            est["dia_resumen"] = hoy
        est["ult_resumen"] = ahora
    guardar_estado(vistos, est)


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
        est = {}
        while True:
            cands = []
            escanear(vistos, candidatos=cands)
            procesar_candidatos(cands, est)
            time.sleep(CADA_SEGUNDOS)
