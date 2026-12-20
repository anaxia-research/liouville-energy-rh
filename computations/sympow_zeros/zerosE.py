"""Zeros of L(s, E) on the critical line up to height T, in ball arithmetic (any E/Q).

E_0: y^2 = x^3 - x, conductor N = 32, root number +1, rank 0.  Method of Lemma XA:lem:rot and
Proposition XA:prop:zeros-ball of the paper (Lemma rot uses only w_E = 1 and |a_n| <= 2n):
  hat H(z) = e^{zv} H_{E,0}(z),  H_{E,0}(z) = Lambda(1 + iz/2, E),  v = pi/4 - delta/2,
  A(z) = h sum_{|j|<=J} G_j e^{i z j h},  G_j = Phi(jh + iv),
  |hat H(z) - A(z)| <= tau(c_delta) + 2M/(e^{2 pi d/h} - 1)           (Lemma rot (iii), t = 0),
  Taylor model of A about z_c, remainder S(z_c) (rU)^K/K! (K+1)/(K+1-rU) (Lemma rot (iv)).
Node values: Phi(u+iv) = 2x sum a_n e^{n L}, L = -2 pi x/sqrt N, each e^{nL} = e^{BmL} e^{rL}
(baby-step giant-step: no long chains of multiplications, so ball radii stay small).
Taylor coefficients at z_m = 2 pi m/(Nf h): inverse DFTs of G_j (ijh)^k/k!.
1. Sign changes of hat H on (0, 2T].
2. 2N(T) + n_0 = (2/pi)(theta(T) + arg L(1+iT)), arg L by continuous variation along
   s: 3+iT -> 1+iT (z: 2T-4i -> 2T) with ball enclosures on pieces.
Usage: python3 zerosE.py a1,a2,a3,a4,a6 T prec pts_per_interval
Root number w = +-1: G_{-j} = w conj(G_j); the sign test uses Re A (w = 1) or Im A (w = -1).
"""
import sys, math, time, json
from flint import arb, acb, acb_poly, ctx
import cypari2

pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
COEF = [int(c) for c in sys.argv[1].split(',')]
T = float(sys.argv[2]) if len(sys.argv) > 2 else 100.5
ctx.prec = int(sys.argv[3]) if len(sys.argv) > 3 else 256
PTS = int(sys.argv[4]) if len(sys.argv) > 4 else 160
E = pari.ellinit(COEF)
N = int(pari.ellglobalred(E)[0])
W = int(pari.ellrootno(E))
X = 2 * T
D0 = min(200.0, X)
delta = arb(D0) / arb(X)
v = arb.pi() / 4 - delta / 2
h = arb(1) / arb(X)
sqN = arb(N).sqrt()
cof = lambda dl: 2 * arb.pi() * dl.sin() / sqN
c_d = cof(delta); c_d2 = cof(delta / 2)
U0 = 0.5 * math.log(200.0 / float(c_d.mid())) + 0.01
J = int(math.ceil(U0 * X)); U = arb(J) * h
Y = (2 * U).exp()
LT = 175.0   # terms until |q|^M < e^{-LT}
t0 = time.time()

Mmax = int(LT / float(c_d.mid())) + 50
an = [int(a) for a in pari.ellan(E, Mmax)]

def tailsum(qabs, M):
    return 2 * qabs ** (M + 1) * ((M + 1) - M * qabs) / (1 - qabs) ** 2

def Phi(u):
    x = (2 * u).exp()
    Lq = -2 * arb.pi() * x / sqN
    qa = arb(Lq.real.exp().upper())
    assert qa < 1
    lq = -float(Lq.real.mid())
    M = min(len(an), int(LT / lq) + 5)
    B = int(math.isqrt(M)) + 1
    e1 = [(Lq * r_).exp() for r_ in range(B)]
    s = acb(0)
    m = 0
    while m * B <= M:
        e2 = (Lq * (B * m)).exp()
        inner = acb(0)
        base = B * m
        for rr in range(B):
            n = base + rr
            if n == 0:
                continue
            if n > M:
                break
            a = an[n - 1]
            if a:
                inner += a * e1[rr]
        s += e2 * inner
        m += 1
    val = 2 * x * s
    tb = 2 * abs(x).upper() * tailsum(qa, M).upper()
    return val + acb(arb(0, tb), arb(0, tb))

G = [None] * (J + 1)
for j in range(J + 1):
    G[j] = Phi(acb(arb(j) * h, v))
maxrad = max(float(g.rad()) for g in G)
t1 = time.time()

def tau(c, a):
    cp = c - (a + 2) * U / Y
    assert cp > 0
    return 4 * (-cp * Y).exp() / (cp * Y * (1 - (-c * Y).exp()) ** 2)
def err_iii(a, Xr):
    d = delta / 4
    M = (Xr * d).exp() * (8 * U * max(arb(1), ((arb(a) - 2) * U).exp()) / c_d2 ** 2 + tau(c_d2, a))
    return tau(c_d, a) + 2 * M / ((2 * arb.pi() * d / h).exp() - 1)
ERR_REAL = err_iii(0, arb(X + 2))
ERR_SEG = err_iii(4, arb(X + 2))

absG = abs(G[0]) + 2 * sum((abs(g) for g in G[1:]), arb(0))

# ---- 1. real line: DFT Taylor models
Nf = 1
while Nf < 2 * J + 1:
    Nf *= 2
while 2 * math.pi * X / Nf > 0.8:
    Nf *= 2
spacing = 2 * arb.pi() / (arb(Nf) * h)
r = spacing / 2 + arb("1e-12")
rU = r * U
K = 6
while True:
    rem_rel = rU ** K / arb.fac_ui(K) * (K + 1) / (K + 1 - rU)
    if rem_rel * h * absG < arb("1e-90"):
        break
    K += 2
REM = rem_rel * h * absG
coeff = []
nkeep = int(math.floor(float((arb(X) / spacing).mid()))) + 3
for k in range(K):
    seq = [acb(0)] * Nf
    fk = arb.fac_ui(k)
    for j in range(-J, J + 1):
        g = G[j] if j >= 0 else W * G[-j].conjugate()
        seq[j % Nf] = g * (acb(0, arb(j) * h) ** k) / fk
    w = acb.dft(seq, inverse=True)
    coeff.append(w[:nkeep])
    del w, seq
t2 = time.time()
nmax = int(math.floor(float((arb(X) / spacing).mid()))) + 1
signs = []
minrat = None
E_tot = arb((REM + ERR_REAL).upper())
scale = arb(Nf) * h
for m in range(0, nmax + 1):
    P = acb_poly([coeff[k][m] * scale for k in range(K)])
    zc = float((spacing * m).mid())
    for i in range(PTS):
        wv = -float((spacing / 2).mid()) + float(spacing.mid()) * i / PTS
        z = zc + wv
        if z <= 0 or z > X:
            continue
        pv = P(acb(wv))
        val = pv.real if W == 1 else pv.imag
        if val - E_tot > 0:
            s = 1
        elif val + E_tot < 0:
            s = -1
        else:
            raise RuntimeError("sign not determined at z=%r: %s +- %s" % (z, val, E_tot))
        rat = abs(val) / E_tot
        minrat = rat if (minrat is None or rat < minrat) else minrat
        signs.append((z, s))
signs.sort()
nchg = sum(1 for i in range(1, len(signs)) if signs[i][1] != signs[i - 1][1])
t3 = time.time()

# ---- 2. the count along z = X - i y, y: 4 -> 0
def taylor_direct(zc, K2):
    izh = acb(0, 1) * zc * h
    mu = [acb(0)] * K2
    S = arb(0)
    for j in range(-J, J + 1):
        g = G[j] if j >= 0 else W * G[-j].conjugate()
        c = g * (izh * j).exp()
        S += abs(c)
        jh = acb(0, arb(j) * h)
        t = c
        for k in range(K2):
            mu[k] += t
            t = t * jh / (k + 1)
    return acb_poly([m_ * h for m_ in mu]), h * S
K2 = 40
rs = arb("0.13")
NC = 16
total = arb(0)
first = None
for k in range(NC - 1, -1, -1):
    yc = 0.125 + 0.25 * k
    P, S = taylor_direct(acb(X, -yc), K2)
    rUs = rs * U
    rem = S * rUs ** K2 / arb.fac_ui(K2) * (K2 + 1) / (K2 + 1 - rUs)
    e = arb((rem + ERR_SEG).upper())
    eb = acb(arb(0, e), arb(0, e))
    npc = 50
    for i in range(npc):
        ya = yc + 0.125 - 0.25 * i / npc
        yb = yc + 0.125 - 0.25 * (i + 1) / npc
        wa = acb(0, -(ya - yc)); wb = acb(0, -(yb - yc))
        wball = acb(arb(0, 1e-30), arb(-((ya + yb) / 2 - yc), (ya - yb) / 2))
        va = P(wa) + eb; vb = P(wb) + eb; vball = P(wball) + eb
        if first is None:
            first = va
        if not ((vball / va).real > 0):
            raise RuntimeError("piece not certified at y=%r" % ya)
        total += (vb / va).arg()
s3 = acb(3, T); s1 = acb(1, T)
Lam3 = first * (-(acb(X, -4)) * v).exp()
L3 = Lam3 / ((sqN / (2 * arb.pi())) ** s3 * s3.gamma())
argL3 = L3.arg()
dargL = total - 4 * v - (s1.lgamma().imag - s3.lgamma().imag)
theta = arb(T) * (sqN / (2 * arb.pi())).log() + s1.lgamma().imag
m_ball = (theta + argL3 + dargL) / arb.pi()
t4 = time.time()
print(json.dumps(dict(curve=COEF, N=N, w=W, T=T, prec=ctx.prec, D0=D0, J=J, U=str(U.mid()), terms=Mmax, max_node_radius=maxrad,
    Nf=Nf, K=K, PTS=PTS, points=len(signs), sign_changes=nchg, count=str(m_ball),
    min_ratio=str(minrat), err_real=str(arb(ERR_REAL.upper())), rem=str(arb(REM.upper())),
    err_seg=str(arb(ERR_SEG.upper())), argL1T=str(argL3 + dargL), ReL3=str(L3.real),
    times=[round(t1 - t0, 1), round(t2 - t1, 1), round(t3 - t2, 1), round(t4 - t3, 1)])), flush=True)
