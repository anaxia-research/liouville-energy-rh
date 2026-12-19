"""Certificate, in ball arithmetic (python-flint / Arb), for the lemma "The kernel of 11a1, third order".

With g = log Phi (Phi the seam kernel of 11a1), s = u^2 and lambda(s) = -(d/ds) log Phi(sqrt s):

    lambda = -g'/(2u),   lambda' = -psi/(4u^3),  psi = u g'' - g',   lambda'' = chi/(8u^5),  chi = 3 psi - u^2 g'''.

Claim, for 0 < u <= 2 and every t in [TMIN, TMAX] = [-1/4, 1/2]:
    (C2)  lambda'' > 0,
    (C3)  (lambda - t) lambda'' < lambda'^2,
    (C4)  2a < lambda - t  and  a < (lambda - t)(1 - 2a/(lambda - t))^3,   a = lambda'/(lambda - t).
(C3) is tested at t = TMIN and (C4) at t = TMAX, which are the worst cases.  For u >= 2 the claim is proved in the paper.

On 0 < u <= 0.1 the three quantities are enclosed by mean values:  lambda in -(1/2) hull(g''),
lambda' in -(1/12) hull(g''''),  lambda'' in -(1/120) hull(g^(6)),  hulls over [0, u].
On 0.1 <= u <= 2 they are evaluated on balls, bisected until the tests pass.  On a ball with midpoint m and radius r,
g^(k) is enclosed by g^(k)(m) + [-r, r] sup|g^(k+1)|.
Series: g^(k+1)(u) = -(pi/3)(D_k(y) + D_k(11y)) (+2 for k = 0),  y = e^{2u}/sqrt 11,
D_k(y) = 2^k (y - 24 sum_n sigma(n) pi_k(2 pi n y)/(2 pi n) e^{-2 pi n y}),  pi_0 = x,  pi_{k+1} = x (pi_k' - pi_k).
Terms with 2 pi n y > 160 or n > 100 are below 10^-50 in total and enter as an error ball.
Usage: python3 cubic_certificate.py
"""
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 120
TMIN, TMAX = Fr(-1, 4), Fr(1, 2)
NT = 100
SIG = [0] + [sum(d for d in range(1, n + 1) if n % d == 0) for n in range(1, NT + 1)]
POL = [[0, 1]]
for k in range(6):
    p = POL[-1]; dp = [i * p[i] for i in range(1, len(p))] + [0]
    POL.append([0] + [dp[i] - p[i] for i in range(len(p))])
ERR = arb(0, 1e-48)
SQ11 = arb(11).sqrt(); TWOPI = 2 * arb.pi()
def D(y, k):
    tot = y
    for n in range(1, NT + 1):
        c = TWOPI * n; x = c * y
        if x.lower() > 160: break
        pv = arb(0)
        for cf in reversed(POL[k]): pv = pv * x + cf
        tot -= 24 * SIG[n] * pv / c * (-x).exp()
    return (2 ** k) * tot
def gder(u, k):                                    # g^(k)(u), 1 <= k <= 6
    y = (2 * u).exp() / SQ11
    v = -(arb.pi() / 3) * (D(y, k - 1) + D(11 * y, k - 1)) + ERR
    return v + 2 if k == 1 else v
def gmv(u, k):                                     # mean-value enclosure of g^(k) on the ball u
    m = arb(u.mid()); r = arb(u.rad())
    return gder(m, k) + arb(0, 1) * r * abs(gder(u, k + 1)).upper()
def A(fr): return arb(fr.numerator) / arb(fr.denominator)
def tests(lam, l1, l2):
    if not (l2.lower() > 0): return False
    if not (((lam - A(TMIN)) * l2 - l1 * l1).upper() < 0): return False
    lt = lam - A(TMAX)
    if not (lt.lower() > 0): return False
    a = l1 / lt; r = 1 - 2 * a / lt
    return (r.lower() > 0) and ((a - lt * r ** 3).upper() < 0)
def hull_part():
    lo = {2: None, 4: None, 6: None}; hi = {2: None, 4: None, 6: None}; worst = 0.0
    for i in range(50):                                         # pieces [i/500, (i+1)/500] of [0, 0.1]
        u = arb(2 * i + 1) / 1000 + arb(0, 0.001 * (1 + 1e-9))
        for k in (2, 4, 6):
            v = gmv(u, k)
            lo[k] = v.lower() if lo[k] is None else min(lo[k], v.lower(), key=float)
            hi[k] = v.upper() if hi[k] is None else max(hi[k], v.upper(), key=float)
        H = {k: arb(lo[k]).union(arb(hi[k])) for k in (2, 4, 6)}
        lam, l1, l2 = -H[2] / 2, -H[4] / 12, -H[6] / 120
        assert tests(lam, l1, l2), "hull part fails at piece %d" % i
        worst = max(worst, float((((lam - A(TMIN)) * l2) / (l1 * l1)).upper()))
    return worst
def direct(lo, hi, depth=0):
    u = (arb(lo.numerator) / lo.denominator).union(arb(hi.numerator) / hi.denominator)
    g1, g2, g3 = gmv(u, 1), gmv(u, 2), gmv(u, 3)
    psi = u * g2 - g1; chi = 3 * psi - u * u * g3
    lam, l1, l2 = -g1 / (2 * u), -psi / (4 * u ** 3), chi / (8 * u ** 5)
    if tests(lam, l1, l2): return 1, float((((lam - A(TMIN)) * l2) / (l1 * l1)).upper())
    assert depth < 40, "not certified near u = %s" % float(lo)
    mid = (lo + hi) / 2
    n1, w1 = direct(lo, mid, depth + 1); n2, w2 = direct(mid, hi, depth + 1)
    return n1 + n2, max(w1, w2)
if __name__ == "__main__":
    w0 = hull_part()
    print("0 < u <= 0.1: (C2), (C3), (C4) certified on 50 pieces by mean values; largest bound for (lambda - TMIN) lambda''/lambda'^2: %.4f" % w0)
    n = 0; w = 0.0
    for j in range(19):                                          # [0.1, 2] in 19 blocks of length 0.1
        nj, wj = direct(Fr(1 + j, 10), Fr(2 + j, 10)); n += nj; w = max(w, wj)
    print("0.1 <= u <= 2: (C2), (C3), (C4) certified on %d balls (bisected until each test passes)" % n)
    u = arb(2); y = (2 * u).exp() / SQ11; P = TWOPI * y
    print("at u = 2: P = 2 pi y =", P.str(10), "  17 P^3 e^-P =", (17 * P ** 3 * (-P).exp()).str(5))
    print("RESULT: CERTIFIED for t in [%s, %s]" % (TMIN, TMAX))
