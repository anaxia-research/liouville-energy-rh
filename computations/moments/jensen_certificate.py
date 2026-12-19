"""Certified finite table for the Jensen polynomials of the seam of 11a1 (python-flint / Arb).

  mu_{2m} = 2 int_0^infty u^{2m} Phi(u) du,  Phi(u) = 2 x f(i x/sqrt 11),  x = e^{2u},  f = eta(tau)^2 eta(11 tau)^2,
  gamma_m = m! mu_{2m} / (2m)!,     H_{E,0}(z) = sum_m gamma_m (-z^2)^m / m!,
  J^{d,n}(X) = sum_{j=0}^{d} binom(d,j) gamma_{n+j} X^j.

The integrals are computed rigorously on [0, 4].  For u >= 4: u^{2m} <= x^m and |Phi(u)| <= C x e^{-a x} with
a = 2 pi/sqrt 11 > 1.89, C = 4 (1 - e^{-a})^{-2} < 6, so the part u > 4 is at most
(C/2) x0^m e^{-a x0}/(a - m/x0) with x0 = e^8 > 2980, which is below 10^-2000 for m <= 100; it enters as 10^-200.  A polynomial of degree d is certified hyperbolic by d sign
changes at d + 1 points, evaluated on balls.  Also prints the Turan quotients (2m+1) mu_{2m}^2/((2m-1) mu_{2m-2} mu_{2m+2}).
Usage: python3 jensen_certificate.py [DMAX NMAX]
"""
import sys
from math import comb
from flint import acb, arb, ctx
import mpmath as mp
ctx.prec = 400; mp.mp.dps = 60
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 40
MMAX = DMAX + NMAX + 1
assert MMAX <= 100
SQ = arb(11).sqrt()
def Phi(u):
    x = (2 * u).exp(); tau = acb(0, 1) * x / SQ
    return 2 * x * tau.modular_eta() ** 2 * (11 * tau).modular_eta() ** 2
mu = []
for m in range(MMAX + 1):
    I = acb.integral(lambda u, _: u ** (2 * m) * Phi(u), 0, 4)
    assert I.imag.contains(0)
    mu.append(2 * (I.real + arb(0, 1e-200)))
fact = [arb(1)]
for k in range(1, 2 * MMAX + 2): fact.append(fact[-1] * k)
gam = [fact[m] * mu[m] / fact[2 * m] for m in range(MMAX + 1)]
print("mu_0 = Lambda(1, 11a1) =", mu[0].str(25))
tq = [(2 * m + 1) * mu[m] ** 2 / ((2 * m - 1) * mu[m - 1] * mu[m + 1]) for m in range(1, MMAX)]
assert all(q.lower() > 1 for q in tq)
print("Turan quotients for m = 1..%d all > 1; first %s, last %s" % (MMAX - 1, tq[0].str(10), tq[-1].str(10)))
bad = []
for d in range(2, DMAX + 1):
    for n in range(0, NMAX + 1):
        cf = [arb(comb(d, j)) * gam[n + j] for j in range(d + 1)]
        scale = cf[0]
        cm = [mp.mpf((c / scale).mid().str(50, radius=False)) for c in cf]
        roots = mp.polyroots(cm[::-1], maxsteps=500, extraprec=400)
        if any(abs(mp.im(r)) > 1e-20 * (1 + abs(r)) for r in roots): bad.append((d, n, "non-real numerical root")); continue
        rs = sorted(mp.re(r) for r in roots)
        pts = [rs[0] * 2] + [(rs[i] + rs[i + 1]) / 2 for i in range(d - 1)] + [rs[-1] / 2]
        signs = []
        for p in pts:
            pb = arb(mp.nstr(p, 40)); v = arb(0)
            for c in reversed(cf): v = v * pb + c / scale
            signs.append(1 if v.lower() > 0 else (-1 if v.upper() < 0 else 0))
        if 0 in signs or any(signs[i] == signs[i + 1] for i in range(d)): bad.append((d, n, "signs not certified"))
print("Jensen polynomials J^{d,n}, 2 <= d <= %d, 0 <= n <= %d: %d polynomials, %d certified hyperbolic" % (DMAX, NMAX, (DMAX - 1) * (NMAX + 1), (DMAX - 1) * (NMAX + 1) - len(bad)))
print("exceptions:", bad if bad else "none")
print("RESULT:", "CERTIFIED" if not bad else "NOT ALL CERTIFIED")
