# A check (mpmath, not a proof) of the theorems "Zeros in a sector" and "An off-line zero is seen at a finite degree"
# of Appendix L on test polynomials F(X) = (1 + X/x0)(1 + X/conj(x0)) prod_{j=1}^{12} (1 + X/j^2), which have positive
# coefficients and one pair of non-real zeros -x0, -conj(x0).  For each test it prints
#   d_sector = the largest d with d (Im x0)^2 <= |x0|^2  (every Jensen polynomial of degree <= d_sector is real-rooted),
#   d_first  = the first degree d at which J^{d,0} has a non-real zero (computed),
#   D_rouche = R^2 F''(R) / (2 m) for the circle |X + x0| = rho, rho = |Im x0|/2  (J^{d,0} has a non-real zero for d > D_rouche),
# and verifies d_sector < d_first <= D_rouche + 1 and that J^{d,0} has a non-real zero for a sample of d > D_rouche.
# Usage: python3 converse_check.py
from mpmath import mp, mpf, mpc, polyroots, factorial, binomial, cos, sin, pi, exp, floor, polyval, fabs
mp.dps = 40
def coeffs(x0):                      # Taylor coefficients c_k of F, F = sum c_k X^k, gamma_k = k! c_k
    p = [mpf(1)]
    def mul(p, q):
        r = [mpf(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q): r[i + j] += a * b
        return r
    p = mul(p, [mpf(1), 2 * x0.real / abs(x0) ** 2, 1 / abs(x0) ** 2])
    for j in range(1, 13): p = mul(p, [mpf(1), mpf(1) / j ** 2])
    return p
def jensen_nonreal(c, d):            # does J^{d,0}(X/d) = sum_k c_k prod_{j<k}(1 - j/d) X^k have a non-real zero?
    co = []; f = mpf(1)
    for k in range(len(c)):
        if k > d: break
        co.append(c[k] * f); f *= (1 - mpf(k) / d)
    rts = polyroots(co[::-1], maxsteps=300, extraprec=300)
    return max(abs(z.imag) / abs(z) for z in rts) > mpf(10) ** (-15)
for (mod, deg) in [(30, 20), (30, 12), (80, 8), (150, 5)]:
    th = deg * pi / 180; x0 = mpc(mod * cos(th), mod * sin(th)); c = coeffs(x0); assert min(c) > 0
    d_sector = int(floor(abs(x0) ** 2 / x0.imag ** 2))
    d_first = next(d for d in range(1, 20000) if jensen_nonreal(c, d))
    rho = x0.imag / 2; R = abs(x0) + rho
    F = lambda X: polyval(c[::-1], X)
    m = min(abs(F(-x0 + rho * exp(2j * pi * mpf(i) / 2000))) for i in range(2000))
    F2 = sum(k * (k - 1) * c[k] * R ** (k - 2) for k in range(2, len(c)))
    D = R ** 2 * F2 / (2 * m)
    assert d_sector < d_first <= D + 1
    sample = [int(floor(D)) + 1 + i * max(1, int(D) // 7) for i in range(8)]
    assert all(jensen_nonreal(c, d) for d in sample)
    print("x0 = %d e^{%d i deg}: d_sector = %d < d_first = %d <= D_rouche = %.4g; J^{d,0} has a non-real zero at d = %s"
          % (mod, deg, d_sector, d_first, float(D), sample))
