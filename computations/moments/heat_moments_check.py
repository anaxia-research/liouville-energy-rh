"""A check (mpmath, not a proof) of two theorems of Appendix L for 37a1, 389a1, 5077a1.
(1) Turan inequalities at heat times: with mu_k(t) = int u^k e^{t u^2} Phi(u) du and k = 2m (w = +1) or 2m+1 (w = -1),
    the quotient (k+1) mu_k^2 / ((k-1) mu_{k-2} mu_{k+2}) is >= 1 whenever mu_{k-2} mu_{k+2} > 0   (m = 1..8).
(2) Degrees up to T^2 at t = 0: the Jensen polynomials J^{d,n}, 2 <= d <= 12, 0 <= n <= 8, of the reduced sequence
    m! mu_{r+2m} / (r+2m)! have only real zeros (computed zeros, imaginary parts below 1e-25 of the modulus).
Usage: python3 heat_moments_check.py"""
import ast
from mpmath import mp, mpf, exp, pi, sqrt, polyroots, binomial, factorial
from mpmath.calculus.quadrature import GaussLegendre
mp.dps = 50
CUR = [("37a1", 37, 1, -1, [mpf(-1)/2, mpf(-1)/4, 0, mpf(1)/4, mpf(1)/2]), ("389a1", 389, 2, 1, [mpf(-1)/2, mpf(-1)/4, 0, mpf(1)/4, mpf(1)/2]),
       ("5077a1", 5077, 3, -1, [0, mpf(1)/4, mpf(1)/2])]
for name, N, r, w, ts in CUR:
    a = ast.literal_eval(open("an_%s.txt" % name).read().strip()); c1 = 2 * pi / sqrt(N)
    def Phi(u):
        x = exp(2 * u); s = mpf(0)
        for n, an in enumerate(a, 1):
            e = c1 * n * x
            if e > 160: break
            s += an * exp(-e)
        return 2 * x * s
    U = {37: mpf(26)/10, 389: mpf(32)/10, 5077: mpf(38)/10}[N]
    xs, ws = [], []                                    # composite Gauss-Legendre rule on 26 panels
    nodes = GaussLegendre(mp).calc_nodes(5, mp.prec)
    for i in range(26):
        lo, hi = U * i / 26, U * (i + 1) / 26
        for x, wt in nodes:
            xs.append((lo + hi) / 2 + (hi - lo) / 2 * x); ws.append(wt * (hi - lo) / 2)
    ph = [Phi(x) for x in xs]
    def mu(k, t): return 2 * sum(wt * x ** k * exp(t * x * x) * p for x, wt, p in zip(xs, ws, ph))
    e0 = 0 if w == 1 else 1; worst = None; triv = 0
    for t in ts:
        m_ = [mu(2 * m + e0, t) for m in range(0, 10)]
        for m in range(1, 9):
            k = 2 * m + e0; den = (k - 1) * m_[m - 1] * m_[m + 1]
            if den <= 0: triv += 1; continue
            q = (k + 1) * m_[m] ** 2 / den; assert q >= 1, (name, t, m, q)
            worst = q if worst is None else min(worst, q)
    print("%s: Turan quotients at t in %s: smallest %.6f; %d cases with mu_{k-2} mu_{k+2} <= 0 (inequality clear)" % (name, [float(t) for t in ts], float(worst), triv))
    g = [factorial(m) * mu(r + 2 * m, 0) / factorial(r + 2 * m) for m in range(0, 21)]
    cnt = 0; worst = mpf(0)
    for d in range(2, 13):
        for n in range(0, 9):
            co = [binomial(d, j) * g[n + j] for j in range(d, -1, -1)]
            rts = polyroots(co, maxsteps=400, extraprec=400)
            rel = max(abs(z.imag) / abs(z) for z in rts); assert rel < mpf(10) ** (-25), (name, d, n, rel)
            worst = max(worst, rel); cnt += 1
    print("   t = 0, reduced sequence: %d Jensen polynomials (2 <= d <= 12, 0 <= n <= 8) with all computed zeros real (largest |Im z|/|z| = %.1e)" % (cnt, float(worst)))
