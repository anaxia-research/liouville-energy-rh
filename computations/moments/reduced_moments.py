"""Check (ball arithmetic for the moments, python-flint) of the Turan inequalities for the reduced seams:
m (r+2m+1)(r+2m+2) mu_{r+2m}^2 > (m+1)(r+2m-1)(r+2m) mu_{r+2m-2} mu_{r+2m+2},  mu_k = 2 int_0^infty v^k Phi(v) dv,
for 37a1 (r = 1), 389a1 (r = 2), 5077a1 (r = 3) and m = 1..8.  The inequalities are proved for every m in the paper."""
from flint import arb, acb, ctx
import reduced_certificate as rc
ctx.prec = 110
for name, N, r, UM, U in rc.CURVES:
    K = rc.Kernel(name, N)
    mu = {}
    for k in range(r, r + 19, 2):
        I = acb.integral(lambda v, _: v ** k * K.phi_c(v), 0, 5)
        mu[k] = 2 * I.real + arb(0, 1e-90)
    qs = []
    for m in range(1, 9):
        k = r + 2 * m
        q = (m * (k + 1) * (k + 2) * mu[k] ** 2) / ((m + 1) * (k - 1) * k * mu[k - 2] * mu[k + 2])
        assert mu[k].lower() > 0 and q.lower() > 1
        qs.append(q.str(8, radius=False))
    print("%s (r = %d): mu_r = %s;  quotients for m = 1..8: %s" % (name, r, mu[r].str(15, radius=False), ", ".join(qs)))
