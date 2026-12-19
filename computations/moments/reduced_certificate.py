"""Certificate, in ball arithmetic (python-flint / Arb), for the lemma "The reduced kernels" of Appendix L.

Curve E of conductor N and rank r (37a1: 1, 389a1: 2, 5077a1: 3), kernel Phi(u) = 2x sum_n a_n e^{-c_n x}, x = e^{2u},
c_n = 2 pi n / sqrt N.  Phi_0 = Phi, Phi_j(u) = int_u^infty Phi_{j-1} (j >= 1), Phi_{-k} = (-1)^k Phi^{(k)}.
The reduced kernel is Phi_r on u >= 0.  With p_j = Phi_{r-j}/Phi_r and g = log Phi_r:
    g4 = g'''' = p_4 - 4 p_1 p_3 - 3 p_2^2 + 12 p_1^2 p_2 - 6 p_1^4,
    Q  = u (Phi_{r-1}^2 - Phi_{r-2} Phi_r) - Phi_{r-1} Phi_r          (Q > 0  <=>  u g'' - g' < 0).
Certified here, with U_M = 1, 1.3, 2 and U = 1.9, 2.45, 3.1 for the three curves:
    Phi_r > 0 on [0, U_M];   g4 < 0 on [0, 1/4];   Q > 0 on [1/4, U_M]             (intervals of length 1/4000);
    on [U_M, U]:  Phi > 0,  h_0 = -Phi'/Phi > 4.1,  h_0' > 1.6 (h_0 + 1.6)          (balls, bisected until the tests pass);
    c_1 e^{2U} > 40.
For u >= U the statement is proved in the paper.  Method: the values Phi_j(0), 1 <= j <= r, are computed (series for
j = 1, rigorous integration for j >= 2; Phi_{r-1}(0) = 0 exactly, by parity and the vanishing of the moments below r);
they are carried from u_i to u_i + d, 0 <= d <= 1/4000, by Taylor's formula
    Phi_j(u_i + d) = sum_{k=0}^{j+1} (-d)^k/k! Phi_{j-k}(u_i) + (-d)^{j+2}/(j+2)! Phi''(xi),
with Phi, Phi', ... evaluated from the series (on an interval: value at the midpoint plus radius times a bound for the
next derivative).  Terms of a series with c_n x > 180 are below 10^-45 in total (|a_n| <= 2n) and enter as an error
ball.  The coefficients a_n are those of PARI/GP (an.gp).          Usage: python3 reduced_certificate.py
"""
import ast, sys
from fractions import Fraction as Fr
from flint import arb, acb, ctx
ctx.prec = 110
CURVES = [("37a1", 37, 1, "1", "1.9"), ("389a1", 389, 2, "1.3", "2.45"), ("5077a1", 5077, 3, "2", "3.1")]
STEP = 4000; B1 = "1.6"; HMIN = "4.1"
POL = [[0, 1]]
for k in range(4):
    p = POL[-1]; dp = [i * p[i] for i in range(1, len(p))] + [0]
    POL.append([0] + [dp[i] - p[i] for i in range(len(p))])
ERR = arb(0, 1e-45)
class Kernel:
    def __init__(self, name, N):
        self.a = ast.literal_eval(open("an_%s.txt" % name).read().strip()); self.N = N
        self.c1 = 2 * arb.pi() / arb(N).sqrt()
    def der(self, u, k):                       # Phi^{(k)}(u), 0 <= k <= 4, u an arb ball
        x = (2 * u).exp(); tot = arb(0)
        for n, an in enumerate(self.a, 1):
            c = self.c1 * n; w = c * x
            if w.lower() > 180: break
            if an == 0: continue
            pv = arb(0)
            for cf in reversed(POL[k]): pv = pv * w + cf
            tot += an * pv / c * (-w).exp()
        else:
            raise ValueError("not enough coefficients")
        return 2 * (2 ** k) * tot + ERR
    def dmv(self, I, k):                        # mean-value enclosure of Phi^{(k)} on the ball I, k <= 3
        m = arb(I.mid()); rr = arb(I.rad())
        return self.der(m, k) + arb(0, 1) * rr * abs(self.der(I, k + 1)).upper()
    def phi1(self, u):                          # Phi_1(u) = sum a_n e^{-c_n x}/c_n
        x = (2 * u).exp(); tot = arb(0)
        for n, an in enumerate(self.a, 1):
            c = self.c1 * n; w = c * x
            if w.lower() > 180: break
            if an: tot += an * (-w).exp() / c
        return tot + ERR
    def phi_c(self, v):                         # Phi(v) for a complex ball v (integration)
        x = (2 * v).exp(); tot = acb(0)
        for n, an in enumerate(self.a, 1):
            c = self.c1 * n; w = c * x
            if w.real.lower() > 180: break
            if an: tot += an * (-w).exp()
        return 2 * x * tot + acb(ERR)
    def at0(self, j):                           # Phi_j(0) = int_0^infty v^{j-1}/(j-1)! Phi(v) dv, j >= 2
        f = arb(1)
        for i in range(1, j): f *= i
        I = acb.integral(lambda v, _: v ** (j - 1) * self.phi_c(v), 0, 5)
        return I.real / f + arb(0, 1e-100)
def run(name, N, r, UM, U):
    K = Kernel(name, N); steps = int(round(float(UM) * STEP)); h = arb(1) / STEP
    half = arb(1) / (2 * STEP); wob = arb(0, (0.5 / STEP) * (1 + 1e-12))
    val = {1: K.phi1(arb(0))}
    for j in range(2, r + 1): val[j] = K.at0(j)
    start = {j: val[j].str(15) for j in val}
    if r >= 2:
        assert val[r - 1].contains(0); val[r - 1] = arb(0)
    minK = None; maxg4 = None; minQ = None
    for i in range(steps):
        ui = arb(i) / STEP; I = ui + half + wob
        base = {j: val[j] for j in val}; base[0] = K.der(ui, 0); base[-1] = -K.der(ui, 1)
        rem = K.dmv(I, 2)
        def taylor(j, d):
            tot = arb(0); term = arb(1)
            for k in range(j + 2):
                tot += term * base[j - k]; term = term * (-d) / (k + 1)
            return tot + term * rem
        P = {j: taylor(j, half + wob) for j in range(1, r + 1)}
        P[0] = K.dmv(I, 0); P[-1] = -K.dmv(I, 1)
        assert P[r].lower() > 0, "positivity fails at step %d" % i
        minK = P[r].lower() if minK is None else min(minK, P[r].lower(), key=float)
        if 4 * i < STEP:                                     # 0 <= u <= 1/4
            P[-2] = rem; P[-3] = -K.dmv(I, 3)
            p = [P[r - j] / P[r] for j in range(5)]
            g4 = p[4] - 4 * p[1] * p[3] - 3 * p[2] ** 2 + 12 * p[1] ** 2 * p[2] - 6 * p[1] ** 4
            assert g4.upper() < 0, "g4 test fails at step %d" % i
            maxg4 = g4.upper() if maxg4 is None else max(maxg4, g4.upper(), key=float)
        else:                                                # 1/4 <= u <= U_M
            Q = I * (P[r - 1] ** 2 - P[r - 2] * P[r]) - P[r - 1] * P[r]
            q = Q / P[r] ** 2
            assert q.lower() > 0, "Q test fails at step %d" % i
            minQ = q.lower() if minQ is None else min(minQ, q.lower(), key=float)
        for j in range(1, r + 1): val[j] = taylor(j, h)
    b1 = arb(B1); stat = {"n": 0}                           # U_M <= u <= U: conditions on Phi alone, balls bisected
    def tail(lo, hi, depth=0):
        I = (arb(lo.numerator) / lo.denominator).union(arb(hi.numerator) / hi.denominator)
        f0, f1, f2 = K.dmv(I, 0), K.dmv(I, 1), K.dmv(I, 2)
        ok = f0.lower() > 0
        if ok:
            h0 = -f1 / f0; T = (f1 * f1 - f0 * f2) / (f0 * f0) - b1 * (h0 + b1)
            ok = (h0.lower() > arb(HMIN)) and (T.lower() > 0)
        if ok: stat["n"] += 1; return
        assert depth < 30, "tail conditions fail near u = %s" % float(lo)
        mid = (lo + hi) / 2; tail(lo, mid, depth + 1); tail(mid, hi, depth + 1)
    a = Fr(UM)
    while a < Fr(U):
        b = min(a + Fr(1, 100), Fr(U)); tail(a, b); a = b
    w = K.c1 * (2 * arb(U)).exp()
    assert w.lower() > 40 and float(UM) >= 1
    print("%s (N = %d, r = %d): Phi_j(0) = %s" % (name, N, r, start))
    print("   Phi_r > 0 on [0, %s] (lower bound %.3e);  g4 < 0 on [0, 1/4] (largest upper bound %.4f);  Q/Phi_r^2 > 0 on [1/4, %s] (smallest lower bound %.5f)"
          % (UM, float(minK), float(maxg4), UM, float(minQ)))
    print("   on [%s, %s]: Phi > 0, h_0 > %s, h_0' > %s (h_0 + %s), on %d balls;  c_1 e^{2U} = %s > 40.  CERTIFIED"
          % (UM, U, HMIN, B1, B1, stat["n"], w.str(6)))
if __name__ == "__main__":
    for name, N, r, UM, U in CURVES:
        if len(sys.argv) == 1 or name in sys.argv: run(name, N, r, UM, U)
