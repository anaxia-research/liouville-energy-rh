"""Certificate, in ball arithmetic (python-flint / Arb), for the lemma "The kernels of 37a1, 389a1 and 5077a1" of
Appendix L (Turan inequalities at heat times, without division by the central zero).

Kernel Phi(u) = 2x sum_n a_n e^{-c_n x}, x = e^{2u}, c_n = 2 pi n / sqrt N; Phi(-u) = w Phi(u).  With f_k = Phi^{(k)}:
    w = +1:  Q0 = u (f1^2 - f0 f2) + f0 f1              (Q0 >= 0  <=>  log|Phi(sqrt s)| concave, where Phi != 0)
    w = -1:  Q1 = u^2 (f1^2 - f0 f2) + u f0 f1 - 2 f0^2  (Q1 >= 0  <=>  log|Phi(sqrt s)/sqrt s| concave)
Certified here on 0 < u <= U_M (U_M = 1, 1.3, 2; for u >= U_M the statements follow from the conditions certified by
reduced_certificate.py, see the paper):
  37a1   (w = -1): q = Phi/u > 0 and (log q)'''' < 0 on [0, 3/10];  Phi > 0 and Q1 > 0 on [3/10, 1].
  389a1  (w = +1): Phi < 0 and (log|Phi|)'''' < 0 on [0, 1/8];  Phi < 0 on [1/8, 1/2];  Phi' > 0 on [1/2, 3/5];
                   Phi > 0 on [3/5, 13/10];  Q0 > 0 on [1/8, 13/10].
  5077a1 (w = -1): Phi' < 0 on [0, 1/10];  Phi < 0 on [1/10, 6/5];  Phi' > 0 on [6/5, 13/10];  Phi > 0 on [13/10, 2];
                   Q1 > 0 on [6/5, 2].        (Q1 is negative near 0 for this curve: this is printed as a check.)
Enclosures.  On a ball I: f_k(I) = f_k(mid) + rad * |f_{k+1}(I)| * [-1,1].  For q = Phi/u (Phi odd) and its derivatives,
q^{(k)}(u) = int_0^1 x^k Phi^{(k+1)}(xu) dx, hence |q^{(k+1)}| <= sup_{[0,u]} |Phi^{(k+2)}| / (k+2), and
  on [0, 1/64]:  q^{(k)}(u) = Phi^{(k+1)}(0)/(k+1) + u Phi^{(k+2)}(0)/(k+2) + u^2/(2(k+3)) * hull Phi^{(k+3)}([0, 1/64]);
  elsewhere:     q^{(k)}(I) = q^{(k)}(mid) + rad * sup_{[0, I]} |Phi^{(k+2)}| / (k+2) * [-1,1],  q^{(k)}(mid) by Leibniz' rule.
Balls are bisected until each test passes.                      Usage: python3 heat_turan_certificate.py
"""
from fractions import Fraction as Fr
from flint import arb, ctx
import reduced_certificate as rc
ctx.prec = 140
while len(rc.POL) < 9:
    p = rc.POL[-1]; dp = [i * p[i] for i in range(1, len(p))] + [0]
    rc.POL.append([0] + [dp[i] - p[i] for i in range(len(p))])
def ball(a, b): return (arb(a.numerator) / a.denominator).union(arb(b.numerator) / b.denominator)
def cover(lo, hi, test, piece=Fr(1, 200)):
    n = 0; a = Fr(lo)
    while a < Fr(hi):
        b = min(a + piece, Fr(hi)); stack = [(a, b, 0)]
        while stack:
            x, y, d = stack.pop()
            if test(ball(x, y)): n += 1; continue
            assert d < 26, "test fails near u = %.6f" % float(x)
            m = (x + y) / 2; stack += [(x, m, d + 1), (m, y, d + 1)]
        a = b
    return n
def g4(p): return p[4] / p[0] - 4 * p[1] * p[3] / p[0] ** 2 - 3 * (p[2] / p[0]) ** 2 + 12 * p[1] ** 2 * p[2] / p[0] ** 3 - 6 * (p[1] / p[0]) ** 4
class Cert:
    def __init__(self, name, N):
        self.K = rc.Kernel(name, N); self.sup = {}; self.worst = None
    def f(self, I, k): return self.K.dmv(I, k) if k <= 3 else self._mv(I, k)
    def _mv(self, I, k):
        m = arb(I.mid()); rr = arb(I.rad())
        return self.K.der(m, k) + arb(0, 1) * rr * abs(self.K.der(I, k + 1)).upper()
    def Q0(self, I):
        f0, f1, f2 = (self.f(I, k) for k in range(3)); return I * (f1 * f1 - f0 * f2) + f0 * f1
    def Q1(self, I):
        f0, f1, f2 = (self.f(I, k) for k in range(3)); return I * I * (f1 * f1 - f0 * f2) + I * f0 * f1 - 2 * f0 * f0
    def supder(self, k, hi):                    # sup of |Phi^{(k)}| on [0, hi], hi a multiple of 1/64
        key = (k, hi)
        if key not in self.sup:
            s = arb(0); a = Fr(0)
            while a < hi:
                s = s.max(arb(abs(self._mv(ball(a, a + Fr(1, 64)), k)).upper())); a += Fr(1, 64)
            self.sup[key] = s
        return self.sup[key]
    def qder(self, I, top):                     # enclosures of q^{(k)}, k = 0..4, q = Phi/u, on the ball I inside [0, top]
        out = []
        if I.upper() <= arb(1) / 64 + arb(1e-30):
            J = ball(Fr(0), Fr(1, 64)); z = arb(0)
            for k in range(5):
                out.append(self.K.der(z, k + 1) / (k + 1) + I * self.K.der(z, k + 2) / (k + 2) + I * I / (2 * (k + 3)) * self._mv(J, k + 3).union(self.K.der(z, k + 3)))
        else:
            m = arb(I.mid()); rr = arb(I.rad())
            for k in range(5):
                v = arb(0); fac = arb(1)                       # Leibniz: (Phi * u^{-1})^{(k)} at m
                for j in range(k, -1, -1):                     # term C(k,j) Phi^{(j)} (-1)^{k-j} (k-j)! m^{-(k-j)-1}
                    i = k - j; c = arb(1)
                    for t in range(i): c *= (k - t)
                    v += c * self.K.der(m, j) * ((-1) ** i) / m ** (i + 1)
                out.append(v + arb(0, 1) * rr * self.supder(k + 2, top) / (k + 2))
        return out
    def note(self, x):
        self.worst = x if self.worst is None else max(self.worst, x, key=float)
def run37():
    C = Cert("37a1", 37); top = Fr(5, 16)
    def t1(I):
        q = C.qder(I, top)
        if not q[0].lower() > 0: return False
        g = g4(q)
        if g.upper() < 0: C.note(g.upper()); return True
        return False
    n1 = cover(0, Fr(3, 10), t1); w1 = C.worst
    n2 = cover(Fr(3, 10), 1, lambda I: C.f(I, 0).lower() > 0 and C.Q1(I).lower() > 0)
    print("37a1 (w = -1): q = Phi/u > 0 and (log q)'''' < 0 on [0, 3/10] (%d balls, largest upper bound %.4f);  Phi > 0 and Q1 > 0 on [3/10, 1] (%d balls).  CERTIFIED" % (n1, float(w1), n2))
def run389():
    C = Cert("389a1", 389)
    def t1(I):
        p = [C.f(I, k) for k in range(5)]
        if not p[0].upper() < 0: return False
        g = g4(p)
        if g.upper() < 0: C.note(g.upper()); return True
        return False
    n1 = cover(0, Fr(1, 8), t1)
    n2 = cover(Fr(1, 8), Fr(1, 2), lambda I: C.f(I, 0).upper() < 0)
    n3 = cover(Fr(1, 2), Fr(3, 5), lambda I: C.f(I, 1).lower() > 0)
    n4 = cover(Fr(3, 5), Fr(13, 10), lambda I: C.f(I, 0).lower() > 0)
    n5 = cover(Fr(1, 8), Fr(13, 10), lambda I: C.Q0(I).lower() > 0)
    lo, hi = C.f(arb(1) / 2, 0), C.f(arb(3) / 5, 0); assert lo.upper() < 0 and hi.lower() > 0
    print("389a1 (w = +1): Phi < 0 and (log|Phi|)'''' < 0 on [0, 1/8] (%d balls, largest upper bound %.4f);  Phi < 0 on [1/8, 1/2] (%d);  Phi' > 0 on [1/2, 3/5] (%d);  Phi > 0 on [3/5, 13/10] (%d);  Q0 > 0 on [1/8, 13/10] (%d).  CERTIFIED" % (n1, float(C.worst), n2, n3, n4, n5))
def run5077():
    C = Cert("5077a1", 5077)
    n1 = cover(0, Fr(1, 10), lambda I: C.f(I, 1).upper() < 0)
    n2 = cover(Fr(1, 10), Fr(6, 5), lambda I: C.f(I, 0).upper() < 0)
    n3 = cover(Fr(6, 5), Fr(13, 10), lambda I: C.f(I, 1).lower() > 0)
    n4 = cover(Fr(13, 10), 2, lambda I: C.f(I, 0).lower() > 0)
    n5 = cover(Fr(6, 5), 2, lambda I: C.Q1(I).lower() > 0)
    lo, hi = C.f(arb(6) / 5, 0), C.f(arb(13) / 10, 0); assert lo.upper() < 0 and hi.lower() > 0
    neg = C.Q1(arb(1) / 4); assert neg.upper() < 0
    print("5077a1 (w = -1): Phi' < 0 on [0, 1/10] (%d balls);  Phi < 0 on [1/10, 6/5] (%d);  Phi' > 0 on [6/5, 13/10] (%d);  Phi > 0 on [13/10, 2] (%d);  Q1 > 0 on [6/5, 2] (%d).  CERTIFIED" % (n1, n2, n3, n4, n5))
    print("   check: Q1(1/4) = %s < 0, so |Phi(sqrt s)/sqrt s| is not log-concave on the interval where Phi < 0." % neg.str(8))
if __name__ == "__main__":
    run37(); run389(); run5077()
