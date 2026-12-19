"""Certificate, in ball arithmetic (python-flint / Arb), for the explicit far field of a ladder element.

For an elliptic curve E over Q of conductor N and the ladder
        C(s) = sum_{k=0}^{n} binom(n,k) Lambda(s + (2k - n) delta, E),      delta = lambda/2,   n lambda^2 < 1,
the theorem of Appendix L ("An explicit far field for the ladder") states: if

        S0 < 1     and     top > S1 / (1 - S0)

at a height T, then every zero of C with |Im s| >= T lies on Re s = 1 and is simple.  This program evaluates
S0, S1 and top as balls and tests the two inequalities rigorously.  Notation (m = n-2, n-4, ... >= 0):

    omega = sqrt(1 - n lambda^2)/2,  D_m = (n - m) delta,  y_m = 1/2 - omega + m delta,  c_m = binom(n, (n+m)/2)
    (c_0 = binom(n, n/2)/2),  Q = sqrt(N) T / (2 pi),  Z = -zeta'/zeta.

  class A (y_m > 1):   M_m = Q^{-D} exp(7D/(12T)) (zeta(y)/zeta(y+D))^2
                       K_m = 2 (Z(y) - Z(y+D)) + 2D/T
                       phi_m = pi D/2 + A_m + (n delta + 3) D/T,   A_m = 2 sum_p arcsin((p^-y - p^-(y+D)) / (1 - p^-(2y+D)))
                       nu_m = max(0, -cos(min(phi_m, pi)))
  class S (1 < D_m < 2, parameters eps_m, r_m):
                       Cz = (zeta(1+eps)/zeta(1+eps+D))^2,  theta(b) = (b - 1 + D/2)/(1/2 + eps + D/2)
                       M_m     = exp(7D/(12T)) (1 + 5/T^2)^D (Cz Q^-D)^theta(1/2 + y_m)
                       M_m^(r) = the same at height T - r_m and at b = 1/2 + y_m - r_m
  S0  = sum_A c_m M_m nu_m + sum_S c_m M_m,      S1 = sum_A c_m M_m K_m + sum_S c_m M_m^(r) / r_m,
  top = log Q - 7/(12T) - 2 Z(1/2 - omega + n delta).

Usage:  python3 ladder_far_certificate.py
"""
from fractions import Fraction as Fr
from math import comb, isqrt
from flint import arb, arb_series, ctx
ctx.prec = 160
PMAX = 20000

def A(fr):   return arb(fr.numerator) / arb(fr.denominator)
def zeta(y): return y.zeta()
def Z(y):
    s = arb_series([y, 1], prec=2).zeta()
    return -s[1] / s[0]
_sieve = bytearray([1]) * (PMAX + 1); _sieve[0:2] = b"\x00\x00"
for i in range(2, isqrt(PMAX) + 1):
    if _sieve[i]: _sieve[i*i::i] = bytearray(len(_sieve[i*i::i]))
PRIMES = [i for i in range(PMAX + 1) if _sieve[i]]

def phase_sum(y, D):
    """Upper bound for |arg L(w)/L(w+D)|, Re w = 1/2 + y: both local roots have modulus at most sqrt p."""
    tot = arb(0)
    for p in PRIMES:
        lp = arb(p).log()
        v = (-y * lp).exp(); u = (-(y + D) * lp).exp()
        tot += 2 * ((v - u) / (1 - u * v)).asin()
    tail = arb.pi() * (-(y - 1) * arb(PMAX).log()).exp() / (y - 1)     # arcsin x <= pi x/2, sum_{n > P} n^-y <= P^(1-y)/(y-1)
    return tot + tail

def upper(x): return x.upper()
def lower(x): return x.lower()

def certify(name, N, n, lam, T, strip, verbose=True, full=False):
    lam = Fr(lam); delta = lam / 2; v = n * lam * lam
    assert v < 1
    om = (1 - A(v)).sqrt() / 2
    Tb = arb(T)
    def Qat(t): return arb(N).sqrt() * t / (2 * arb.pi())
    Q = Qat(Tb)
    top = Q.log() - arb(7) / (12 * Tb) - 2 * Z(arb(1) / 2 - om + n * A(delta))
    S0 = arb(0); S1 = arb(0); lines = []; parts = []
    for m in range(n - 2, -1, -2):
        c = arb(comb(n, (n + m) // 2)) if m > 0 else arb(comb(n, n // 2)) / 2
        Dq = (n - m) * delta; D = A(Dq)
        y = arb(1) / 2 - om + m * A(delta)
        if m in strip:
            eps, r = (A(Fr(x)) for x in strip[m]); epsq, rq = (Fr(x) for x in strip[m])
            assert 1 < Dq < 2 and 0 < epsq <= Fr(1, 2) and rq > 0
            assert lower(y - r) >= arb(1) / 2 - arb(10) ** -40                  # b - r >= 1
            assert upper(arb(1) / 2 + om + m * A(delta) + r) < 1 + eps + arb(10) ** -40  # b_max + r <= 3/2 + eps
            Cz = (zeta(1 + eps) / zeta(1 + eps + D)) ** 2
            def Mb(b, t):
                th = (b - 1 + D / 2) / (arb(1) / 2 + eps + D / 2)
                base = Cz * (-(D) * Qat(t).log()).exp()
                assert upper(base) < 1
                return (7 * D / (12 * t)).exp() * ((1 + 5 / (t * t)).log() * D).exp() * (th * base.log()).exp()
            M = Mb(arb(1) / 2 + y, Tb); Mr = Mb(arb(1) / 2 + y - r, Tb - r)
            S0 += c * M; S1 += c * Mr / r; parts.append((m, 'S', Dq, c, c * M, c * Mr / r))
            lines.append("   m=%2d  S  D=%s eps=%s r=%s   c M = %s   c M^(r)/r = %s" % (m, Dq, epsq, rq, (c*M).str(8), (c*Mr/r).str(8)))
        else:
            assert lower(y) > 1, "term m=%d is neither of class A nor of class S" % m
            M = (-D * Q.log()).exp() * (7 * D / (12 * Tb)).exp() * (zeta(y) / zeta(y + D)) ** 2
            K = 2 * (Z(y) - Z(y + D)) + 2 * D / Tb
            phi = arb.pi() * D / 2 + phase_sum(y, D) + (n * A(delta) + 3) * D / Tb
            if upper(phi) < arb.pi() / 2:           nu = arb(0)
            elif upper(phi) < arb.pi():             nu = -(arb(upper(phi)).cos()); nu = arb(upper(nu))
            else:                                   nu = arb(1)
            S0 += c * M * nu; S1 += c * M * K; parts.append((m, 'A', Dq, c, c * M * nu, c * M * K))
            lines.append("   m=%2d  A  D=%s y=%s   c M = %s   K = %s   phi <= %s   nu = %s" % (m, Dq, y.str(6), (c*M).str(8), K.str(8), arb(upper(phi)).str(8), nu.str(6)))
    ok0 = upper(S0) < 1
    rhs = S1 / (1 - S0) if ok0 else None
    ok = ok0 and upper(rhs) < lower(top)
    if verbose:
        print("%s: N = %d, n = %d, lambda = %s (n lambda^2 = %s), T = %s" % (name, N, n, lam, v, T))
        for l in lines: print(l)
        print("   S0 = %s   S1 = %s   S1/(1 - S0) = %s   top = %s" % (S0.str(10), S1.str(10), rhs.str(10) if ok0 else "-", top.str(10)))
        print("   " + ("CERTIFIED: S0 < 1 and top > S1/(1 - S0)" if ok else "NOT CERTIFIED"))
    return (ok, parts, S0, S1, rhs, top) if full else ok


def choose(N, n, lam, T):
    """Choose, in ordinary floating point, which terms are of class S and their parameters (eps, r).
    Any choice is legitimate: the inequalities are then tested in ball arithmetic by certify()."""
    import math
    from mpmath import zeta as mz
    lamf = float(Fr(lam)); d = lamf / 2; v = n * lamf * lamf
    if v >= 1: return None
    om = math.sqrt(1 - v) / 2; Q = math.sqrt(N) * T / (2 * math.pi)
    strip = {}
    for m in range(n - 2, -1, -2):
        c = comb(n, (n + m) // 2) if m > 0 else comb(n, n // 2) / 2
        D = (n - m) * d; y = 0.5 - om + m * d
        costA = None
        if y > 1.03:
            M = Q ** (-D) * float(mz(y) / mz(y + D)) ** 2
            costA = c * M * (2 * float(-mz(y, derivative=1) / mz(y) + mz(y + D, derivative=1) / mz(y + D)) + 3)
        best = None
        if 1 < D < 2:
            for e in range(2, 51, 2):
                for r in range(1, 21):
                    eps, rr = e / 100, r / 100
                    if y - rr < 0.5 or 0.5 + om + m * d + rr > 1 + eps - 1e-9: continue
                    Cz = float(mz(1 + eps) / mz(1 + eps + D)) ** 2
                    if Cz * Q ** (-D) >= 1: continue
                    th = lambda b: (b - 1 + D / 2) / (0.5 + eps + D / 2)
                    cost = c * (Cz * Q ** (-D)) ** th(0.5 + y - rr) / rr + 3 * c * (Cz * Q ** (-D)) ** th(0.5 + y)
                    if best is None or cost < best[0]: best = (cost, (Fr(e, 100), Fr(r, 100)))
        if best is not None and (costA is None or best[0] < costA): strip[m] = best[1]
        elif costA is None: return None
    return strip

CURVES = [("11a1", 11, 188360), ("37a1", 37, 24810), ("389a1", 389, 16210), ("5077a1", 5077, 10160)]

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "scan":
        for name, N, T in CURVES:
            found = []
            for n in range(7, 19):
                for j in range(230, 380, 2):
                    lam = Fr(j, 1000)
                    if n * lam * lam >= 1 or n * lam * lam < Fr(8, 10) or n * lam <= 2: continue
                    st = choose(N, n, lam, T)
                    if st is None: continue
                    if certify(name, N, n, lam, T, st, verbose=False): found.append((n * lam * lam, n, lam))
            found.sort()
            print(name, "T =", T, ":", len(found), "pairs certified;", "smallest n lambda^2:",
                  ", ".join("(%d, %s): %.4f" % (n, lam, float(v)) for v, n, lam in found[:4]) if found else "-")
    else:
        # The two curves of the theorem "The three layers closed for one ladder": T = (certified height) - 1/2.
        certify("11a1", 11, 11, "3/10", 188360, {3: ("1/5", "1/10"), 1: ("9/50", "1/10")})
        certify("5077a1", 5077, 11, "3/10", 10160, {3: ("1/5", "1/10"), 1: ("9/50", "1/10")})
        # The same criterion at a greater height (the zeros of L(s, 11a1) are NOT certified up to this height):
        certify("11a1 (height not certified)", 11, 11, "73/250", 10**6, choose(11, 11, "73/250", 10**6))
