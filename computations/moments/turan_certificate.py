"""Certificate, in ball arithmetic (python-flint / Arb), for the lemma "The kernel of 11a1 is log-concave".

For E = 11a1 the newform is eta(tau)^2 eta(11 tau)^2 and the seam kernel is Phi(u) = 2 x f(i x/sqrt 11), x = e^{2u}.
With g = log Phi, y = e^{2u}/sqrt(11), c_n = 2 pi n and sigma(n) the sum of the divisors of n,

    g''''(u) = -(8 pi/3) (S(y) + S(11 y)),    S(y) = y - 24 sum_{n>=1} sigma(n) p(c_n y)/c_n e^{-c_n y},
    p(x) = x - 7x^2 + 6x^3 - x^4.

For 2 pi y >= 4.6 every p(c_n y) is negative (p(x) < 0 for x >= 4.6), so S(y) >= y > 0; this covers u >= 0.45, and
S(11 y) for all u >= 0.  This program proves S(y) + S(11 y) > 0 for 0 <= u <= 0.45 by evaluating it on balls that
cover [0, 0.45].  Terms with n > 100 are bounded by 24 (2 pi)^3 y^4 sum_{n>100} n^5 e^{-2 pi n y}
< 10^-50 (for y >= 0.3) and enter as an error ball.   Usage: python3 turan_certificate.py
"""
from flint import arb, ctx
ctx.prec = 100
NT = 100
SIG = [0] + [sum(d for d in range(1, n + 1) if n % d == 0) for n in range(1, NT + 1)]
TAIL = arb(0, 1e-50)
def S(y):
    tot = y
    for n in range(1, NT + 1):
        c = 2 * arb.pi() * n; x = c * y
        tot -= 24 * SIG[n] * (x - 7 * x**2 + 6 * x**3 - x**4) / c * (-x).exp()
    return tot + TAIL
def g4(u):
    y = (2 * u).exp() / arb(11).sqrt()
    return -(8 * arb.pi() / 3) * (S(y) + S(11 * y))
if __name__ == "__main__":
    pieces = 450; worst = None
    for i in range(pieces):
        u = arb(2 * i + 1) / 2000                       # midpoint of [i/1000, (i+1)/1000]
        u = u + arb(0, 0.0005 * (1 + 1e-9))             # ball covering the piece
        v = g4(u)
        assert v.upper() < 0, "not certified on piece %d" % i
        if worst is None or float(v.upper()) > worst: worst = float(v.upper())
    print("g''''(u) < 0 certified on [0, 0.45] in %d pieces; largest upper bound: %.4f" % (pieces, worst))
    print("g''''(0) =", g4(arb(0)).str(15))
    # p(x)/x = 1 - 7x + 6x^2 - x^3 is negative at 4.6 and decreasing for x >= 4 (its derivative -7 + 12x - 3x^2 is negative there)
    x = arb("4.6"); px = 1 - 7 * x + 6 * x**2 - x**3; assert px.upper() < 0
    cy = 2 * arb.pi() * (arb("0.9")).exp() / arb(11).sqrt(); assert cy.lower() > arb("4.6")
    print("p(4.6)/4.6 =", px.str(8), "   2 pi e^{0.9}/sqrt(11) =", cy.str(8), " > 4.6")
    print("RESULT: CERTIFIED")
