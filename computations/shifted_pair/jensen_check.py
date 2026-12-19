"""Numerical check of the Jensen-disc theorem for the shifted pair (Appendix L of the paper).
For random real polynomials f with real zeros and conjugate pairs, the non-real zeros z of
   g(z) = e^{i theta} f(z + i lam) + e^{-i theta} f(z - i lam)
are compared with the discs |z - a|^2 < b^2 - lam^2 of the non-real zeros a +- ib of f; then the operator is
iterated n times and the horizontal displacement is compared with sqrt(n (Delta^2 - n lam^2)).
Uses mpmath with 60 digits; a check, not a proof."""
import mpmath as mp, random
mp.mp.dps = 60
random.seed(20261219)
def poly_from_roots(roots):
    c = [mp.mpc(1)]
    for r in roots:
        c = [a - r * b for a, b in zip(c + [0], [0] + c)]
    return c                                   # highest degree first
def shift(c, w):                               # coefficients of p(z + w)
    n = len(c) - 1; out = [mp.mpc(0)] * (n + 1)
    for k, a in enumerate(c):                  # a z^(n-k)
        d = n - k
        for j in range(d + 1):
            out[n - j] += a * mp.binomial(d, j) * w ** (d - j)
    return out
def S(c, lam, theta):
    a = shift(c, 1j * lam); b = shift(c, -1j * lam)
    e = mp.exp(1j * theta)
    return [e * x + y / e for x, y in zip(a, b)]
worst = mp.mpf(10); tests = 0; nonreal = 0; fails = 0; simple_fail = 0
for trial in range(400):
    nr = random.randint(1, 6); npairs = random.randint(1, 4)
    reals = [mp.mpf(random.uniform(-6, 6)) for _ in range(nr)]
    pairs = [(mp.mpf(random.uniform(-6, 6)), mp.mpf(random.uniform(0.05, 1.0))) for _ in range(npairs)]
    roots = reals + [a + 1j * b for a, b in pairs] + [a - 1j * b for a, b in pairs]
    c = poly_from_roots(roots)
    lam = mp.mpf(random.uniform(0.02, 1.1)); theta = mp.mpf(random.uniform(0, 6.283))
    g = S(c, lam, theta)
    gr = mp.polyroots(g, maxsteps=400, extraprec=400)
    for z in gr:
        tests += 1
        if abs(z.imag) > mp.mpf(10) ** -25:
            nonreal += 1
            m = min(abs(z - a) ** 2 - (b * b - lam * lam) for a, b in pairs)   # must be < 0
            worst = min(worst, -m)
            if m >= 0: fails += 1
    # simplicity of real zeros outside the discs
    for i, z in enumerate(gr):
        if abs(z.imag) <= mp.mpf(10) ** -25 and all((z.real - a) ** 2 > b * b - lam * lam for a, b in pairs):
            if min([abs(z - w) for j, w in enumerate(gr) if j != i] + [mp.mpf(1)]) < mp.mpf(10) ** -20: simple_fail += 1
print("zeros of g tested: %d; non-real: %d; outside every disc: %d; least depth inside a disc: %s" % (tests, nonreal, fails, mp.nstr(worst, 5)))
print("multiple real zeros outside the discs: %d" % simple_fail)
# the ladder
bad = 0; chains = 0; ratio = mp.mpf(0)
for trial in range(120):
    npairs = random.randint(1, 3); nr = random.randint(2, 5)
    reals = [mp.mpf(random.uniform(-5, 5)) for _ in range(nr)]
    pairs = [(mp.mpf(random.uniform(-5, 5)), mp.mpf(random.uniform(0.3, 1.0))) for _ in range(npairs)]
    Delta = max(b for a, b in pairs)
    c = poly_from_roots(reals + [a + 1j * b for a, b in pairs] + [a - 1j * b for a, b in pairs])
    lam = mp.mpf(random.uniform(0.1, 0.4)); n = 0
    while True:
        c = S(c, lam, 0); n += 1
        if n * lam * lam >= Delta * Delta: 
            rr = mp.polyroots(c, maxsteps=400, extraprec=400)
            if any(abs(z.imag) > mp.mpf(10) ** -20 for z in rr): bad += 1
            break
        rr = mp.polyroots(c, maxsteps=400, extraprec=400)
        bound = mp.sqrt(n * (Delta * Delta - n * lam * lam))
        for z in rr:
            if abs(z.imag) > mp.mpf(10) ** -25:
                chains += 1
                d = min(abs(z.real - a) for a, b in pairs)
                ratio = max(ratio, d / bound)
                if d > bound: bad += 1
print("ladder: %d non-real zeros checked against sqrt(n(Delta^2 - n lam^2)); violations: %d; largest displacement/bound: %s" % (chains, bad, mp.nstr(ratio, 4)))
