"""Check of the converse to the Jensen-disc theorem: if a real polynomial f has a zero a + ib with b > lam,
then for some theta the shifted pair e^{i theta} f(z + i lam) + e^{-i theta} f(z - i lam) has a non-real zero
with real part a.  The point is found by bisection on y -> |f(a + i(y + lam))|^2 - |f(a + i(y - lam))|^2."""
import mpmath as mp, random
mp.mp.dps = 50
random.seed(7)
def f(roots, z):
    p = mp.mpc(1)
    for r in roots: p *= (z - r)
    return p
cases = 0; worst = mp.mpf(0)
for trial in range(300):
    reals = [mp.mpf(random.uniform(-5, 5)) for _ in range(random.randint(1, 5))]
    pairs = [(mp.mpf(random.uniform(-5, 5)), mp.mpf(random.uniform(0.2, 1.0))) for _ in range(random.randint(1, 3))]
    roots = reals + [a + 1j * b for a, b in pairs] + [a - 1j * b for a, b in pairs]
    lam = mp.mpf(random.uniform(0.05, 0.9))
    for a, b in pairs:
        if b <= lam: continue
        phi = lambda y: abs(f(roots, a + 1j * (y + lam))) ** 2 - abs(f(roots, a + 1j * (y - lam))) ** 2
        lo, hi = b - lam, mp.mpf(3)
        assert phi(lo) <= 0 and phi(hi) > 0
        for _ in range(160):
            mid = (lo + hi) / 2
            if phi(mid) <= 0: lo = mid
            else: hi = mid
        y = (lo + hi) / 2; z = a + 1j * y
        fp, fm = f(roots, z + 1j * lam), f(roots, z - 1j * lam)
        if abs(fp) == 0: continue
        e2 = -fm / fp                          # e^{2 i theta}
        theta = mp.arg(e2) / 2
        g = mp.exp(1j * theta) * fp + mp.exp(-1j * theta) * fm
        cases += 1; worst = max(worst, abs(g) / abs(fp), abs(abs(e2) - 1))
        assert y > 0
print("zeros a + ib with b > lambda: %d;  for each a non-real zero of a shifted pair with real part a was found;" % cases)
print("largest relative residual |g|/|f(z + i lambda)| and | |e^{2 i theta}| - 1 |: %s" % mp.nstr(worst, 3))
