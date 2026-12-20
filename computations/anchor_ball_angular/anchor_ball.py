"""Ball-arithmetic enclosures for the explicit anchor (Tables XA:tab:anchor, XA:tab:more).

For each curve E with newform f_E = sum a_n q^n we enclose, with proved error bounds,
  mu_r  = int u^r Phi(u) du,          |c_r| = |mu_r| / r!
  K     = int |Phi(u)| e^{u^2/2+|u|} du
  J     = int |Phi(u)| |u|^{r+2} e^{X|u|+u^2/2} du      (r >= 2)
where Phi(u) = 2 x f_E(i x / sqrt N), x = e^{2u}.  Phi(-u) = w Phi(u), so every integral is
twice the integral over [0, infinity).

Method on [0, U]:
  * Phi is evaluated from the first M coefficients; the remainder sum_{n>M} 2n|q|^n is added to
    the radius (|a_n| <= d(n) sqrt(n) <= 2n).  Outside the strip where |q| < 1 the function returns
    a non-finite ball, as acb.integral requires.
  * Sign changes of Phi are located on a grid; around each one a box of half-width DELTA is
    bounded by (width) x (sup of the integrand on the box), a ball evaluation.
  * On each remaining interval Phi has constant sign: this is checked by bisection, each piece
    evaluated as a real ball that excludes 0.  There int |Phi| w = |int Phi w|, computed by acb.integral.
On [U, infinity) the integrand is at most exp(h(u)) with h from Lemma XA:lem:seam(ii); we check
h' <= -1 there, so the tail is at most exp(h(U)).
"""
import sys, json
from flint import arb, acb, arb_poly, acb_poly, ctx, fmpz
import cypari2

ctx.prec = 160
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

DELTA = arb("1e-12")


def curve_data(coeffs, nterms):
    E = pari.ellinit(coeffs)
    N = int(pari.ellglobalred(E)[0])
    an = [int(a) for a in pari.ellan(E, nterms)]
    w = int(pari.ellrootno(E))
    return N, an, w


class Kernel:
    def __init__(self, N, an):
        self.N = N
        self.an = an
        self.M = len(an)
        self.a = 2 * arb.pi() / arb(N).sqrt()          # 2 pi / sqrt N
        # polynomial P with P(q) = sum a_n q^(n-1)
        self.P_acb = acb_poly([acb(c) for c in an])
        self.P_arb = arb_poly([arb(c) for c in an])

    def _tail(self, qabs):
        # sum_{n>M} 2 n |q|^n = 2 |q|^{M+1} ((M+1) - M|q|) / (1-|q|)^2
        M = self.M
        return 2 * qabs ** (M + 1) * ((M + 1) - M * qabs) / (1 - qabs) ** 2

    def phi_acb(self, u):
        x = (2 * u).exp()
        q = (-self.a * x).exp()
        qabs = abs(q).upper()                          # arb upper bound of |q|
        qabs = arb(qabs)
        if not (qabs < 1):
            return acb("nan")
        val = 2 * x * q * self.P_acb(q)
        t = 2 * abs(x).upper() * self._tail(qabs).upper()
        return val + acb(arb(0, t), arb(0, t))

    def phi_arb(self, u):
        x = (2 * u).exp()
        q = (-self.a * x).exp()
        qup = arb(q.upper())
        if not (qup < 1):
            return arb("nan")
        val = 2 * x * q * self.P_arb(q)
        t = 2 * x.upper() * self._tail(qup).upper()
        return val + arb(0, t)


def ball_interval(lo, hi):
    lo = arb(lo); hi = arb(hi)
    mid = (lo + hi) / 2
    rad = ((hi - lo) / 2).upper()
    return arb(mid.mid(), rad) + arb(0, mid.rad())


def sign_constant(ker, lo, hi, depth=0, maxdepth=40):
    """Return +1/-1 if Phi has that sign on [lo,hi] (proved), else None."""
    v = ker.phi_arb(ball_interval(lo, hi))
    if v > 0:
        return 1
    if v < 0:
        return -1
    if depth >= maxdepth:
        return None
    mid = (arb(lo) + arb(hi)) / 2
    mid = arb(mid.mid())
    s1 = sign_constant(ker, lo, mid, depth + 1, maxdepth)
    if s1 is None:
        return None
    s2 = sign_constant(ker, mid, hi, depth + 1, maxdepth)
    if s2 is None or s2 != s1:
        return None
    return s1


def find_roots(ker, U, n=4000):
    pts = [arb(U) * i / n for i in range(n + 1)]
    vals = [ker.phi_arb(arb(p.mid())).mid() for p in pts]
    roots = []
    for i in range(n):
        a, b = vals[i], vals[i + 1]
        if a == 0:
            roots.append(pts[i])
        elif a * b < 0:
            # bisect on midpoints
            lo, hi = arb(pts[i].mid()), arb(pts[i + 1].mid())
            flo = a
            for _ in range(120):
                m = arb(((lo + hi) / 2).mid())
                fm = ker.phi_arb(m).mid()
                if fm == 0:
                    lo = hi = m
                    break
                if (fm > 0) == (flo > 0):
                    lo, flo = m, fm
                else:
                    hi = m
            roots.append(arb(((lo + hi) / 2).mid()))
    return roots


def tail_bound(N, U, r, X, power):
    """Bound for int_U^inf C_E exp(2u - a e^{2u}) * u^power * exp(X u + u^2/2) du.
    power = r or r+2 or 0; X = 1 for K (weight e^{u^2/2+u}), X for J, 0 for mu.
    Returns exp(h(U)) after checking h' <= -1 on [U, infinity)."""
    a = 2 * arb.pi() / arb(N).sqrt()
    q0 = (-a).exp()
    C = 4 / (1 - q0) ** 2
    U = arb(U)
    # h'(u) = 2 - 2a e^{2u} + u + X + power/u ; it suffices that 2a e^{2u} - u >= 3 + X + power/U
    # at u = U, since d/du (2a e^{2u} - u) = 4a e^{2u} - 1 > 0 for e^{2u} > 1/(4a).
    lhs = 2 * a * (2 * U).exp() - U
    need = 3 + X + arb(power) / U
    assert (4 * a * (2 * U).exp() - 1) > 0
    assert lhs > need, "U too small for tail bound"
    h = C.log() + 2 * U - a * (2 * U).exp() + U * U / 2 + X * U
    if power > 0:
        h += power * U.log()
    return h.exp()


def integrals(ker, w, r, U, Xr=None, verbose=False):
    N = ker.N
    roots = find_roots(ker, U)
    if w == -1 and (not roots or not (roots[0] < DELTA)):
        roots = [arb(0)] + roots
    # weights
    def wK(u):
        return (u * u / 2 + u).exp()
    def wmu(u):
        return u ** r if r > 0 else acb(1)
    def wJ(u):
        return u ** (r + 2) * (Xr * u + u * u / 2).exp()
    # partition [0,U]
    cuts = []
    boxes = []
    for z in roots:
        lo = z - DELTA if z > DELTA else arb(0)
        hi = z + DELTA
        boxes.append((arb(lo.mid()), arb(hi.mid())))
    edges = [arb(0)]
    for (lo, hi) in boxes:
        if lo > edges[-1]:
            cuts.append((edges[-1], lo))
        edges.append(hi)
    cuts.append((edges[-1], arb(U)))
    res = {"K": arb(0), "mu": arb(0), "J": arb(0) if Xr is not None else None}
    for (lo, hi) in cuts:
        # sign check on pieces
        n = 64
        sgn = None
        step = (hi - lo) / n
        for i in range(n):
            a_ = arb((lo + step * i).mid()) if i else lo
            b_ = arb((lo + step * (i + 1)).mid()) if i < n - 1 else hi
            s = sign_constant(ker, a_, b_)
            if s is None:
                raise RuntimeError("sign not certified on [%s,%s]" % (a_, b_))
            if sgn is None:
                sgn = s
            elif s != sgn:
                raise RuntimeError("sign change missed")
        fK = lambda u, an: ker.phi_acb(u) * wK(u)
        fm = lambda u, an: ker.phi_acb(u) * wmu(u)
        IK = acb.integral(fK, acb(lo), acb(hi), rel_tol=arb("1e-40"))
        Im = acb.integral(fm, acb(lo), acb(hi), rel_tol=arb("1e-40"))
        res["K"] += abs(IK.real) + arb(0, abs(IK.imag).upper())
        res["mu"] += Im.real + arb(0, abs(Im.imag).upper())
        if Xr is not None:
            fJ = lambda u, an: ker.phi_acb(u) * wJ(u)
            IJ = acb.integral(fJ, acb(lo), acb(hi), rel_tol=arb("1e-40"))
            res["J"] += abs(IJ.real) + arb(0, abs(IJ.imag).upper())
    # root boxes: width * sup
    for (lo, hi) in boxes:
        B = ball_interval(lo, hi)
        ph = abs(ker.phi_arb(B))
        wid = hi - lo
        res["K"] += arb(0, (wid * ph * (B * B / 2 + B).exp()).upper())
        res["mu"] += arb(0, (wid * ph * (abs(B) ** r if r else 1)).upper())
        if Xr is not None:
            res["J"] += arb(0, (wid * ph * abs(B) ** (r + 2) * (Xr * B + B * B / 2).exp()).upper())
    # tails
    tK = tail_bound(N, U, r, 1, 0)
    tm = tail_bound(N, U, r, 0, r)
    res["K"] += arb(0, tK.upper())
    res["mu"] += arb(0, tm.upper())
    if Xr is not None:
        tJ = tail_bound(N, U, r, Xr, r + 2)
        res["J"] += arb(0, tJ.upper())
    # double for (-inf, 0]
    for k in res:
        if res[k] is not None:
            res[k] = 2 * res[k]
    res["nroots"] = len(roots)
    return res


def anchor(coeffs, label, nterms):
    N, an, w = curve_data(coeffs, nterms)
    E = pari.ellinit(coeffs)
    r = int(pari.ellanalyticrank(E)[0])
    ker = Kernel(N, an)
    # choose U: smallest multiple of 0.25 for which tail bound conditions hold comfortably
    U = 1.0
    while True:
        try:
            Xr = {2: arb(2), 3: arb(5) / 2}.get(r)
            for (X, pw) in ((1, 0), (0, r)) + (((Xr, r + 2),) if Xr is not None else ()):
                tb = tail_bound(N, U, r, X, pw)
                assert tb < arb("1e-45")
            break
        except AssertionError:
            U += 0.25
    Xr = {2: arb(2), 3: arb(5) / 2}.get(r)
    res = integrals(ker, w, r, U, Xr)
    fact = 1
    for i in range(2, r + 1):
        fact *= i
    cr = abs(res["mu"]) / fact
    K = res["K"]
    # rigorous lower bounds for the derived quantities
    cr_lo = arb(cr.lower()); K_hi = arb(K.upper())
    kappa = cr_lo / K_hi
    kappa_lo = arb(kappa.lower())
    radius = kappa_lo.sqrt() / 2
    rho1 = (kappa_lo / 3).sqrt()
    t1 = kappa_lo / (3 * (r + 1) * (r + 2))
    if r >= 1:
        t1b = kappa_lo * rho1 * rho1 / (6 * r * r)
        t1 = t1 if t1 < t1b else t1b
    tstar = t1
    extra = {}
    if r >= 2:
        eta = {2: arb(1), 3: arb(2)}[r]
        J_hi = arb(res["J"].upper())
        t2 = eta * cr_lo / (2 * (Xr + arb(1) / 2).exp() * J_hi)
        t3 = rho1 * rho1 / (2 * Xr * Xr)
        for t in (t2, t3):
            if t < tstar:
                tstar = t
        extra = {"J": res["J"], "t2": t2, "t3": t3}
    # PARI cross-check of |c_r| from L^{(r)}(E,1)
    Lr = pari.ellL1(E, r) if r > 0 else pari.ellL1(E, 0)
    cr_pari = float(abs(Lr)) / fact * (N ** 0.5) / (2 * 3.141592653589793) / 2 ** r
    out = dict(label=label, N=N, w=w, r=r, U=U, nterms=nterms, nroots=res["nroots"],
               cr=cr, K=K, kappa_lo=kappa_lo, radius_lo=radius, rho_lo=rho1, t1=t1, tstar=tstar,
               cr_pari=cr_pari, **extra)
    return out


CURVES = [
    ("11a1", [0, -1, 1, -10, -20]),
    ("37a1", [0, 0, 1, -1, 0]),
    ("389a1", [0, 1, 1, -2, 0]),
    ("5077a1", [0, 0, 1, -7, 6]),
    ("11a3", [0, -1, 1, 0, 0]),
    ("14a1", [1, 0, 1, 4, -6]),
    ("15a1", [1, 1, 1, -10, -10]),
    ("17a1", [1, -1, 1, -1, -14]),
    ("19a1", [0, 1, 1, -9, -15]),
    ("32a2", [0, 0, 0, -1, 0]),
    ("43a1", [0, 1, 1, 0, 0]),
    ("53a1", [1, -1, 1, 0, 0]),
    ("433a1", [1, 0, 0, 0, 1]),
    ("4614", [1, 0, 0, -12, 0]),
]

if __name__ == "__main__":
    which = sys.argv[1:] or [c[0] for c in CURVES]
    for label, co in CURVES:
        if label not in which:
            continue
        N = int(pari.ellglobalred(pari.ellinit(co))[0])
        nterms = max(400, int(40 * N ** 0.5) + 200)
        o = anchor(co, label, nterms)
        print(json.dumps({k: (str(v) if not isinstance(v, (int, float, str)) else v) for k, v in o.items()}), flush=True)
