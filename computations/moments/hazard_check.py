# Exploration (mpmath): hazard rate h = K / int_s^infty K of K(s) = Phi(sqrt s) for 11a1, and the cubic condition h''^2 <= 4 h'^3.
import mpmath as mp
mp.mp.dps = 30
N = 11
def Phi(u):
    y = mp.exp(2*u)/mp.sqrt(N); q = mp.exp(-2*mp.pi*y)
    return 2*mp.exp(2*u)*q*mp.qp(q)**2*mp.qp(q**N)**2
def K(s): return Phi(mp.sqrt(s))
def tail(s): return mp.quad(lambda u: 2*u*Phi(u), mp.linspace(mp.sqrt(s), mp.sqrt(s)+3, 7))
def h(s): return K(s)/tail(s)
def lam(s):   # lam = -(log K)', and its derivatives by numerical differentiation of log K
    return -mp.diff(lambda v: mp.log(K(v)), s)
worst = 0
for s in [mp.mpf(x) for x in ['0.0001','0.001','0.01','0.03','0.06','0.1','0.15','0.2','0.3','0.4','0.6','0.8','1.0','1.5','2','3','4']]:
    hs = h(s); l0 = lam(s); l1 = -mp.diff(lambda v: mp.log(K(v)), s, 2); l2 = -mp.diff(lambda v: mp.log(K(v)), s, 3)
    # h' = h (h - lam);  h'' = h'(h - lam) + h (h' - lam')
    h1 = hs*(hs - l0); h2 = h1*(hs - l0) + hs*(h1 - l1)
    ratio = h2**2/(4*h1**3)
    worst = max(worst, ratio)
    print("s = %-7s h = %-12s lam = %-12s h' = %-12s h'' = %-13s h''^2/(4 h'^3) = %s" % (mp.nstr(s, 4), mp.nstr(hs, 8), mp.nstr(l0, 8), mp.nstr(h1, 8), mp.nstr(h2, 8), mp.nstr(ratio, 6)))
print("largest ratio:", mp.nstr(worst, 6), " (needed: <= 1)")
