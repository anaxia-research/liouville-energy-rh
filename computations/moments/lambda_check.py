# lambda = -(log K)'(s), K(s) = Phi(sqrt s); test the pointwise conditions 0 <= lambda lambda'' <= lambda'^2 and the final inequality.
import mpmath as mp
mp.mp.dps = 40
N = 11
SIG = [0] + [sum(d for d in range(1, n+1) if n % d == 0) for n in range(1, 120)]
POL = {0: lambda x: x, 1: lambda x: x - x**2, 2: lambda x: x - 3*x**2 + x**3, 3: lambda x: x - 7*x**2 + 6*x**3 - x**4,
       4: lambda x: x - 15*x**2 + 25*x**3 - 10*x**4 + x**5}
def Dk(y, k):
    s = y
    for n in range(1, 120):
        x = 2*mp.pi*n*y
        if x > 400: break
        s -= 24*SIG[n]*POL[k](x)/(2*mp.pi*n)*mp.exp(-x)
    return 2**k*s
def gd(u, k):       # g^{(k)}(u), k >= 1
    y = mp.exp(2*u)/mp.sqrt(N)
    v = -(mp.pi/3)*(Dk(y, k-1) + Dk(N*y, k-1))
    return v + 2 if k == 1 else v
def lams(u):
    g1, g2, g3 = gd(u, 1), gd(u, 2), gd(u, 3)
    psi = u*g2 - g1
    lam = -g1/(2*u); lam1 = -psi/(4*u**3); lam2 = (3*psi - u**2*g3)/(8*u**5)
    return lam, lam1, lam2
print("g6(0) ~", mp.nstr(mp.diff(lambda t: gd(t, 4), mp.mpf('1e-6'), 2), 8))
for u in ['0.02','0.05','0.1','0.2','0.3','0.45','0.6','0.8','1.0','1.3','1.6','2.0','3.0']:
    u = mp.mpf(u); lam, l1, l2 = lams(u); a = l1/lam
    print("u=%-5s lam=%-11s lam'=%-11s lam''=%-12s lam lam''/lam'^2=%-10s a=%-9s a/(lam(1-2a/lam)^3)=%s" % (mp.nstr(u,3), mp.nstr(lam,7), mp.nstr(l1,7), mp.nstr(l2,7), mp.nstr(lam*l2/l1**2,6), mp.nstr(a,6), mp.nstr(a/(lam*(1-2*a/lam)**3),4)))
