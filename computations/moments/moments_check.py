import mpmath as mp
mp.mp.dps = 30
N = 11
def sig(n): return sum(d for d in range(1, n+1) if n % d == 0)
SIG = [0] + [sig(n) for n in range(1, 200)]
def Dk(y, k):
    # D^k phi(y), phi(y) = y E_2(iy), D = d/du = 2y d/dy
    pol = {1: lambda x: x - x**2, 2: lambda x: x - 3*x**2 + x**3, 3: lambda x: x - 7*x**2 + 6*x**3 - x**4,
           4: lambda x: x - 15*x**2 + 25*x**3 - 10*x**4 + x**5}[k]
    s = y
    for n in range(1, 200):
        x = 2*mp.pi*n*y
        if x > 200: break
        s -= 24*SIG[n]*pol(x)/(2*mp.pi*n)*mp.exp(-x)
    return 2**k*s
def gk(u, k):   # k-th derivative of g = log Phi, k >= 2
    y = mp.exp(2*u)/mp.sqrt(N)
    return -(mp.pi/3)*(Dk(y, k-1) + Dk(N*y, k-1))
def g1(u):
    y = mp.exp(2*u)/mp.sqrt(N)
    E2 = lambda yy: 1 - 24*sum(SIG[n]*mp.exp(-2*mp.pi*n*yy) for n in range(1, 199))
    return 2 - (mp.pi*y/3)*(E2(y) + N*E2(N*y))
print("g'(0) =", mp.nstr(g1(0), 8), "  g''(0) =", mp.nstr(gk(0, 2), 10), "  g'''(0) =", mp.nstr(gk(0, 3), 8), "  g''''(0) =", mp.nstr(gk(0, 4), 10))
for u in [0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0, 1.5, 2.0]:
    print("u = %.2f  g''' = %s   g'''' = %s   u g'' - g' = %s" % (u, mp.nstr(gk(u, 3), 8), mp.nstr(gk(u, 4), 8), mp.nstr(u*gk(u, 2) - g1(u), 8)))
# moments and Turan inequalities
def Phi(u):
    y = mp.exp(2*u)/mp.sqrt(N); q = mp.exp(-2*mp.pi*y)
    f = q*mp.qp(q)**2*mp.qp(q**N)**2
    return 2*mp.exp(2*u)*f
b = [mp.quad(lambda u: u**(2*m)*Phi(u), [0, 0.5, 1, 2, 4]) for m in range(0, 9)]
print("2 b_0 = Lambda(1) = (sqrt(11)/(2 pi)) L(1) =", mp.nstr(2*b[0], 12), "  -> L(1, 11a1) =", mp.nstr(2*b[0]*2*mp.pi/mp.sqrt(11), 12))
for m in range(1, 8):
    print("m = %d: (2m+1) b_m^2 / ((2m-1) b_{m-1} b_{m+1}) = %s" % (m, mp.nstr((2*m+1)*b[m]**2/((2*m-1)*b[m-1]*b[m+1]), 10)))
