import cypari2, flint
from flint import acb, arb, ctx
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
ctx.prec=300
k=2; Q=11**k; mus=[1,1,2]; eps=1
E=pari('ellinit([0,-1,1,-10,-20])'); Lp=pari.lfunsympow(E,k)
N=3000; an=[0]+[ (acb(int(x.numerator()))/int(x.denominator())) if x.type()=='t_FRAC' else acb(int(x)) for x in pari.lfunan(Lp,N)]
# PARI's lfunsympow coefficients are arithmetic-normalised: b_n(analytic) = an/n^{k/2}
b=[0]+[an[n]/acb(n)**(acb(k)/2) for n in range(1,N+1)]
print('b2,b3,b4', b[2], b[3], b[4])
c=acb(10.5); beta=0.05; theta=3*3.141592653589793/4
def gam(w):
    r=acb(1)
    for mu in mus: r*= acb.pi()**(-(w+mu)/2)*((w+mu)/2).gamma()
    return r
def Lam(w):  # Re w = c
    return acb(Q)**(w/2)*gam(w)*sum(b[n]*acb(n)**(-w) for n in range(1,N+1))
def g(w,s0): return ((w-s0)**2*beta - acb(0,1)*theta*(w-s0)).exp()
def lam_formula(t, t0, h=0.25, Y=40):
    s=acb(0.5,t); s0=acb(0.5,t0); tot=acb(0)
    import math
    l0=math.ceil((t0-Y)/h); l1=math.floor((t0+Y)/h)
    for l in range(l0,l1+1):
        y=l*h; w1=acb(c.real,y); w2=1-c+acb(0,y)
        A=Lam(w1)
        tot+= A*g(w1,s0)/(w1-s) - eps*A.conjugate()*g(w2,s0)/(w2-s)
    return tot*h/(2*acb.pi())/g(s,s0)
for t,t0 in [(0.0,0.0),(0.0,2.5),(3.0,2.5),(3.0,5.0)]:
    v=lam_formula(t,t0)
    ref=pari.lfunlambda(Lp, pari(f"{1+k/2} - 1/2 + I*{t}"))  # PARI arithmetic centre is (k+1)/2
    print(t,t0, v.real.str(12), '  PARI Lambda_arith:', pari.real(ref))
