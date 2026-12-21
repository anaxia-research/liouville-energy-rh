import math, sys
from flint import acb, ctx
ctx.prec=64
def mus_of(k):
    mus=[]
    for j in range(0,k+1):
        if 2*j<k: a=k-2*j; mus+=[a/2,a/2+1]
    if k%2==0: mus.append((k//2)%2)
    return mus
def loggam_abs(x,y,mus):
    s=0.0
    for mu in mus:
        z=acb(x+mu,y)/2; s+=float(z.lgamma().real)-(x+mu)/2*math.log(math.pi)
    return s
def plan(k,T,a,beta,H=2.5,dt=0.025,margin=40):
    m=k+1; mus=mus_of(k); Q=11**k; lQ=math.log(Q); c=0.5+a; th=m*math.pi/4; d=a/2
    t0s=[H]+[T*f for f in (0.25,0.5,0.75)]+[T]
    E=0; Y=0; lMrel=0
    for t0 in t0s:
        target=lQ/4+loggam_abs(0.5,t0,mus)          # log|Lambda(1/2+it0)| without L
        def lf(x,y): return x/2*lQ+loggam_abs(x,y,mus)+beta*((x-0.5)**2-(y-t0)**2)+th*(y-t0)
        ys=[t0+u for u in range(-900,901,2)]
        vals=[lf(c,y) for y in ys]
        pk=max(vals); E=max(E,pk-target)
        # window: smallest Y with lf(c, t0±Y) < target-margin-8 beyond
        for Yc in range(10,900,5):
            if all(lf(c,t0+s*u)<target-margin-10 for s in (1,-1) for u in range(Yc,Yc+200,10)): break
        Y=max(Y,Yc)
        lM=max(lf(c+d,y) for y in ys)+math.log(60)
        lMrel=max(lMrel,lM-target)
    P=int((E+margin+20)/math.log(2))+64
    lnN=(E+margin+m*math.log(math.pi**2/6)+5)/(c-2); N=int(math.exp(lnN))+1
    h=2*math.pi*d/(lMrel+margin+10); h=max(dt,math.floor(h/dt)*dt)
    L=(T+2*Y)/h
    return dict(k=k,T=T,a=a,beta=beta,c=c,E=round(E,1),P=P,N=N,Y=Y,h=round(h,4),L=int(L),cost=N*L/1e9)
if __name__=='__main__':
    k=int(sys.argv[1]); T=float(sys.argv[2])
    best=None
    for a in (8,10,12,15,20,25,30,40):
        for beta in (0.01,0.02,0.04,0.08):
            p=plan(k,T,a,beta)
            if best is None or p['cost']<best['cost']: best=p
            print(p)
    print('BEST',best)
