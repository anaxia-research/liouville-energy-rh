# A check in floating point (numpy/scipy, NOT a proof) behind the remark "Degree three at heat times" of Appendix L.
# For 37a1, 389a1, 5077a1 it prints: the sign changes of the kernel Phi on (0, U]; the functions Q_0, Q_1 of the lemma
# "The kernels of 37a1, 389a1 and 5077a1"; and, for the reduced kernel K(s) = e^{ts} Phi_r(sqrt s) at t = -1/4, 0, 1/4,
# 1/2, the quantities of the lemma "A barrier for the hazard rate" (its hypotheses fail for these kernels) and the
# self-concordance quotient (third derivative)^2 / (4 (second derivative)^3) of L = -log int_s^infty K at sample
# points (it stays below 0.08; the bound needed is 1).  Values of Q_eps at u < 0.001 are rounding noise.
# Usage: python3 selfconcordance_check.py
import ast, numpy as np
from scipy.integrate import cumulative_simpson
CUR = [("37a1",37,1,-1),("389a1",389,2,1),("5077a1",5077,3,-1)]
def phis(name,N,u):
    a = np.array(ast.literal_eval(open("an_%s.txt"%name).read().strip()),dtype=float)[:400]
    n = np.arange(1,len(a)+1); c = 2*np.pi*n/np.sqrt(N); x = np.exp(2*u)[:,None]; w = c[None,:]*x
    e = np.exp(-w)
    P0 = 2*x[:,0]*(a*e).sum(1)
    # derivatives of 2x e^{-cx}: d/du = 2x d/dx
    D1 = 2*(2*x*(a*e*(1-w))).sum(1)                      # Phi'
    D2 = 4*(2*x*(a*e*((1-w)-w*(1-w)-w))).sum(1)          # Phi'' : (x d/dx)^2 [x e^{-cx}] = x e^{-cx}(1-3w+w^2)
    P1 = (a/c*e).sum(1)
    return P0,D1,D2,P1
for name,N,r,w in CUR:
    U = {37:2.2,389:2.8,5077:3.4}[N]; M = 44000 if N!=5077 else 68000
    u = np.linspace(0,U,M+1); du = u[1]-u[0]
    P0,D1,D2,P1 = phis(name,N,u)
    def tail(f):   # int_u^U f
        c = cumulative_simpson(f[::-1], x=-u[::-1], initial=0); return c[::-1]
    Ph = {0:P0,-1:-D1,-2:D2,1:P1}
    for j in range(2,r+3): Ph[j] = tail(Ph[j-1])
    sgn = np.sign(P0[1:]); ch = np.nonzero(np.diff(sgn))[0]
    print(name, "Phi0 sign changes on (0,U]: at u =", [round(float(u[1:][i]),4) for i in ch], " Phi0 near 0:", P0[1]/u[1] if w<0 else P0[0])
    Q0 = u*(D1**2-P0*D2)+P0*D1
    Q = Q0 if w>0 else u*Q0-2*P0**2
    k = 3 if w>0 else 6
    m = (u>0.02)&(u<U-0.3)
    print("   Q_eps/u^%d: min %.4g at u=%.3f ; value near 0: %.4g ; min of Q_eps/(Phi0^2+u^%d): %.4g"%(k,(Q[m]/u[m]**k).min(), u[m][(Q[m]/u[m]**k).argmin()], (Q[m]/u[m]**k)[0], k, (Q[m]/(P0[m]**2+u[m]**k)).min()))
    # reduced kernel: lambda etc.
    neg = u[1:][Q[1:]<0]
    print('   Q_eps<0 on u in', (float(neg.min()),float(neg.max())) if len(neg) else 'nowhere (grid)')
    m2 = (u>0.01)&(u<U-0.3); uu=u[m2]
    A,B,C = Ph[r][m2],Ph[r-1][m2],Ph[r-2][m2]; Dm = Ph[r-3][m2] if r-3>=-2 else None
    g1 = -B/A; g2 = (C*A-B*B)/A**2
    if Dm is None:
        # r=1: Phi_{-2}=D2 available; r-3=-2 ok. (never None here)
        pass
    g3 = -(Dm/A) + 3*B*C/A**2 - 2*B**3/A**3
    lam = -g1/(2*uu); psi = uu*g2-g1; lam1 = -psi/(4*uu**3); chi = 3*psi-uu**2*g3; lam2 = chi/(8*uu**5)
    print("   reduced: lambda(0+)=%.4f min lambda=%.4f min lam'=%.4g min lam''=%.4g max lam*lam''/lam'^2=%.4f"%(lam[0],lam.min(),lam1.min(),lam2.min(),(lam*lam2/lam1**2).max()))
    for t in (-0.25,0.0,0.25,0.5):
        lt = lam-t
        if lt.min()<=0: print("   t=%.2f: lambda-t not positive (min %.3f)"%(t,lt.min())); continue
        a_ = lam1/lt; c4 = (a_ - lt*(1-2*a_/lt)**3)
        # direct self-concordance of L=-log calK_t
        s = u**2; Kt = np.exp(t*s)*Ph[r]; calK = tail(Kt*2*u)
        hz = (Kt/calK)[m2]; dl = hz-lt; L2 = hz*dl; L3 = hz*(dl**2+hz*dl-lam1)
        mm = uu<U-0.3
        rr = L3[mm]**2/(4*L2[mm]**3); bb = lt*lam2/lam1**2
        print("   t=%+.2f: max (lam-t)lam''/lam'^2=%.4f (u=%.2f) min lam''=%.3g  max 2a/(lam-t)=%.4f  max[a-(lam-t)(1-2a/(lam-t))^3]=%.4g | direct: max L'''^2/(4L''^3)=%.4f min L''=%.3g"%(t,bb.max(),uu[bb.argmax()],lam2.min(),(2*a_/lt).max(),c4.max(),rr.max(),L2[mm].min()), ' at u=%.2f'%uu[mm][rr.argmax()])
