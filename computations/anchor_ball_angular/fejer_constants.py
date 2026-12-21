"""Constants for the Fejer angular family of Q(i).

lambda(P) = pi/|pi| for the primary generator pi of a prime ideal P coprime to 2
(pi = a+bi, a odd, b even, a+b = 1 mod 4).  For k >= 1, L(s, lambda^k) is the L-function of a CM
newform of weight k+1 and level 4, 16, 32 for k = 0, 2, odd mod 4.  We compute, in the analytic
normalisation (centre 1/2), -L'/L(1, lambda^k) for the L-function with the Euler factor at (1+i)
removed, check the functional equation, and assemble
  f0(M) = -gamma - L'/L(1,chi_{-4}) - log 2 + sum_{k=1}^{M-1} 2 (1-k/M) (-L'/L)(1, lambda^k).
"""
import sys, json
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

GP_DEFS = [
 "primaryQ(a,b) = (a%2==1) && (b%2==0) && ((a+b)%4==1)",
 "lamcoeffs(k, nmax) = my(v = vector(nmax), r = sqrtint(nmax), z, n); for(a = -r, r, for(b = -r, r, n = a^2 + b^2; if(n == 0 || n > nmax, next); z = (a + b*I)^k; if(k % 4 == 0, v[n] += z/4, if(primaryQ(a,b), v[n] += z)))); real(v)",
 "lamL(k, nmax) = my(lev = if(k%4==0, 4, if(k%2==0, 16, 32)), v = lamcoeffs(k, nmax), best = [], L, c); foreach([1,-1], eps, L = lfuncreate([v, 0, [0,1], k+1, lev, eps]); c = lfuncheckfeq(L); if(best == [] || c < best[2], best = [L, c, eps])); best",
]
for d in GP_DEFS:
    pari(d)


def minus_logderiv_at_1(k, nmax=60000):
    best = pari(f"lamL({k},{nmax})")
    L, chk, eps = best[0], best[1], best[2]
    s = pari(f"1 + {k}/2")
    val = pari.lfun(L, s)
    der = pari.lfun(L, s, 1)
    mld = -der / val
    if k % 4 == 0:
        c = (-1) ** (k // 4)
        mld = mld - pari.log(2) * (pari(c) / 2) / (1 - pari(c) / 2)
    return mld, int(chk), int(eps)


if __name__ == "__main__":
    Mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    gamma = pari("Euler")
    chi = pari("lfuncreate(-4)")
    ldchi = pari.lfun(chi, 1, 1) / pari.lfun(chi, 1)
    base = -gamma - ldchi - pari.log(2)
    vals = {}
    for k in range(1, Mmax):
        v, chk, eps = minus_logderiv_at_1(k)
        vals[k] = v
        print(f"k={k}  -L'/L(1,lambda^k) = {v}   feq-check = {chk}  root number = {eps}", flush=True)
    # cross-check k=1 against the elliptic curve 32a
    E = pari.ellinit([0, 0, 0, -1, 0])
    LE = pari.lfuncreate(E)
    print("32a: -L'/L at s=3/2 (arith) =", -pari.lfun(LE, pari("3/2"), 1) / pari.lfun(LE, pari("3/2")))
    print("base (k=0 part) =", base, "  L'/L(1,chi_-4) =", ldchi)
    out = {"base": str(base)}
    for M in (2, 3, 4, 6, 8):
        if M > Mmax:
            continue
        f0 = base + sum(2 * (1 - pari(k) / M) * vals[k] for k in range(1, M))
        out[f"f0_M{M}"] = str(f0)
        print(f"M={M}: f0 = {f0}")
    json.dump(out, open("fejer_constants.json", "w"), indent=1)
