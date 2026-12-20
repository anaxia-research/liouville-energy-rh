"""Constants and coefficient data for the symmetric-power energies of Theorem (symmetric-power energy).

For E without CM and M >= 2:  F_M(s) = -sum_{k<M} c_{M,k} L'/L(s, Sym^k E),
c_{M,k} = 2/M (k <= M-2), 1/M (k = M-1), c_{2,0} = 1.
f_M = -c_{M,0} gamma_0 + sum_{k=1}^{M-1} c_{M,k} (-L'/L)(1, Sym^k E)   (analytic normalisation).
Writes ap_<label>.bin (int32 a_p for the primes up to Y, in order) and sym_<label>.json.
Usage: python3 sym_constants.py label a1,a2,a3,a4,a6 Y Kmax
"""
import sys, json, array
import cypari2
pari = cypari2.Pari(); pari.allocatemem(4 * 10**9); pari.set_real_precision(40)
label, coef, Y, Kmax = sys.argv[1], [int(c) for c in sys.argv[2].split(',')], int(float(sys.argv[3])), int(sys.argv[4])
E = pari.ellinit(coef)
N = int(pari.ellglobalred(E)[0])

def cMk(M, k):
    if M == 2:
        return [1.0, 0.5][k]
    return 2.0 / M if k <= M - 2 else 1.0 / M

out = {"label": label, "N": N, "curve": coef, "sym": {}}
for k in range(1, Kmax + 1):
    L = pari.lfunsympow(E, k)
    chk = int(pari.lfuncheckfeq(L))
    s = pari(f"1+{k}/2")
    oz = int(pari.lfunorderzero(L))
    ld = -pari.lfun(L, s, 1) / pari.lfun(L, s)
    out["sym"][k] = {"feq": chk, "mld1": str(ld), "ord_centre": oz}
    print(label, "Sym^%d" % k, "feq", chk, "-L'/L(1) =", ld, "order at centre", oz, flush=True)
g0 = pari("Euler")
for M in (2, 3, 4, 6):
    if M - 1 > Kmax:
        continue
    f = -cMk(M, 0) * g0 + sum(cMk(M, k) * pari(out["sym"][k]["mld1"]) for k in range(1, M))
    bias = 4 * sum(cMk(M, k) * out["sym"][k]["ord_centre"] for k in range(1, M))
    out["f_M%d" % M] = str(f)
    out["bias_M%d" % M] = bias
    print(label, "M=%d" % M, "f =", f, " predicted centre offset of G/sqrt(y):", bias, flush=True)
# bad primes
bad = [int(q) for q in pari.ellglobalred(E)[1][0]] if False else [int(q) for q in pari.factor(N)[0]]
out["bad"] = {str(q): int(pari.ellap(E, q)) for q in bad}
json.dump(out, open(f"sym_{label}.json", "w"), indent=1)
# a_p for all primes up to Y
v = pari(f"(E)->my(Y={Y}, v=vectorsmall(primepi(Y)), i=0); forprime(p=2, Y, i++; v[i]=ellap(E,p)); v")(E)
arr = array.array('i', [int(x) for x in v])
arr.tofile(open(f"ap_{label}.bin", "wb"))
print(label, "a_p written:", len(arr), flush=True)
