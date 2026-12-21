/* Symmetric-power energies G^Sym_M(y) of an elliptic curve E without CM.
 *
 * b(p^j) = log p * F_M(j theta_p),  cos theta_p = a_p/(2 sqrt p)   (p good),
 * b(q^j) = log q * sum_{k<M} c_{M,k} (a_q q^{-1/2})^{kj}          (q multiplicative),
 * F_M(t) = 1 + 2 sum_{k<M} (1-k/M) cos(kt) = sum_k c_{M,k} U_k(cos t),
 * S(y) = sum_{n<=y} b(n)(y/n - 1),  G(y) = S(y) - c0 y log y - (f - c0) y.
 * Usage: sym_energy ap.bin Y nbad q1 aq1 [...] nM M1 f1 [M2 f2 ...]
 * Writes sym_samples.txt (y, G_M(y)/sqrt(y) for each M), prints extremes per decade.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef long double LD;
#define MAXM 8
static int nM, Ms[MAXM]; static LD fs[MAXM], c0s[MAXM];
static int nbad; static uint64_t badq[8]; static int bada[8];

static LD cMk(int M, int k) { if (M == 2) return k == 0 ? 1.0L : 0.5L; return k <= M - 2 ? 2.0L / M : 1.0L / M; }
static LD fejer(int M, LD t) { LD s = 1; for (int k = 1; k < M; k++) s += 2.0L * (1.0L - (LD)k / M) * cosl(k * t); return s; }

typedef struct { uint64_t n, p; int j; LD th; int bad; int aq; } Ev;
static Ev *heap; static int hn = 0, hcap = 0;
static void hpush(Ev e) { if (hn == hcap) { hcap = hcap ? 2 * hcap : 1024; heap = realloc(heap, hcap * sizeof(Ev)); }
    int i = hn++; heap[i] = e; while (i > 0) { int p = (i - 1) / 2; if (heap[p].n <= heap[i].n) break; Ev t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; } }
static Ev hpop(void) { Ev top = heap[0]; heap[0] = heap[--hn]; int i = 0;
    for (;;) { int l = 2 * i + 1, r = l + 1, m = i; if (l < hn && heap[l].n < heap[m].n) m = l; if (r < hn && heap[r].n < heap[m].n) m = r;
        if (m == i) break; Ev t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; } return top; }

static LD A[MAXM], Ac[MAXM], Bs[MAXM], Bc[MAXM], gmax[MAXM][32], gmin[MAXM][32];
static LD nexts, sfac, lastn = 1; static double Ymax; static FILE *out;
static void kahan(LD *s, LD *c, LD x) { LD y = x - *c; LD t = *s + y; *c = (t - *s) - y; *s = t; }
static LD Gv(int m, LD y) { return y * A[m] - Bs[m] - c0s[m] * y * logl(y) - (fs[m] - c0s[m]) * y; }
static void track(int m, LD y) { if (y < 1000) return; int d = (int)floorl(log10l(y)); LD g = Gv(m, y) / sqrtl(y);
    if (g > gmax[m][d]) gmax[m][d] = g; if (g < gmin[m][d]) gmin[m][d] = g; }
static void gap(LD lo, LD hi) {
    for (int m = 0; m < nM; m++) { track(m, lo); LD ys = expl((A[m] - fs[m]) / c0s[m]); if (ys > lo && ys < hi) track(m, ys); track(m, hi); }
    while (nexts < hi && nexts <= Ymax) { if (nexts >= lo) { fprintf(out, "%.6Le", nexts);
            for (int m = 0; m < nM; m++) fprintf(out, " %.8Le", Gv(m, nexts) / sqrtl(nexts)); fprintf(out, "\n"); }
        nexts *= sfac; }
}
static void event(uint64_t n, LD lp, LD th, int bad, int aq, int j, uint64_t p) {
    gap(lastn, (LD)n);
    for (int m = 0; m < nM; m++) {
        LD b;
        if (bad) { b = 0; LD x = powl((LD)aq / sqrtl((LD)p), (LD)j);
            for (int k = 0; k < Ms[m]; k++) b += cMk(Ms[m], k) * powl(x, (LD)k);
            b *= lp; }
        else b = lp * fejer(Ms[m], j * th);
        kahan(&A[m], &Ac[m], b / (LD)n); kahan(&Bs[m], &Bc[m], b);
    }
    lastn = (LD)n;
}
int main(int argc, char **argv) {
    int ai = 1; const char *apfile = argv[ai++]; Ymax = atof(argv[ai++]);
    nbad = atoi(argv[ai++]); for (int i = 0; i < nbad; i++) { badq[i] = strtoull(argv[ai++], 0, 10); bada[i] = atoi(argv[ai++]); }
    nM = atoi(argv[ai++]); for (int m = 0; m < nM; m++) { Ms[m] = atoi(argv[ai++]); fs[m] = strtold(argv[ai++], 0); c0s[m] = cMk(Ms[m], 0); }
    for (int m = 0; m < nM; m++) for (int d = 0; d < 32; d++) { gmax[m][d] = -1e30L; gmin[m][d] = 1e30L; }
    FILE *fa = fopen(apfile, "rb"); fseek(fa, 0, SEEK_END); long nb = ftell(fa); fseek(fa, 0, SEEK_SET);
    long np = nb / 4; int32_t *ap = malloc(nb); if (fread(ap, 4, np, fa) != (size_t)np) return 1; fclose(fa);
    uint64_t Y = (uint64_t)Ymax; uint8_t *comp = calloc(Y / 16 + 2, 1);
    for (uint64_t i = 3; i * i <= Y; i += 2) if (!(comp[i / 16] & (1 << ((i / 2) % 8))))
        for (uint64_t j = i * i; j <= Y; j += 2 * i) comp[j / 16] |= (1 << ((j / 2) % 8));
    out = fopen("sym_samples.txt", "w"); nexts = 100; sfac = powl(10.0L, 1.0L / 400.0L);
    long idx = 0;
    for (uint64_t p = 2; p <= Y; p = (p == 2 ? 3 : p + 2)) {
        if (p > 2 && (comp[p / 16] & (1 << ((p / 2) % 8)))) continue;
        if (idx >= np) break;
        int a = ap[idx++];
        while (hn > 0 && heap[0].n < p) { Ev e = hpop(); event(e.n, logl((LD)e.p), e.th, e.bad, e.aq, e.j, e.p);
            if (e.n <= Y / e.p) { e.n *= e.p; e.j++; hpush(e); } }
        int isbad = 0, aq = 0; for (int i = 0; i < nbad; i++) if (badq[i] == p) { isbad = 1; aq = bada[i]; }
        LD th = 0; if (!isbad) { LD c = (LD)a / (2.0L * sqrtl((LD)p)); if (c > 1) c = 1; if (c < -1) c = -1; th = acosl(c); }
        event(p, logl((LD)p), th, isbad, aq, 1, p);
        if (p <= Y / p) { Ev e = { p * p, p, 2, th, isbad, aq }; hpush(e); }
    }
    while (hn > 0) { Ev e = hpop(); event(e.n, logl((LD)e.p), e.th, e.bad, e.aq, e.j, e.p); if (e.n <= Y / e.p) { e.n *= e.p; e.j++; hpush(e); } }
    gap(lastn, (LD)Y); fclose(out);
    printf("primes used %ld\n", idx);
    for (int m = 0; m < nM; m++) { printf("M=%d f=%.12Lf\n", Ms[m], fs[m]);
        for (int d = 3; d < 32; d++) if (gmax[m][d] > -1e29L) printf("  decade 1e%d: max %9.4Lf  min %9.4Lf\n", d, gmax[m][d], gmin[m][d]); }
    return 0;
}
