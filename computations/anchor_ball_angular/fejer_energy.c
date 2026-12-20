/* Fejer angular energies of Q(i).
 *
 * For a prime ideal P of Z[i] coprime to 2 with primary generator pi (a odd, b even,
 * a+b = 1 mod 4) let theta_P = arg pi.  For M >= 1 put
 *   F_M(t) = sum_{|k|<M} (1-|k|/M) e^{ikt} = (1/M) (sin(Mt/2)/sin(t/2))^2 >= 0,
 *   B_M(n) = sum_{P^j : N(P^j) = n} log N(P) F_M(j theta_P)       (>= 0),
 *   S_M(y) = sum_{n<=y} B_M(n) (y/n - 1),
 *   G_M(y) = S_M(y) - y log y - (f0(M) - 1) y.
 * Split p = 1 mod 4: two ideals with angles +-theta, B(p^j) = 2 log p F_M(j theta).
 * Inert p = 3 mod 4: P = (p), N = p^2, primary generator -p, angle pi: B(p^{2j}) = 2 log p F_M(j pi).
 * Output: G_M(y)/sqrt(y) on a logarithmic grid, and the running extremes per decade.
 * Usage: fejer_energy Ymax nM M1 f0_1 M2 f0_2 ...
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAXM 8
typedef long double LD;

static int nM; static int Ms[MAXM]; static LD f0s[MAXM];

static LD fejer(int M, LD t) {
    LD s = 1.0L;
    for (int k = 1; k < M; k++) s += 2.0L * (1.0L - (LD)k / M) * cosl(k * t);
    return s;
}

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (unsigned __int128)a * b % m; }
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}

/* primary generator a+bi of a prime above p = 1 mod 4 */
static void primary(uint64_t p, int64_t *ra, int64_t *rb) {
    uint64_t x = 0;
    for (uint64_t c = 2;; c++) {
        x = powmod(c, (p - 1) / 4, p);
        if (mulmod(x, x, p) == p - 1) break;
    }
    uint64_t r0 = p, r1 = x, lim = (uint64_t)sqrtl((LD)p);
    while (r1 > lim) { uint64_t t = r0 % r1; r0 = r1; r1 = t; }
    int64_t a = (int64_t)r1;
    int64_t b2 = (int64_t)p - a * a;
    int64_t b = (int64_t)llroundl(sqrtl((LD)b2));
    if (b * b != b2) { fprintf(stderr, "cornacchia fail %llu\n", (unsigned long long)p); exit(1); }
    if (a % 2 == 0) { int64_t t = a; a = b; b = t; }
    /* now a odd, b even; choose sign of a so that a+b = 1 mod 4 */
    if ((((a + b) % 4) + 4) % 4 != 1) a = -a;
    *ra = a; *rb = b;
}

/* heap of prime-power events */
typedef struct { uint64_t n; uint64_t p; int j; int inert; LD theta; } Ev;
static Ev *heap; static int hn = 0, hcap = 0;
static void hpush(Ev e) {
    if (hn == hcap) { hcap = hcap ? 2 * hcap : 1024; heap = realloc(heap, hcap * sizeof(Ev)); }
    int i = hn++; heap[i] = e;
    while (i > 0) { int p = (i - 1) / 2; if (heap[p].n <= heap[i].n) break; Ev t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; }
}
static Ev hpop(void) {
    Ev top = heap[0]; heap[0] = heap[--hn];
    int i = 0;
    for (;;) { int l = 2 * i + 1, r = l + 1, m = i;
        if (l < hn && heap[l].n < heap[m].n) m = l;
        if (r < hn && heap[r].n < heap[m].n) m = r;
        if (m == i) break; Ev t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; }
    return top;
}

/* state */
static LD A[MAXM], Ac[MAXM], Bs[MAXM], Bc[MAXM];     /* Kahan sums of B/n and B */
static LD gmax[MAXM][32], gmin[MAXM][32];
static double Ymax;
static LD nextsample; static LD sampfac; static FILE *out;

static void kahan(LD *s, LD *c, LD x) { LD y = x - *c; LD t = *s + y; *c = (t - *s) - y; *s = t; }

static LD Gval(int m, LD y) { return y * A[m] - Bs[m] - y * logl(y) - (f0s[m] - 1.0L) * y; }

static void track(int m, LD y) {
    if (y < 1000) return;
    int d = (int)floorl(log10l(y));
    LD g = Gval(m, y) / sqrtl(y);
    if (g > gmax[m][d]) gmax[m][d] = g;
    if (g < gmin[m][d]) gmin[m][d] = g;
}

/* handle the gap [lo, hi) before the next event at hi */
static void gap(LD lo, LD hi) {
    for (int m = 0; m < nM; m++) {
        track(m, lo);
        LD ys = expl(A[m] - f0s[m]);  /* critical point of G on the gap */
        if (ys > lo && ys < hi) track(m, ys);
        track(m, hi);
    }
    while (nextsample < hi && nextsample <= Ymax) {
        if (nextsample >= lo) {
            fprintf(out, "%.6Le", nextsample);
            for (int m = 0; m < nM; m++) fprintf(out, " %.8Le", Gval(m, nextsample) / sqrtl(nextsample));
            fprintf(out, "\n");
        }
        nextsample *= sampfac;
    }
}

static LD lastn = 1.0L;
static void event(uint64_t n, LD lp, LD ang) {
    gap(lastn, (LD)n);
    for (int m = 0; m < nM; m++) {
        LD b = 2.0L * lp * fejer(Ms[m], ang);
        kahan(&A[m], &Ac[m], b / (LD)n);
        kahan(&Bs[m], &Bc[m], b);
    }
    lastn = (LD)n;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    Ymax = atof(argv[1]); nM = atoi(argv[2]);
    for (int m = 0; m < nM; m++) { Ms[m] = atoi(argv[3 + 2 * m]); f0s[m] = strtold(argv[4 + 2 * m], NULL); }
    for (int m = 0; m < nM; m++) for (int d = 0; d < 32; d++) { gmax[m][d] = -1e30L; gmin[m][d] = 1e30L; }
    out = fopen("fejer_samples.txt", "w");
    nextsample = 100.0L; sampfac = powl(10.0L, 1.0L / 400.0L);
    uint64_t Y = (uint64_t)Ymax;
    /* odd-only bit sieve */
    uint64_t nbits = Y / 2 + 1;
    uint8_t *comp = calloc(nbits / 8 + 1, 1);
    for (uint64_t i = 3; i * i <= Y; i += 2)
        if (!(comp[i / 2 / 8] & (1 << ((i / 2) % 8))))
            for (uint64_t j = i * i; j <= Y; j += 2 * i) comp[j / 2 / 8] |= (1 << ((j / 2) % 8));
    uint64_t sq = (uint64_t)sqrtl((LD)Y);
    long long nsplit = 0, ninert = 0;
    for (uint64_t p = 3; p <= Y; p += 2) {
        if (comp[p / 2 / 8] & (1 << ((p / 2) % 8))) continue;
        while (hn > 0 && heap[0].n < p) {
            Ev e = hpop();
            LD lp = logl((LD)e.p);
            LD ang = e.inert ? (LD)e.j * M_PI : (LD)e.j * e.theta;
            event(e.n, lp, ang);
            /* next power */
            if (e.inert) { if (e.n <= Y / (e.p * e.p)) { e.n *= e.p * e.p; e.j++; hpush(e); } }
            else { if (e.n <= Y / e.p) { e.n *= e.p; e.j++; hpush(e); } }
        }
        if (p % 4 == 1) {
            int64_t a, b; primary(p, &a, &b);
            LD th = atan2l((LD)b, (LD)a);
            event(p, logl((LD)p), th);
            nsplit++;
            if (p <= Y / p) { Ev e = { p * p, p, 2, 0, th }; hpush(e); }
        } else {
            ninert++;
            if (p <= sq && p * p <= Y) { Ev e = { p * p, p, 1, 1, 0 }; hpush(e); }
        }
    }
    while (hn > 0) { Ev e = hpop(); LD lp = logl((LD)e.p);
        LD ang = e.inert ? (LD)e.j * M_PI : (LD)e.j * e.theta; event(e.n, lp, ang);
        if (e.inert) { if (e.n <= Y / (e.p * e.p)) { e.n *= e.p * e.p; e.j++; hpush(e); } }
        else { if (e.n <= Y / e.p) { e.n *= e.p; e.j++; hpush(e); } } }
    gap(lastn, (LD)Y);
    fclose(out);
    printf("split primes %lld, inert primes %lld\n", nsplit, ninert);
    for (int m = 0; m < nM; m++) {
        printf("M=%d f0=%.12Lf\n", Ms[m], f0s[m]);
        for (int d = 3; d < 32; d++) if (gmax[m][d] > -1e29L)
            printf("  decade 1e%d: max G/sqrt(y) = %9.4Lf   min = %9.4Lf\n", d, gmax[m][d], gmin[m][d]);
    }
    return 0;
}
