/* kbox.c -- ball-arithmetic (FLINT/Arb) evaluation of the hypotheses of Theorem "The strip above a height"
   (the box above a height) for an elliptic curve E over Q (conductor from KBOX_N, a_p from a file): the side conditions and the cell condition
       e^{-ya (L - 7/(12T))} U(ya, yb) < Delta^-(ya)
   on cells obtained by halving [y0, Y_t].  It evaluates the same expressions as box_above_height.py and
   split_window_bound.py of Supplementary Files S19 and S17, with every number carried as a ball.

   Inputs: a_p for every prime p <= 10^7 from a file (PARI/GP ellap); a_n for n <= 10^5 by multiplicativity.
   usage: KBOX_N=N kboxE tnum tden y2num y2den epsnum epsden n1 Lnum Lden apfile
          (t = tnum/tden, y0^2 = y2num/y2den, eps = epsnum/epsden, L = Lnum/Lden) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpz_poly.h>
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>

#define PR 128
#define MMAX 10000000L
#define N0 100000L
static long *avals;            /* a_n, 1 <= n <= MMAX */
static long *primes, *aps; static slong npr;
static arb_ptr logp, sqrtp, logn;
static arb_t pi, t, L, T, eps, v, s, Y, h, b, pt, kappa, cT, mup, W, Zb, Lp;
static slong n1;

static long NCOND = 11;          /* conductor, from the environment variable KBOX_N */
static const char *APF = NULL;    /* file with lines "p a_p" for every prime p <= 10^7 */
static void make_an(void)
{   /* a_p from the file; a_n for n <= N0 by multiplicativity and the Hecke recursion */
    slong k, n;
    FILE *f = fopen(APF, "r"); if (!f) { printf("no a_p file\n"); exit(1); }
    primes = malloc(700000 * sizeof(long)); aps = malloc(700000 * sizeof(long)); npr = 0;
    long p, a;
    while (fscanf(f, "%ld %ld", &p, &a) == 2) { if (npr >= 700000) { printf("too many primes\n"); exit(1); } primes[npr] = p; aps[npr] = a; npr++; }
    fclose(f);
    /* the file must list exactly the primes up to 10^7, in order */
    {
        char *sv = calloc(MMAX + 1, 1); slong c = 0;
        for (n = 2; n <= MMAX; n++) if (!sv[n]) { if (c >= npr || primes[c] != n) { printf("prime list mismatch at %ld\n", (long) n); exit(1); } c++; for (k = 2 * n; k <= MMAX; k += n) sv[k] = 1; }
        if (c != npr) { printf("prime count mismatch\n"); exit(1); }
        free(sv);
    }
    avals = calloc(N0 + 1, sizeof(long)); avals[1] = 1;
    long *spf = calloc(N0 + 1, sizeof(long));
    for (n = 2; n <= N0; n++) if (!spf[n]) for (k = n; k <= N0; k += n) if (!spf[k]) spf[k] = n;
    long *apsm = calloc(N0 + 1, sizeof(long));
    for (k = 0; k < npr && primes[k] <= N0; k++) apsm[primes[k]] = aps[k];
    for (n = 2; n <= N0; n++)
    {
        long q = spf[n], m = n, pk = 1, e = 0;
        while (m % q == 0) { m /= q; pk *= q; e++; }
        if (m > 1) { avals[n] = avals[m] * avals[pk]; continue; }
        /* n = q^e is a prime power */
        long ap = apsm[q];
        if (e == 1) avals[n] = ap;
        else if (NCOND % q == 0) avals[n] = ap * avals[n / q];
        else avals[n] = ap * avals[n / q] - q * avals[n / q / q];
    }
    free(spf); free(apsm);
    logp = _arb_vec_init(npr); sqrtp = _arb_vec_init(npr); logn = _arb_vec_init(N0 + 1);
    #pragma omp parallel for
    for (k = 0; k < npr; k++) { arb_log_ui(logp + k, primes[k], PR); arb_sqrt_ui(sqrtp + k, primes[k], PR); }
    #pragma omp parallel for
    for (n = 1; n <= N0; n++) arb_log_ui(logn + n, n, PR);
}

static void Phibar(arb_t r, const arb_t z)
{ arb_t x; arb_init(x); arb_sqrt_ui(x, 2, PR); arb_div(x, z, x, PR); arb_hypgeom_erfc(r, x, PR); arb_mul_2exp_si(r, r, -1); arb_clear(x); }

/* sum_{p>P} p^{-a} <= 1.25506 a P^{1-a} / ((a-1) log P),  P = 10^7 */
static void prime_tail(arb_t r, const arb_t a)
{
    arb_t x, lp, c; arb_init(x); arb_init(lp); arb_init(c);
    arb_log_ui(lp, MMAX, PR); arb_sub_ui(x, a, 1, PR);
    if (!arb_is_positive(x)) { printf("prime_tail: a <= 1\n"); exit(1); }
    arb_neg(r, x); arb_mul(r, r, lp, PR); arb_exp(r, r, PR);          /* P^{1-a} */
    arb_mul(r, r, a, PR); arb_div(r, r, x, PR); arb_div(r, r, lp, PR);
    arb_set_ui(c, 125506); arb_div_ui(c, c, 100000, PR); arb_mul(r, r, c, PR);
    arb_clear(x); arb_clear(lp); arb_clear(c);
}

/* upper bound for Z(sig) = sum |a_n| n^{-sig}, sig > 3/2 (Lemma "The Euler product"(ii)) */
#define NCACHE 4096
static arb_struct ck[NCACHE], cv[NCACHE]; static int ncache = 0;
static void Zfun(arb_t res, const arb_t sig)
{
    int i; for (i = 0; i < ncache; i++) if (arb_equal(ck + i, sig)) { arb_set(res, cv + i); return; }
    arb_t logZ, x; arb_init(logZ); arb_init(x);
    arb_set_d(x, 1.5); arb_sub(x, sig, x, PR); if (!arb_is_positive(x)) { printf("Z: sig <= 3/2\n"); exit(1); }
    int nth = omp_get_max_threads(); arb_ptr part = _arb_vec_init(nth);
    #pragma omp parallel
    {
        int me = omp_get_thread_num(); slong k, j;
        arb_t q, r, tot, qk, u; fmpz_t a0, a1, a2; arb_init(q); arb_init(r); arb_init(tot); arb_init(qk); arb_init(u); fmpz_init(a0); fmpz_init(a1); fmpz_init(a2);
        #pragma omp for schedule(static)
        for (k = 0; k < npr; k++)
        {
            long p = primes[k], ap = aps[k];
            arb_mul(q, sig, logp + k, PR); arb_neg(q, q); arb_exp(q, q, PR);       /* p^{-sig} */
            arb_mul(r, q, sqrtp + k, PR);                                          /* p^{1/2-sig} */
            if (p < 1000)
            {
                fmpz_one(a0); fmpz_set_si(a1, ap);
                arb_mul_si(tot, q, labs(ap), PR); arb_add_ui(tot, tot, 1, PR); arb_set(qk, q);
                for (j = 2; j < 200; j++)
                {
                    fmpz_mul_si(a2, a1, ap); if (NCOND % p != 0) fmpz_submul_ui(a2, a0, p);
                    fmpz_set(a0, a1); fmpz_set(a1, a2);
                    arb_mul(qk, qk, q, PR); fmpz_abs(a2, a2); arb_mul_fmpz(u, qk, a2, PR); arb_add(tot, tot, u, PR);
                }
                arb_pow_ui(u, r, 200, PR); arb_mul_ui(u, u, 201, PR);
                arb_sub_ui(qk, r, 1, PR); arb_mul(qk, qk, qk, PR); arb_div(u, u, qk, PR); arb_add(tot, tot, u, PR);
            }
            else
            {
                arb_mul_si(tot, q, labs(ap), PR); arb_add_ui(tot, tot, 1, PR);
                arb_mul(u, q, q, PR); arb_mul_si(u, u, labs(ap * ap - p), PR); arb_add(tot, tot, u, PR);
                arb_pow_ui(u, r, 3, PR); arb_mul_2exp_si(u, u, 2);
                arb_sub_ui(qk, r, 1, PR); arb_mul(qk, qk, qk, PR); arb_div(u, u, qk, PR); arb_add(tot, tot, u, PR);
            }
            arb_log(tot, tot, PR); arb_add(part + me, part + me, tot, PR);
        }
        arb_clear(q); arb_clear(r); arb_clear(tot); arb_clear(qk); arb_clear(u); fmpz_clear(a0); fmpz_clear(a1); fmpz_clear(a2);
    }
    for (i = 0; i < nth; i++) arb_add(logZ, logZ, part + i, PR);
    _arb_vec_clear(part, nth);
    /* primes > 10^7: 2 varpi(a) / (1 - P^{-a}),  a = sig - 1/2 */
    arb_t a, pt_, d; arb_init(a); arb_init(pt_); arb_init(d);
    arb_set_d(a, 0.5); arb_sub(a, sig, a, PR); prime_tail(pt_, a);
    arb_log_ui(d, MMAX, PR); arb_mul(d, d, a, PR); arb_neg(d, d); arb_exp(d, d, PR); arb_sub_ui(d, d, 1, PR); arb_neg(d, d);
    arb_div(pt_, pt_, d, PR); arb_mul_2exp_si(pt_, pt_, 1); arb_add(logZ, logZ, pt_, PR);
    arb_exp(res, logZ, PR);
    if (ncache < NCACHE) { arb_init(ck + ncache); arb_init(cv + ncache); arb_set(ck + ncache, sig); arb_set(cv + ncache, res); ncache++; }
    arb_clear(logZ); arb_clear(x); arb_clear(a); arb_clear(pt_); arb_clear(d);
}

/* lower bound for |F(s)| on Re s = mu > 3/2 (Lemma "The Euler product"(iii)) */
static void euler_low(arb_t res, const arb_t mu)
{
    int nth = omp_get_max_threads(), i; arb_ptr part = _arb_vec_init(nth);
    #pragma omp parallel
    {
        int me = omp_get_thread_num(); slong k; arb_t q, u, loc; arb_init(q); arb_init(u); arb_init(loc);
        #pragma omp for schedule(static)
        for (k = 0; k < npr; k++)
        {
            arb_mul(q, mu, logp + k, PR); arb_neg(q, q); arb_exp(q, q, PR);
            arb_mul_si(loc, q, labs(aps[k]), PR); arb_add_ui(loc, loc, 1, PR);
            if (NCOND % primes[k] != 0) { arb_mul(u, q, q, PR); arb_mul_ui(u, u, primes[k], PR); arb_add(loc, loc, u, PR); }
            arb_log(loc, loc, PR); arb_add(part + me, part + me, loc, PR);
        }
        arb_clear(q); arb_clear(u); arb_clear(loc);
    }
    arb_t sum, a, x; arb_init(sum); arb_init(a); arb_init(x);
    for (i = 0; i < nth; i++) arb_add(sum, sum, part + i, PR);
    arb_set_d(a, 0.5); arb_sub(a, mu, a, PR); prime_tail(x, a); arb_mul_2exp_si(x, x, 1); arb_add(sum, sum, x, PR);
    arb_mul_2exp_si(a, a, 1); prime_tail(x, a); arb_add(sum, sum, x, PR);
    arb_neg(sum, sum); arb_exp(res, sum, PR);
    _arb_vec_clear(part, nth); arb_clear(sum); arb_clear(a); arb_clear(x);
}

static void partial(arb_t res, const arb_t sig)
{
    slong n; arb_t u; arb_init(u); arb_zero(res);
    for (n = 1; n <= N0; n++) if (avals[n]) { arb_mul(u, sig, logn + n, PR); arb_neg(u, u); arb_exp(u, u, PR); arb_mul_si(u, u, labs(avals[n]), PR); arb_add(res, res, u, PR); }
    arb_clear(u);
}

/* sum_{n>m} |a_n| n^{-sig} for any m >= N0 (m given through a lower bound mlow >= N0 of it), sig > 3/2 */
static void tailZ(arb_t res, const arb_t sig, const arb_t mlow)
{
    arb_t al, x, y, lm; arb_init(al); arb_init(x); arb_init(y); arb_init(lm);
    arb_set_d(al, 0.5); arb_sub(al, sig, al, PR);                        /* alpha = sig - 1/2 */
    arb_sub_ui(x, al, 1, PR); if (!arb_is_positive(x)) { printf("tailZ: alpha <= 1\n"); exit(1); }
    arb_log(lm, mlow, PR);
    arb_add_ui(y, lm, 1, PR); arb_div(y, y, x, PR); arb_mul(res, x, x, PR); arb_inv(res, res, PR); arb_add(y, y, res, PR);
    arb_neg(res, x); arb_mul(res, res, lm, PR); arb_exp(res, res, PR); arb_mul(res, res, y, PR); arb_mul(res, res, al, PR);
    Zfun(x, sig); partial(y, sig); arb_sub(x, x, y, PR);
    arb_min(res, res, x, PR);
    arb_clear(al); arb_clear(x); arb_clear(y); arb_clear(lm);
}

/* bound for sum_{n>N0} |a_n| b_n at centre mu (> b) */
static void tailD(arb_t res, const arb_t mu)
{
    arb_t lstar, l, l2, x, y, m, ln0; arb_init(lstar); arb_init(l); arb_init(l2); arb_init(x); arb_init(y); arb_init(m); arb_init(ln0);
    arb_sub(x, mu, b, PR); if (!arb_is_positive(x)) { printf("tailD: mu <= b\n"); exit(1); }
    arb_div(lstar, x, v, PR); arb_log_ui(ln0, N0, PR); arb_set(l, ln0); arb_zero(res);
    while (!arb_ge(l, lstar))
    {
        arb_add_ui(l2, l, 2, PR); int last = !arb_lt(l2, lstar); if (last) arb_set(l2, lstar);
        /* n with l < log n <= l2: b_n <= n^{-(mu - v l2/2)}; n > max(N0, floor(e^l)) */
        arb_exp(m, l, PR); arb_floor(m, m, PR); { arf_t lo; arf_init(lo); arb_get_lbound_arf(lo, m, PR); arb_set_arf(m, lo); arb_floor(m, m, PR); arf_clear(lo); }
        arb_set_ui(x, N0); arb_max(m, m, x, PR);
        arb_mul(x, v, l2, PR); arb_mul_2exp_si(x, x, -1); arb_sub(x, mu, x, PR);
        tailZ(y, x, m); arb_add(res, res, y, PR);
        if (last) break;
        arb_set(l, l2);
    }
    arb_exp(m, lstar, PR); arb_floor(m, m, PR); { arf_t lo; arf_init(lo); arb_get_lbound_arf(lo, m, PR); arb_set_arf(m, lo); arb_floor(m, m, PR); arf_clear(lo); }
    arb_set_ui(x, N0); arb_max(m, m, x, PR);
    tailZ(y, b, m);
    arb_sub(x, mu, b, PR); arb_mul(x, x, x, PR); arb_div(x, x, t, PR); arb_neg(x, x); arb_exp(x, x, PR);
    arb_mul(y, y, x, PR); arb_add(res, res, y, PR);
    arb_clear(lstar); arb_clear(l); arb_clear(l2); arb_clear(x); arb_clear(y); arb_clear(m); arb_clear(ln0);
}

/* C0, QA, DA at centre mu */
static void sums(arb_t C0, arb_t QA, arb_t DA, const arb_t mu)
{
    slong n; arb_t w, x, z, lam, be; arb_init(w); arb_init(x); arb_init(z); arb_init(lam); arb_init(be);
    arb_zero(C0); arb_zero(QA); arb_zero(DA);
    for (n = 2; n <= n1; n++) if (avals[n])
    {
        arb_mul(x, logn + n, logn + n, PR); arb_mul(x, x, v, PR); arb_mul_2exp_si(x, x, -1);
        arb_submul(x, mu, logn + n, PR); arb_exp(w, x, PR); arb_mul_si(w, w, labs(avals[n]), PR);
        arb_add(C0, C0, w, PR);
        arb_mul(z, v, logn + n, PR); arb_sub(z, mu, z, PR); arb_sub(z, z, b, PR); arb_div(z, z, s, PR);
        Phibar(x, z); arb_addmul(QA, w, x, PR);
    }
    arb_sub(z, mu, b, PR); arb_div(z, z, s, PR); Phibar(x, z); arb_add(QA, QA, x, PR);
    arb_t c; arb_init(c); arb_sub(c, mu, b, PR); arb_div(c, c, v, PR);      /* (mu-b)/v */
    arb_t zero; arb_init(zero);
    for (n = n1 + 1; n <= N0; n++) if (avals[n])
    {
        arb_sub(lam, logn + n, c, PR); arb_max(lam, lam, zero, PR); arb_min(lam, lam, logn + n, PR);
        arb_sub(be, lam, logn + n, PR);
        arb_mul(x, be, be, PR); arb_mul(x, x, v, PR); arb_mul_2exp_si(x, x, -1);
        arb_sub(z, mu, b, PR); arb_addmul(x, lam, z, PR); arb_submul(x, mu, logn + n, PR);
        arb_exp(x, x, PR); arb_mul_si(x, x, labs(avals[n]), PR); arb_add(DA, DA, x, PR);
    }
    tailD(x, mu); arb_add(DA, DA, x, PR);
    arb_clear(w); arb_clear(x); arb_clear(z); arb_clear(lam); arb_clear(be); arb_clear(c); arb_clear(zero);
}

static void heat_tail(arb_t res, const arb_t mu)
{
    slong n; arb_t x, y, m; arb_init(x); arb_init(y); arb_init(m); arb_zero(res);
    for (n = 2; n <= n1; n++) if (avals[n])
    {
        arb_mul(x, logn + n, logn + n, PR); arb_mul(x, x, v, PR); arb_mul_2exp_si(x, x, -1); arb_expm1(x, x, PR);
        arb_mul(y, mu, logn + n, PR); arb_neg(y, y); arb_exp(y, y, PR); arb_mul(x, x, y, PR);
        arb_mul_si(x, x, labs(avals[n]), PR); arb_add(res, res, x, PR);
    }
    for (n = n1 + 1; n <= N0; n++) if (avals[n])
    { arb_mul(y, mu, logn + n, PR); arb_neg(y, y); arb_exp(y, y, PR); arb_mul_si(y, y, labs(avals[n]), PR); arb_add(res, res, y, PR); }
    arb_set_ui(m, N0); tailZ(x, mu, m); arb_add(res, res, x, PR);
    arb_clear(x); arb_clear(y); arb_clear(m);
}

/* Delta^-(y) of the paper */
static void delta_minus(arb_t res, const arb_t y)
{
    arb_t mu, C0, QA, DA, s1, m1, GA, x, z, RAo, RS, mA;
    arb_init(mu); arb_init(C0); arb_init(QA); arb_init(DA); arb_init(s1); arb_init(m1); arb_init(GA); arb_init(x); arb_init(z); arb_init(RAo); arb_init(RS); arb_init(mA);
    arb_mul_2exp_si(mu, y, -1); arb_add_ui(mu, mu, 1, PR); arb_add(mu, mu, h, PR);
    sums(C0, QA, DA, mu);
    arb_add(s1, b, mu, PR); arb_mul_2exp_si(s1, s1, -1);
    arb_sub(z, mu, b, PR); arb_div(z, z, s, PR); arb_mul_2exp_si(z, z, -1); Phibar(m1, z);
    Zfun(GA, s1); arb_add_ui(x, mup, 1, PR); arb_mul(x, x, x, PR); arb_mul(GA, GA, x, PR);
    arb_mul(x, s1, s1, PR); arb_mul(x, x, Zb, PR); arb_mul(x, x, m1, PR); arb_add(GA, GA, x, PR);
    arb_div(GA, GA, T, PR); arb_mul_2exp_si(GA, GA, 1);
    arb_add(RAo, QA, DA, PR); arb_add(RAo, RAo, GA, PR); arb_add(RAo, RAo, W, PR); arb_mul(RAo, RAo, kappa, PR);
    /* RS = kappa cT Zb exp(L(b-1) - t L^2/4 - L y/2) Phibar(-y/(2s)) */
    arb_sub_ui(x, b, 1, PR); arb_mul(x, x, L, PR); arb_mul(z, L, L, PR); arb_mul(z, z, t, PR); arb_mul_2exp_si(z, z, -2); arb_sub(x, x, z, PR);
    arb_mul(z, L, y, PR); arb_mul_2exp_si(z, z, -1); arb_sub(x, x, z, PR); arb_exp(RS, x, PR);
    arb_div(z, y, s, PR); arb_mul_2exp_si(z, z, -1); arb_neg(z, z); Phibar(x, z); arb_mul(RS, RS, x, PR);
    arb_mul(RS, RS, kappa, PR); arb_mul(RS, RS, cT, PR); arb_mul(RS, RS, Zb, PR);
    /* mA = max(1 - C0, E(mu) - heat_tail) */
    euler_low(mA, mu); heat_tail(x, mu); arb_sub(mA, mA, x, PR);
    arb_sub_ui(x, C0, 1, PR); arb_neg(x, x); arb_max(mA, mA, x, PR);
    arb_sub(res, mA, RAo, PR); arb_sub(res, res, RS, PR);
    arb_clear(mu); arb_clear(C0); arb_clear(QA); arb_clear(DA); arb_clear(s1); arb_clear(m1); arb_clear(GA); arb_clear(x); arb_clear(z); arb_clear(RAo); arb_clear(RS); arb_clear(mA);
}

/* U(ya, yb) of the paper */
static void Ufun(arb_t res, const arb_t ya, const arb_t yb)
{
    arb_t mu, C0, QA, DA, x, z, Sup, G; arb_init(mu); arb_init(C0); arb_init(QA); arb_init(DA); arb_init(x); arb_init(z); arb_init(Sup); arb_init(G);
    arb_mul_2exp_si(mu, yb, -1); arb_neg(mu, mu); arb_add_ui(mu, mu, 1, PR); arb_add(mu, mu, h, PR);
    sums(C0, QA, DA, mu);
    arb_mul_2exp_si(x, yb, -1); arb_add(x, x, b, PR); arb_sub_ui(x, x, 1, PR); arb_mul(x, x, L, PR);
    arb_mul(z, L, L, PR); arb_mul(z, z, t, PR); arb_mul_2exp_si(z, z, -2); arb_sub(x, x, z, PR); arb_exp(Sup, x, PR);
    arb_div(z, ya, s, PR); arb_mul_2exp_si(z, z, -1); Phibar(x, z); arb_mul(Sup, Sup, x, PR); arb_mul(Sup, Sup, cT, PR); arb_mul(Sup, Sup, Zb, PR);
    arb_add_ui(x, mup, 1, PR); arb_mul(x, x, x, PR); arb_mul(G, x, Zb, PR); arb_div(G, G, T, PR); arb_mul_2exp_si(G, G, 1);
    arb_add(x, Sup, QA, PR); arb_add(x, x, DA, PR); arb_add(x, x, G, PR); arb_add(x, x, W, PR); arb_mul(x, x, kappa, PR);
    arb_add(res, x, C0, PR); arb_add_ui(res, res, 1, PR);
    arb_clear(mu); arb_clear(C0); arb_clear(QA); arb_clear(DA); arb_clear(x); arb_clear(z); arb_clear(Sup); arb_clear(G);
}

static slong ncells = 0; static double minmargin = 1e300;
static int cells_ok(const arb_t ya, const arb_t yb, int depth)
{
    arb_t U, lhs, dm, m; arb_init(U); arb_init(lhs); arb_init(dm); arb_init(m);
    Ufun(U, ya, yb); arb_mul(lhs, ya, Lp, PR); arb_neg(lhs, lhs); arb_exp(lhs, lhs, PR); arb_mul(lhs, lhs, U, PR);
    delta_minus(dm, ya);
    int ok = arb_lt(lhs, dm);
    if (ok)
    {
        ncells++;
        double mg = 1.0 - arf_get_d(arb_midref(lhs), ARF_RND_NEAR) / arf_get_d(arb_midref(dm), ARF_RND_NEAR);
        if (mg < minmargin) minmargin = mg;
        printf("  cell y in [%.6f, %.6f]: lhs = %s  <  Delta^- = %s\n", arf_get_d(arb_midref(ya), ARF_RND_NEAR), arf_get_d(arb_midref(yb), ARF_RND_NEAR),
               arb_get_str(lhs, 12, 0), arb_get_str(dm, 12, 0));
    }
    else if (depth <= 16)
    {
        arb_add(m, ya, yb, PR); arb_mul_2exp_si(m, m, -1);
        ok = cells_ok(ya, m, depth + 1) && cells_ok(m, yb, depth + 1);
    }
    else printf("  FAIL at y = %.6f\n", arf_get_d(arb_midref(ya), ARF_RND_NEAR));
    arb_clear(U); arb_clear(lhs); arb_clear(dm); arb_clear(m);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc < 11) { printf("usage: KBOX_N=N kboxE tnum tden y2num y2den epsnum epsden n1 Lnum Lden apfile\n"); return 1; }
    if (getenv("KBOX_N")) NCOND = atol(getenv("KBOX_N")); APF = argv[10];
    arb_t y0, x, z; arb_init(y0); arb_init(x); arb_init(z);
    arb_init(pi); arb_init(t); arb_init(L); arb_init(T); arb_init(eps); arb_init(v); arb_init(s); arb_init(Y); arb_init(h); arb_init(b);
    arb_init(pt); arb_init(kappa); arb_init(cT); arb_init(mup); arb_init(W); arb_init(Zb); arb_init(Lp);
    arb_const_pi(pi, PR);
    arb_set_si(t, atol(argv[1])); arb_div_si(t, t, atol(argv[2]), PR);
    arb_set_si(y0, atol(argv[3])); arb_div_si(y0, y0, atol(argv[4]), PR); arb_sqrt(y0, y0, PR);
    arb_set_si(eps, atol(argv[5])); arb_div_si(eps, eps, atol(argv[6]), PR);
    n1 = atol(argv[7]);
    arb_set_si(L, atol(argv[8])); arb_div_si(L, L, atol(argv[9]), PR);
    make_an();
    printf("a_2..a_13: %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld;  primes up to 10^7: %ld\n", avals[2], avals[3], avals[4], avals[5], avals[6], avals[7], avals[8], avals[9], avals[10], avals[11], avals[12], avals[13], (long) npr);
    {   /* Hasse bound as a check of the series */
        slong k, bad = 0; for (k = 0; k < npr; k++) if ((double) aps[k] * aps[k] > 4.0 * primes[k]) bad++;
        printf("primes violating |a_p| <= 2 sqrt p: %ld\n", (long) bad); if (bad) return 1;
    }
    printf("conductor N = %ld, a_p from %s\n", NCOND, APF);
    /* parameters */
    arb_mul_2exp_si(v, t, -1); arb_sqrt(s, v, PR);
    arb_mul_2exp_si(x, t, 1); arb_sub_ui(x, x, 1, PR); arb_neg(x, x); arb_sqrt(Y, x, PR);
    arb_mul(h, t, L, PR); arb_mul_2exp_si(h, h, -1);
    arb_set_d(b, 1.5); arb_add(b, b, eps, PR);
    arb_mul(pt, pi, t, PR); arb_mul_2exp_si(pt, pt, -2);
    arb_mul(kappa, pi, pi, PR); arb_mul(kappa, kappa, t, PR); arb_mul_2exp_si(kappa, kappa, -4); arb_exp(kappa, kappa, PR);
    arb_exp(T, L, PR); arb_mul(T, T, pi, PR); arb_mul_2exp_si(T, T, 1); arb_sqrt_ui(x, NCOND, PR); arb_div(T, T, x, PR);
    /* cT = e^{1/6} (1 + 8/T^2) exp(31/(8T) + 3/T^2) */
    arb_mul(x, T, T, PR); arb_inv(x, x, PR);
    arb_set_ui(z, 31); arb_div_ui(z, z, 8, PR); arb_div(z, z, T, PR); arb_addmul_ui(z, x, 3, PR);
    arb_set_ui(cT, 1); arb_div_ui(cT, cT, 6, PR); arb_add(z, z, cT, PR); arb_exp(cT, z, PR);
    arb_mul_ui(z, x, 8, PR); arb_add_ui(z, z, 1, PR); arb_mul(cT, cT, z, PR);
    arb_mul_2exp_si(mup, Y, -1); arb_add_ui(mup, mup, 1, PR); arb_add(mup, mup, h, PR);
    arb_mul_ui(x, t, 20, PR); arb_div(x, T, x, PR); arb_neg(x, x); arb_exp(W, x, PR); arb_sqrt(x, t, PR); arb_mul(W, W, x, PR); arb_mul_ui(W, W, 20, PR);
    Zfun(Zb, b);
    arb_mul_ui(x, T, 12, PR); arb_set_ui(z, 7); arb_div(z, z, x, PR); arb_sub(Lp, L, z, PR);
    printf("t = %s, y0 = %s, eps = %s, n1 = %ld, L = %s\n", arb_get_str(t, 10, 0), arb_get_str(y0, 15, 0), arb_get_str(eps, 10, 0), (long) n1, arb_get_str(L, 10, 0));
    printf("T = %s, X = 2T = ", arb_get_str(T, 15, 0)); arb_mul_2exp_si(x, T, 1); printf("%s\n", arb_get_str(x, 15, 0));
    printf("Y_t = %s, h = %s, b = %s, Z(b) <= %s\n", arb_get_str(Y, 15, 0), arb_get_str(h, 15, 0), arb_get_str(b, 10, 0), arb_get_str(Zb, 15, 0));
    /* side conditions */
    int side = 1;
    arb_set_ui(x, 625); side &= arb_ge(T, x);
    arb_add_ui(x, mup, 1, PR); arb_mul(x, x, x, PR); arb_mul_ui(x, x, 16, PR); side &= arb_ge(T, x);
    arb_mul_ui(x, t, 40, PR); side &= arb_ge(T, x);
    arb_mul_2exp_si(x, Y, -1); arb_neg(x, x); arb_add_ui(x, x, 1, PR); arb_add(x, x, h, PR); side &= arb_gt(x, b);
    printf("mu_- = %s > b\n", arb_get_str(x, 15, 0));
    arb_inv(x, s, PR); side &= arb_ge(L, x);
    arb_set_d(x, 0.5); side &= arb_is_positive(t) && arb_lt(t, x) && arb_is_positive(eps) && arb_le(eps, x) && arb_is_positive(y0) && arb_lt(y0, Y);
    printf("side conditions: %s\n", side ? "hold" : "FAIL");
    int ok = side && cells_ok(y0, Y, 0);
    printf("cells = %ld, least margin 1 - lhs/Delta^- = %.4f\n", (long) ncells, minmargin);
    printf("RESULT: %s\n", ok ? "CERTIFIED: the hypotheses of the theorem hold at this L" : "NOT CERTIFIED");
    return 0;
}
