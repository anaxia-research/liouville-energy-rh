/* kbox4.c -- ball-arithmetic (FLINT/Arb) evaluation of the hypotheses of the theorem
   "The strip above a height in degree four" (Sym^3 of the elliptic curve 11a1,
   q = 11^3, Gamma factor Gamma_C(u+1/2) Gamma_C(u+3/2)): the side conditions and, on cells [ya, yb] obtained by
   halving [y0, Y_t], the cell condition  exp(-ya (L - r(1 + Y_t/2))) U(ya, yb) < Delta^-(ya, yb).
   F(s) = L(s - 1/2, Sym^3 E) = sum_m a_m m^{-s}, a_m = lambda_3(m) sqrt m.  The integers D_k(p) = p^{3k/2} lambda_3(p^k)
   satisfy D_k = A D_{k-1} - B D_{k-2} + p^3 A D_{k-3} - p^6 D_{k-4}, A = a_p^3 - 2 p a_p, B = p (a_p^4 - 3 p a_p^2 + 2 p^2);
   C(m) = prod D_k(p) is an integer and |a_m| m^{-s} = |C(m)| m^{-(s+1)}.  At p = 11, D_k = a_11^{3k} = 1.
   usage: kbox4 tnum tden y2num y2den epsnum epsden n1 Lnum Lden [dL ...]   or   ... bisect span  */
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
static long *avals; static long *primes, *aps; static slong npr;
static long *Cm;                                  /* C(m) = m^{3/2} lambda_3(m), m <= N0 */
static arb_ptr logp, logn;
static arb_t pi, t, L, T, eps, v, s, Y, h, b, kappa, cT, mup, sminus, S, W, Zb, Lp, cst, Aeps;
static slong n1;

static void make_an(void)
{
    fmpz_poly_t E, E2, F, G; slong k, n;
    fmpz_poly_init2(E, MMAX); fmpz_poly_init(E2); fmpz_poly_init2(F, MMAX); fmpz_poly_init(G);
    fmpz_poly_set_coeff_si(E, 0, 1);
    for (k = 1; ; k++)
    {
        slong e1 = k * (3 * k - 1) / 2, e2 = k * (3 * k + 1) / 2, sg = (k & 1) ? -1 : 1;
        if (e1 >= MMAX) break;
        fmpz_poly_set_coeff_si(E, e1, sg);
        if (e2 < MMAX) fmpz_poly_set_coeff_si(E, e2, sg);
    }
    fmpz_poly_sqrlow(E2, E, MMAX);
    for (n = 0; 11 * n < MMAX; n++) fmpz_poly_set_coeff_fmpz(F, 11 * n, E2->coeffs + n);
    fmpz_poly_mullow(G, E2, F, MMAX);
    avals = malloc((MMAX + 1) * sizeof(long)); avals[0] = 0;
    for (n = 1; n <= MMAX; n++) avals[n] = fmpz_poly_get_coeff_si(G, n - 1);
    fmpz_poly_clear(E); fmpz_poly_clear(E2); fmpz_poly_clear(F); fmpz_poly_clear(G);
    char *sv = calloc(MMAX + 1, 1);
    npr = 0; for (n = 2; n <= MMAX; n++) { if (!sv[n]) { npr++; for (k = 2 * n; k <= MMAX; k += n) sv[k] = 1; } }
    primes = malloc(npr * sizeof(long)); aps = malloc(npr * sizeof(long)); npr = 0;
    for (n = 2; n <= MMAX; n++) if (!sv[n]) { primes[npr] = n; aps[npr] = avals[n]; npr++; }
    free(sv);
    logp = _arb_vec_init(npr); logn = _arb_vec_init(N0 + 1);
    #pragma omp parallel for
    for (k = 0; k < npr; k++) arb_log_ui(logp + k, primes[k], PR);
    #pragma omp parallel for
    for (n = 1; n <= N0; n++) arb_log_ui(logn + n, n, PR);
}

/* D_k(p) = p^{3k/2} lambda_3(p^k): D_0 = 1, D_k = A D_{k-1} - B D_{k-2} + p^3 A D_{k-3} - p^6 D_{k-4},
   A = a_p^3 - 2 p a_p, B = p (a_p^4 - 3 p a_p^2 + 2 p^2); at p = 11: lambda_3(11^k) = 11^{-3k/2}, D_k = 1.  C(m) = prod D_k(p) */
static void make_C(void)
{
    slong m, k; Cm = malloc((N0 + 1) * sizeof(long));
    long *spf = calloc(N0 + 1, sizeof(long));
    for (m = 2; m <= N0; m++) if (!spf[m]) for (k = m; k <= N0; k += m) if (!spf[k]) spf[k] = m;
    long *pk = calloc(N0 + 1, sizeof(long));
    for (k = 0; k < npr && primes[k] <= N0; k++)
    {
        long p = primes[k], a = aps[k];
        if (p == 11) { long pe; for (pe = p; pe <= N0; pe *= p) pk[pe] = 1; continue; }
        __int128 A = (__int128) a * a * a - (__int128) 2 * p * a, B = (__int128) p * ((__int128) a * a * a * a - (__int128) 3 * p * a * a + (__int128) 2 * p * p);
        __int128 p3 = (__int128) p * p * p, p6 = p3 * p3;
        __int128 d[64]; d[0] = 1; d[1] = A; int j = 1; long pe = p; pk[p] = (long) A;
        while (pe <= N0 / p)
        {
            pe *= p; j++;
            d[j] = A * d[j - 1] - B * d[j - 2] + (j >= 3 ? p3 * A * d[j - 3] : 0) - (j >= 4 ? p6 * d[j - 4] : 0);
            if (d[j] > ((__int128) 1 << 62) || d[j] < -((__int128) 1 << 62)) { printf("overflow\n"); exit(1); }
            pk[pe] = (long) d[j];
        }
    }
    Cm[1] = 1;
    for (m = 2; m <= N0; m++)
    {
        long p = spf[m], q = m, pe = 1; while (q % p == 0) { q /= p; pe *= p; }
        __int128 c = (__int128) pk[pe] * (q > 1 ? Cm[q] : 1);
        if (c > ((__int128) 1 << 62) || c < -((__int128) 1 << 62)) { printf("overflow C\n"); exit(1); }
        Cm[m] = (long) c;
    }
    free(spf); free(pk);
}

static void Phibar(arb_t r, const arb_t z)
{ arb_t x; arb_init(x); arb_sqrt_ui(x, 2, PR); arb_div(x, z, x, PR); arb_hypgeom_erfc(r, x, PR); arb_mul_2exp_si(r, r, -1); arb_clear(x); }

/* |a_m| m^{-sig} = |C(m)| exp(-(sig + 1) log m) */
static void term(arb_t r, slong m, const arb_t sig)
{ arb_t x; arb_init(x); arb_set_d(x, 1.0); arb_add(x, x, sig, PR); arb_mul(x, x, logn + m, PR); arb_neg(x, x); arb_exp(r, x, PR); arb_mul_si(r, r, labs(Cm[m]), PR); arb_clear(x); }

/* sum_{p > P} p^{-a} <= 1.25506 a P^{1-a} / ((a-1) log P),  P = 10^7 */
static void prime_tail(arb_t r, const arb_t a)
{
    arb_t x, lp, c; arb_init(x); arb_init(lp); arb_init(c);
    arb_log_ui(lp, MMAX, PR); arb_sub_ui(x, a, 1, PR);
    if (!arb_is_positive(x)) { printf("prime_tail: a <= 1\n"); exit(1); }
    arb_neg(r, x); arb_mul(r, r, lp, PR); arb_exp(r, r, PR); arb_mul(r, r, a, PR); arb_div(r, r, x, PR); arb_div(r, r, lp, PR);
    arb_set_ui(c, 125506); arb_div_ui(c, c, 100000, PR); arb_mul(r, r, c, PR);
    arb_clear(x); arb_clear(lp); arb_clear(c);
}

/* upper bound for Zcal(sig) = sum_m |a_m| m^{-sig}, sig > 3/2 (Lemma: Euler product in degree four (ii)) */
#define NCACHE 8192
static arb_struct ck[NCACHE], cv[NCACHE]; static int ncache = 0;
static void Zfun(arb_t res, const arb_t sig)
{
    int i; for (i = 0; i < ncache; i++) if (arb_equal(ck + i, sig)) { arb_set(res, cv + i); return; }
    arb_t logZ, a; arb_init(logZ); arb_init(a);
    arb_set_d(a, 0.5); arb_sub(a, sig, a, PR);
    { arb_t x; arb_init(x); arb_sub_ui(x, a, 1, PR); if (!arb_is_positive(x)) { printf("Z: sig <= 3/2\n"); exit(1); } arb_clear(x); }
    int nth = omp_get_max_threads(); arb_ptr part = _arb_vec_init(nth);
    #pragma omp parallel
    {
        int me = omp_get_thread_num(); slong k, j;
        arb_t r, q, tot, u, qk, om, sp, l1, l12; fmpz_t d0, d1, d2, d3, d4, A, B, p3A, p6, x;
        arb_init(r); arb_init(q); arb_init(tot); arb_init(u); arb_init(qk); arb_init(om); arb_init(sp); arb_init(l1); arb_init(l12);
        fmpz_init(d0); fmpz_init(d1); fmpz_init(d2); fmpz_init(d3); fmpz_init(d4); fmpz_init(A); fmpz_init(B); fmpz_init(p3A); fmpz_init(p6); fmpz_init(x);
        #pragma omp for schedule(dynamic, 4096)
        for (k = 0; k < npr; k++)
        {
            long p = primes[k], ap = aps[k];
            arb_mul(r, a, logp + k, PR); arb_neg(r, r); arb_exp(r, r, PR);               /* r = p^{-a} */
            arb_sub_ui(om, r, 1, PR); arb_neg(om, om); arb_pow_ui(om, om, 4, PR);           /* (1-r)^4 */
            /* A = a^3 - 2 p a, B = p (a^4 - 3 p a^2 + 2 p^2) */
            fmpz_set_si(A, ap); fmpz_pow_ui(A, A, 3); fmpz_set_si(x, ap); fmpz_mul_ui(x, x, 2 * p); fmpz_sub(A, A, x);
            fmpz_set_si(B, ap); fmpz_pow_ui(B, B, 4); fmpz_set_si(x, ap); fmpz_mul(x, x, x); fmpz_mul_ui(x, x, 3 * p); fmpz_sub(B, B, x);
            fmpz_set_ui(x, p); fmpz_mul_ui(x, x, 2 * p); fmpz_add(B, B, x); fmpz_mul_ui(B, B, p);
            if (p == 11) { arb_set_ui(u, 11); arb_pow_ui(u, u, 3, PR); arb_sqrt(u, u, PR); arb_div(u, r, u, PR); arb_sub_ui(u, u, 1, PR); arb_neg(u, u); arb_inv(tot, u, PR); }
            else if (p < 1000)
            {   /* sum_{k<200} |D_k| (p^{-sig-1})^k + C(203,3) r^200 (1-r)^{-4} */
                arb_add_ui(q, sig, 1, PR); arb_mul(q, q, logp + k, PR); arb_neg(q, q); arb_exp(q, q, PR);
                fmpz_set_ui(p6, p); fmpz_pow_ui(p6, p6, 6); fmpz_set_ui(p3A, p); fmpz_pow_ui(p3A, p3A, 3); fmpz_mul(p3A, p3A, A);
                fmpz_one(d0); fmpz_set(d1, A); fmpz_mul(d2, A, d1); fmpz_sub(d2, d2, B);                     /* d2 = A^2 - B */
                fmpz_mul(d3, A, d2); fmpz_submul(d3, B, d1); fmpz_addmul(d3, p3A, d0);                      /* d3 */
                arb_one(tot); arb_set(qk, q);
                fmpz_abs(x, d1); arb_addmul_fmpz(tot, qk, x, PR); arb_mul(qk, qk, q, PR);
                fmpz_abs(x, d2); arb_addmul_fmpz(tot, qk, x, PR); arb_mul(qk, qk, q, PR);
                fmpz_abs(x, d3); arb_addmul_fmpz(tot, qk, x, PR);
                for (j = 4; j < 200; j++)
                {   /* d4 = A d3 - B d2 + p^3 A d1 - p^6 d0 */
                    fmpz_mul(d4, A, d3); fmpz_submul(d4, B, d2); fmpz_addmul(d4, p3A, d1); fmpz_submul(d4, p6, d0);
                    fmpz_swap(d0, d1); fmpz_swap(d1, d2); fmpz_swap(d2, d3); fmpz_swap(d3, d4);
                    arb_mul(qk, qk, q, PR); fmpz_abs(x, d3); arb_addmul_fmpz(tot, qk, x, PR);
                }
                arb_pow_ui(u, r, 200, PR); arb_mul_ui(u, u, 1373701, PR); arb_div(u, u, om, PR); arb_add(tot, tot, u, PR);
            }
            else
            {   /* 1 + |e1| r + |e1^2 - e2| r^2 + 20 r^3 (1-r)^{-4},  e1 = A/p^{3/2}, e1^2 - e2 = (A^2 - B)/p^3 */
                arb_sqrt_ui(sp, p, PR); arb_pow_ui(sp, sp, 3, PR);                               /* p^{3/2} */
                arb_set_fmpz(l1, A); arb_div(l1, l1, sp, PR); arb_abs(l1, l1);
                fmpz_mul(x, A, A); fmpz_sub(x, x, B); arb_set_fmpz(l12, x); arb_div(l12, l12, sp, PR); arb_div(l12, l12, sp, PR); arb_abs(l12, l12);
                arb_one(tot); arb_addmul(tot, l1, r, PR); arb_mul(u, r, r, PR); arb_addmul(tot, l12, u, PR);
                arb_pow_ui(u, r, 3, PR); arb_mul_ui(u, u, 20, PR); arb_div(u, u, om, PR); arb_add(tot, tot, u, PR);
            }
            arb_log(tot, tot, PR); arb_add(part + me, part + me, tot, PR);
        }
        arb_clear(r); arb_clear(q); arb_clear(tot); arb_clear(u); arb_clear(qk); arb_clear(om); arb_clear(sp); arb_clear(l1); arb_clear(l12);
        fmpz_clear(d0); fmpz_clear(d1); fmpz_clear(d2); fmpz_clear(d3); fmpz_clear(d4); fmpz_clear(A); fmpz_clear(B); fmpz_clear(p3A); fmpz_clear(p6); fmpz_clear(x);
    }
    for (i = 0; i < nth; i++) arb_add(logZ, logZ, part + i, PR);
    _arb_vec_clear(part, nth);
    {   /* primes > 10^7: 4 varpi(a) / (1 - P^{-a}) */
        arb_t pt_, d; arb_init(pt_); arb_init(d);
        prime_tail(pt_, a); arb_log_ui(d, MMAX, PR); arb_mul(d, d, a, PR); arb_neg(d, d); arb_exp(d, d, PR); arb_sub_ui(d, d, 1, PR); arb_neg(d, d);
        arb_div(pt_, pt_, d, PR); arb_mul_ui(pt_, pt_, 4, PR); arb_add(logZ, logZ, pt_, PR); arb_clear(pt_); arb_clear(d);
    }
    arb_exp(res, logZ, PR);
    if (ncache < NCACHE) { arb_init(ck + ncache); arb_init(cv + ncache); arb_set(ck + ncache, sig); arb_set(cv + ncache, res); ncache++; }
    arb_clear(logZ); arb_clear(a);
}

/* lower bound for |F(s)| on Re s = mu > 3/2 (Lemma: Euler product in degree four (iii)) */
static void euler_low(arb_t res, const arb_t mu)
{
    int nth = omp_get_max_threads(), i; arb_ptr part = _arb_vec_init(nth);
    arb_t a; arb_init(a); arb_set_d(a, 0.5); arb_sub(a, mu, a, PR);
    #pragma omp parallel
    {
        int me = omp_get_thread_num(); slong k; arb_t r, l1, l2, loc, u, sp; arb_init(r); arb_init(l1); arb_init(l2); arb_init(loc); arb_init(u); arb_init(sp);
        #pragma omp for schedule(dynamic, 4096)
        for (k = 0; k < npr; k++)
        {
            long p = primes[k], ap = aps[k];
            arb_mul(r, a, logp + k, PR); arb_neg(r, r); arb_exp(r, r, PR);
            if (p == 11) { arb_set_ui(u, 11); arb_pow_ui(u, u, 3, PR); arb_sqrt(u, u, PR); arb_div(loc, r, u, PR); arb_add_ui(loc, loc, 1, PR); }
            else
            {   /* 1 + |e1|(r + r^3) + |e2| r^2 + r^4, e1 = (a^3 - 2pa)/p^{3/2}, e2 = (a^4 - 3pa^2 + 2p^2)/p^2 */
                double ad = (double) ap;
                arb_sqrt_ui(sp, p, PR); arb_pow_ui(sp, sp, 3, PR);
                arb_set_si(l1, ap); arb_pow_ui(l1, l1, 3, PR); arb_set_si(u, ap); arb_mul_ui(u, u, 2 * p, PR); arb_sub(l1, l1, u, PR); arb_div(l1, l1, sp, PR); arb_abs(l1, l1);
                arb_set_si(l2, ap); arb_pow_ui(l2, l2, 4, PR); arb_set_si(u, ap); arb_mul(u, u, u, PR); arb_mul_ui(u, u, 3 * p, PR); arb_sub(l2, l2, u, PR);
                arb_set_ui(u, p); arb_mul_ui(u, u, 2 * p, PR); arb_add(l2, l2, u, PR); arb_div_ui(l2, l2, p, PR); arb_div_ui(l2, l2, p, PR); arb_abs(l2, l2);
                (void) ad;
                arb_pow_ui(u, r, 3, PR); arb_add(u, u, r, PR); arb_mul(loc, l1, u, PR);
                arb_mul(u, r, r, PR); arb_addmul(loc, l2, u, PR); arb_pow_ui(u, r, 4, PR); arb_add(loc, loc, u, PR); arb_add_ui(loc, loc, 1, PR);
            }
            arb_log(loc, loc, PR); arb_add(part + me, part + me, loc, PR);
        }
        arb_clear(r); arb_clear(l1); arb_clear(l2); arb_clear(loc); arb_clear(u); arb_clear(sp);
    }
    arb_t sum, x; arb_init(sum); arb_init(x);
    for (i = 0; i < nth; i++) arb_add(sum, sum, part + i, PR);
    prime_tail(x, a); arb_mul_ui(x, x, 4, PR); arb_add(sum, sum, x, PR);
    arb_neg(sum, sum); arb_exp(res, sum, PR);
    _arb_vec_clear(part, nth); arb_clear(sum); arb_clear(x); arb_clear(a);
}

static void partial(arb_t res, const arb_t sig)
{ slong m; arb_t u; arb_init(u); arb_zero(res); for (m = 1; m <= N0; m++) if (Cm[m]) { term(u, m, sig); arb_add(res, res, u, PR); } arb_clear(u); }

/* sum_{n > m} |a_n| n^{-sig}, for any integer m >= mlow >= N0, sig > 3/2:
   min( alpha e^{-beta l} [ (1+l)^3/beta + 3(1+l)^2/beta^2 + 6(1+l)/beta^3 + 6/beta^4 ],  Zcal(sig) - partial(sig) ),
   alpha = sig - 1/2, beta = alpha - 1, l = log mlow  (sum_{n<=u} d_4(n) <= u (1 + log u)^3 and partial summation) */
static void tailZ(arb_t res, const arb_t sig, const arb_t mlow)
{
    arb_t al, be, l, x, y, w; arb_init(al); arb_init(be); arb_init(l); arb_init(x); arb_init(y); arb_init(w);
    arb_set_d(al, 0.5); arb_sub(al, sig, al, PR); arb_sub_ui(be, al, 1, PR);
    if (!arb_is_positive(be)) { printf("tailZ: alpha <= 1\n"); exit(1); }
    arb_log(l, mlow, PR); arb_add_ui(w, l, 1, PR);                                 /* w = 1 + l */
    arb_pow_ui(y, w, 3, PR); arb_div(y, y, be, PR);
    arb_pow_ui(x, w, 2, PR); arb_mul_ui(x, x, 3, PR); arb_div(x, x, be, PR); arb_div(x, x, be, PR); arb_add(y, y, x, PR);
    arb_mul_ui(x, w, 6, PR); arb_pow_ui(res, be, 3, PR); arb_div(x, x, res, PR); arb_add(y, y, x, PR);
    arb_pow_ui(x, be, 4, PR); arb_inv(x, x, PR); arb_mul_ui(x, x, 6, PR); arb_add(y, y, x, PR);
    arb_mul(x, be, l, PR); arb_neg(x, x); arb_exp(x, x, PR); arb_mul(res, x, y, PR); arb_mul(res, res, al, PR);
    Zfun(x, sig); partial(y, sig); arb_sub(x, x, y, PR); arb_min(res, res, x, PR);
    arb_clear(al); arb_clear(be); arb_clear(l); arb_clear(x); arb_clear(y); arb_clear(w);
}

static void floor_lb(arb_t m, const arb_t x)   /* m = floor of a lower bound of x (exact integer) */
{ arf_t lo; arf_init(lo); arb_get_lbound_arf(lo, x, PR); arb_set_arf(m, lo); arb_floor(m, m, PR); arf_clear(lo); }

/* bound for sum_{n > N0} |a_n| beta_n(mu),  beta_n = E_mu[n^{-sigma} 1_{sigma >= b}] = n^{-mu} e^{v l^2/2} Phibar((b - mu + v l)/s_t) */
static void tailD(arb_t res, const arb_t mu)
{
    arb_t lstar, l, l2, x, y, m, ln0, mb; arb_init(lstar); arb_init(l); arb_init(l2); arb_init(x); arb_init(y); arb_init(m); arb_init(ln0); arb_init(mb);
    arb_sub(mb, mu, b, PR); if (!arb_is_positive(mb)) { printf("tailD: mu <= b\n"); exit(1); }
    arb_div(lstar, mb, v, PR); arb_log_ui(ln0, N0, PR); arb_set(l, ln0); arb_zero(res);
    while (arb_lt(l, lstar))
    {   /* l < log n <= l2 <= lstar: beta_n <= n^{-(mu - v l2/2)} */
        arb_add_ui(l2, l, 2, PR); int last = !arb_lt(l2, lstar); if (last) arb_set(l2, lstar);
        arb_exp(x, l, PR); floor_lb(m, x); arb_set_ui(x, N0); arb_max(m, m, x, PR);
        arb_mul(x, v, l2, PR); arb_mul_2exp_si(x, x, -1); arb_sub(x, mu, x, PR);
        tailZ(y, x, m); arb_add(res, res, y, PR);
        if (last) break;
        arb_set(l, l2);
    }
    if (!arb_le(ln0, lstar) && !arb_ge(ln0, lstar)) { printf("tailD: undecided order of log N0 and lstar\n"); exit(1); }
    /* log n > l1 = max(lstar, log N0): beta_n <= n^{-b} e^{-(mu-b)^2/t} min(1, s_t / (sqrt(2 pi) (v l1 - (mu - b)))) */
    arb_t l1; arb_init(l1); arb_max(l1, lstar, ln0, PR);
    arb_exp(x, l1, PR); floor_lb(m, x); arb_set_ui(x, N0); arb_max(m, m, x, PR);
    tailZ(y, b, m);
    arb_mul(x, mb, mb, PR); arb_div(x, x, t, PR); arb_neg(x, x); arb_exp(x, x, PR); arb_mul(y, y, x, PR);
    arb_mul(x, v, l1, PR); arb_sub(x, x, mb, PR);
    if (arb_is_positive(x)) { arb_t c; arb_init(c); arb_const_pi(c, PR); arb_mul_2exp_si(c, c, 1); arb_sqrt(c, c, PR); arb_mul(x, x, c, PR); arb_div(x, s, x, PR); arb_one(c); arb_min(x, x, c, PR); arb_mul(y, y, x, PR); arb_clear(c); }
    arb_add(res, res, y, PR);
    arb_clear(l1); arb_clear(lstar); arb_clear(l); arb_clear(l2); arb_clear(x); arb_clear(y); arb_clear(m); arb_clear(ln0); arb_clear(mb);
}

/* C0, QA, DA at centre mu */
static void sums(arb_t C0, arb_t QA, arb_t DA, const arb_t mu)
{
    slong n; arb_t w, x, z, e; arb_init(w); arb_init(x); arb_init(z); arb_init(e);
    arb_zero(C0); arb_zero(QA); arb_zero(DA);
    for (n = 1; n <= N0; n++) if (Cm[n])
    {
        term(w, n, mu); arb_mul(x, logn + n, logn + n, PR); arb_mul(x, x, v, PR); arb_mul_2exp_si(x, x, -1); arb_exp(e, x, PR); arb_mul(w, w, e, PR);   /* w_n */
        if (n <= n1)
        {
            if (n >= 2) arb_add(C0, C0, w, PR);
            arb_mul(z, v, logn + n, PR); arb_sub(z, mu, z, PR); arb_sub(z, z, b, PR); arb_div(z, z, s, PR); Phibar(x, z); arb_addmul(QA, w, x, PR);
        }
        else
        {
            arb_mul(z, v, logn + n, PR); arb_add(z, z, b, PR); arb_sub(z, z, mu, PR); arb_div(z, z, s, PR); Phibar(x, z); arb_addmul(DA, w, x, PR);
        }
    }
    tailD(x, mu); arb_add(DA, DA, x, PR);
    arb_clear(w); arb_clear(x); arb_clear(z); arb_clear(e);
}

/* H(mu) = sum_{2<=n<=n1} |a_n| n^{-mu} (e^{v l^2/2} - 1) + sum_{n > n1} |a_n| n^{-mu} */
static void heat_tail(arb_t res, const arb_t mu)
{
    slong n; arb_t x, y, m; arb_init(x); arb_init(y); arb_init(m); arb_zero(res);
    for (n = 2; n <= N0; n++) if (Cm[n])
    {
        term(y, n, mu);
        if (n <= n1) { arb_mul(x, logn + n, logn + n, PR); arb_mul(x, x, v, PR); arb_mul_2exp_si(x, x, -1); arb_expm1(x, x, PR); arb_mul(y, y, x, PR); }
        arb_add(res, res, y, PR);
    }
    arb_set_ui(m, N0); tailZ(x, mu, m); arb_add(res, res, x, PR);
    arb_clear(x); arb_clear(y); arb_clear(m);
}

static void rfun(arb_t res, const arb_t sg)   /* r(sigma) = (2 sigma + c)/T + (sigma + 2)^2/T^2  (degree four) */
{ arb_t x, y; arb_init(x); arb_init(y); arb_mul_ui(x, sg, 2, PR); arb_add(x, x, cst, PR); arb_div(x, x, T, PR);
  arb_set_d(y, 2.0); arb_add(y, y, sg, PR); arb_mul(y, y, y, PR); arb_div(y, y, T, PR); arb_div(y, y, T, PR);
  arb_add(res, x, y, PR); arb_clear(x); arb_clear(y); }
static void pfun(arb_t res, const arb_t sg)   /* p(sigma) = (sigma - sigma_-) r(sigma) */
{ arb_t x; arb_init(x); rfun(x, sg); arb_sub(res, sg, sminus, PR); arb_mul(res, res, x, PR); arb_clear(x); }

static arb_t Mmom, epS;
/* G(mu_a, mu_b) = e^{p(S)} [ Zcal(b) p((b+mu_b)/2) Phibar((mu_a - b)/(2 s_t)) + Zcal((b+mu_a)/2) M ] */
static void Gfun(arb_t res, const arb_t mua, const arb_t mub)
{
    arb_t x, y, z; arb_init(x); arb_init(y); arb_init(z);
    arb_add(x, b, mub, PR); arb_mul_2exp_si(x, x, -1); pfun(y, x); arb_mul(y, y, Zb, PR);
    arb_sub(z, mua, b, PR); arb_div(z, z, s, PR); arb_mul_2exp_si(z, z, -1); Phibar(x, z); arb_mul(y, y, x, PR);
    arb_add(x, b, mua, PR); arb_mul_2exp_si(x, x, -1); Zfun(z, x); arb_addmul(y, z, Mmom, PR);
    arb_mul(res, y, epS, PR);
    arb_clear(x); arb_clear(y); arb_clear(z);
}

/* Delta^-(ya, yb) */
static void delta_minus(arb_t res, const arb_t ya, const arb_t yb, int verbose)
{
    arb_t mua, mub, C0, QA, DA, G, x, z, RS, mA; arb_init(mua); arb_init(mub); arb_init(C0); arb_init(QA); arb_init(DA); arb_init(G); arb_init(x); arb_init(z); arb_init(RS); arb_init(mA);
    arb_mul_2exp_si(mua, ya, -1); arb_add_ui(mua, mua, 1, PR); arb_add(mua, mua, h, PR);
    arb_mul_2exp_si(mub, yb, -1); arb_add_ui(mub, mub, 1, PR); arb_add(mub, mub, h, PR);
    sums(C0, QA, DA, mua); Gfun(G, mua, mub);
    /* strip at the mirror point: kappa cT Zb exp(L(b-1-ya/2) - t L^2/4) Phibar(-ya/(2 s_t)) */
    arb_sub_ui(x, b, 1, PR); arb_mul_2exp_si(z, ya, -1); arb_sub(x, x, z, PR); arb_mul(x, x, L, PR);
    arb_mul(z, L, L, PR); arb_mul(z, z, t, PR); arb_mul_2exp_si(z, z, -2); arb_sub(x, x, z, PR); arb_exp(RS, x, PR);
    arb_div(z, ya, s, PR); arb_mul_2exp_si(z, z, -1); arb_neg(z, z); Phibar(x, z); arb_mul(RS, RS, x, PR);
    arb_mul(RS, RS, kappa, PR); arb_mul(RS, RS, cT, PR); arb_mul(RS, RS, Zb, PR);
    /* m_A = max(1 - C0, E(mu) - H(mu)) */
    euler_low(mA, mua); heat_tail(x, mua); arb_sub(mA, mA, x, PR);
    arb_sub_ui(x, C0, 1, PR); arb_neg(x, x); arb_max(mA, mA, x, PR);
    arb_add(x, QA, DA, PR); arb_add(x, x, G, PR); arb_add(x, x, W, PR); arb_mul(x, x, kappa, PR);
    arb_sub(res, mA, x, PR); arb_sub(res, res, RS, PR);
    if (verbose) printf("    Delta^-: m_A %s, QA %s, DA %s, G %s, strip term %s\n", arb_get_str(mA, 6, 0), arb_get_str(QA, 4, 0), arb_get_str(DA, 4, 0), arb_get_str(G, 4, 0), arb_get_str(RS, 6, 0));
    arb_clear(mua); arb_clear(mub); arb_clear(C0); arb_clear(QA); arb_clear(DA); arb_clear(G); arb_clear(x); arb_clear(z); arb_clear(RS); arb_clear(mA);
}

/* U(ya, yb) */
static void Ufun(arb_t res, const arb_t ya, const arb_t yb)
{
    arb_t mua, mub, C0, QA, DA, x, z, Sup, G; arb_init(mua); arb_init(mub); arb_init(C0); arb_init(QA); arb_init(DA); arb_init(x); arb_init(z); arb_init(Sup); arb_init(G);
    arb_mul_2exp_si(mub, yb, -1); arb_neg(mub, mub); arb_add_ui(mub, mub, 1, PR); arb_add(mub, mub, h, PR);   /* lowest mu in the cell */
    arb_mul_2exp_si(mua, ya, -1); arb_neg(mua, mua); arb_add_ui(mua, mua, 1, PR); arb_add(mua, mua, h, PR);   /* highest */
    sums(C0, QA, DA, mub); Gfun(G, mub, mua);
    arb_mul_2exp_si(x, yb, -1); arb_add(x, x, b, PR); arb_sub_ui(x, x, 1, PR); arb_mul(x, x, L, PR);
    arb_mul(z, L, L, PR); arb_mul(z, z, t, PR); arb_mul_2exp_si(z, z, -2); arb_sub(x, x, z, PR); arb_exp(Sup, x, PR);
    arb_div(z, ya, s, PR); arb_mul_2exp_si(z, z, -1); Phibar(x, z); arb_mul(Sup, Sup, x, PR); arb_mul(Sup, Sup, cT, PR); arb_mul(Sup, Sup, Zb, PR);
    arb_add(x, Sup, QA, PR); arb_add(x, x, DA, PR); arb_add(x, x, G, PR); arb_add(x, x, W, PR); arb_mul(x, x, kappa, PR);
    arb_add(res, x, C0, PR); arb_add_ui(res, res, 1, PR);
    arb_clear(mua); arb_clear(mub); arb_clear(C0); arb_clear(QA); arb_clear(DA); arb_clear(x); arb_clear(z); arb_clear(Sup); arb_clear(G);
}

static slong ncells = 0; static double minmargin = 1e300; static int quiet = 0;
static int cells_ok(const arb_t ya, const arb_t yb, int depth)
{
    arb_t U, lhs, dm, m; arb_init(U); arb_init(lhs); arb_init(dm); arb_init(m);
    Ufun(U, ya, yb); arb_mul(lhs, ya, Lp, PR); arb_neg(lhs, lhs); arb_exp(lhs, lhs, PR); arb_mul(lhs, lhs, U, PR);
    delta_minus(dm, ya, yb, 0);
    int ok = arb_lt(lhs, dm);
    if (ok)
    {
        ncells++;
        double mg = 1.0 - arf_get_d(arb_midref(lhs), ARF_RND_NEAR) / arf_get_d(arb_midref(dm), ARF_RND_NEAR);
        if (mg < minmargin) minmargin = mg;
        if (!quiet) printf("  cell y in [%.6f, %.6f]: lhs = %s  <  Delta^- = %s\n", arf_get_d(arb_midref(ya), ARF_RND_NEAR), arf_get_d(arb_midref(yb), ARF_RND_NEAR), arb_get_str(lhs, 10, 0), arb_get_str(dm, 10, 0));
        if (!quiet && depth >= 0 && ncells == 1) delta_minus(dm, ya, yb, 1);
    }
    else if (depth <= 16)
    {
        arb_add(m, ya, yb, PR); arb_mul_2exp_si(m, m, -1);
        ok = cells_ok(ya, m, depth + 1) && cells_ok(m, yb, depth + 1);
    }
    else if (!quiet) printf("  FAIL at y = %.6f\n", arf_get_d(arb_midref(ya), ARF_RND_NEAR));
    arb_clear(U); arb_clear(lhs); arb_clear(dm); arb_clear(m);
    return ok;
}

/* set every L-dependent quantity; returns the side conditions */
static int setup(const arb_t Lval, int print)
{
    arb_t x, z; arb_init(x); arb_init(z);
    arb_set(L, Lval);
    arb_mul(h, t, L, PR); arb_mul_2exp_si(h, h, -1);
    /* T = 2 pi (e^L / 11^{3/2})^{1/2} */
    arb_log_ui(z, 11, PR); arb_mul_ui(z, z, 3, PR); arb_mul_2exp_si(z, z, -1); arb_sub(x, L, z, PR); arb_mul_2exp_si(x, x, -1); arb_exp(T, x, PR);   /* (e^L/11^{3/2})^{1/2} */
    arb_mul(T, T, pi, PR); arb_mul_2exp_si(T, T, 1);
    /* cT = A_eps^{1/2} (1 + (7/2+3eps)^2/T^2)^{(1+2eps)/2} exp((b - sigma_-) r(b)) */
    arb_mul_ui(x, eps, 3, PR); arb_set_d(z, 3.5); arb_add(x, x, z, PR); arb_div(x, x, T, PR); arb_mul(x, x, x, PR); arb_add_ui(x, x, 1, PR); arb_log(x, x, PR);
    arb_mul_2exp_si(z, eps, 1); arb_add_ui(z, z, 1, PR); arb_mul_2exp_si(z, z, -1); arb_mul(x, x, z, PR);
    rfun(z, b); { arb_t w; arb_init(w); arb_sub(w, b, sminus, PR); arb_mul(z, z, w, PR); arb_clear(w); } arb_add(x, x, z, PR);
    arb_sqrt(z, Aeps, PR); arb_log(z, z, PR); arb_add(x, x, z, PR); arb_exp(cT, x, PR);
    arb_mul_2exp_si(mup, Y, -1); arb_add_ui(mup, mup, 1, PR); arb_add(mup, mup, h, PR);
    arb_add_ui(S, mup, 3, PR);
    pfun(x, S); arb_exp(epS, x, PR);
    /* moment bound M with E_k = sum_j C(k,j) mu_+^{k-j} m_j */
    {
        arb_t m1, m2, m3, E1, E2, E3, w; arb_init(m1); arb_init(m2); arb_init(m3); arb_init(E1); arb_init(E2); arb_init(E3); arb_init(w);
        arb_mul_2exp_si(m1, v, 1); arb_div(m1, m1, pi, PR); arb_sqrt(m1, m1, PR);               /* (2v/pi)^{1/2} */
        arb_set(m2, v);
        arb_mul_2exp_si(m3, m1, 1); arb_mul(m3, m3, v, PR);                                       /* 2 (2/pi)^{1/2} v^{3/2} = 2 m1 v */
        arb_add(E1, mup, m1, PR);
        arb_mul(E2, mup, mup, PR); arb_mul(w, mup, m1, PR); arb_mul_2exp_si(w, w, 1); arb_add(E2, E2, w, PR); arb_add(E2, E2, m2, PR);
        arb_pow_ui(E3, mup, 3, PR); arb_mul(w, mup, mup, PR); arb_mul(w, w, m1, PR); arb_mul_ui(w, w, 3, PR); arb_add(E3, E3, w, PR);
        arb_mul(w, mup, m2, PR); arb_mul_ui(w, w, 3, PR); arb_add(E3, E3, w, PR); arb_add(E3, E3, m3, PR);
        /* [2 E2 + (c + 2 sigma_-) E1 + c sigma_-]/T */
        arb_mul_ui(x, E2, 2, PR);
        arb_mul_ui(w, sminus, 2, PR); arb_add(w, w, cst, PR); arb_addmul(x, w, E1, PR); arb_addmul(x, cst, sminus, PR); arb_div(Mmom, x, T, PR);
        /* + [E3 + (4 + sigma_-) E2 + (4 + 4 sigma_-) E1 + 4 sigma_-]/T^2 */
        arb_set(x, E3); arb_add_ui(w, sminus, 4, PR); arb_addmul(x, w, E2, PR);
        arb_mul_ui(w, sminus, 4, PR); arb_add_ui(w, w, 4, PR); arb_addmul(x, w, E1, PR); arb_set_ui(z, 4); arb_addmul(x, z, sminus, PR);
        arb_div(x, x, T, PR); arb_div(x, x, T, PR); arb_add(Mmom, Mmom, x, PR);
        arb_clear(m1); arb_clear(m2); arb_clear(m3); arb_clear(E1); arb_clear(E2); arb_clear(E3); arb_clear(w);
    }
    /* W = 2 Zb (pi t)^{-1/2} e^{g} / |g'|,  g = -9/t + (S^2 + cS)/T,  g' = -6/t + (2S + c)/T  (degree four) */
    arb_t g, gp; arb_init(g); arb_init(gp);
    arb_mul(g, S, S, PR); arb_addmul(g, cst, S, PR); arb_div(g, g, T, PR);
    arb_set_ui(x, 9); arb_div(x, x, t, PR); arb_sub(g, g, x, PR);
    arb_mul_ui(gp, S, 2, PR); arb_add(gp, gp, cst, PR); arb_div(gp, gp, T, PR);
    arb_set_ui(x, 6); arb_div(x, x, t, PR); arb_sub(gp, gp, x, PR);
    arb_exp(W, g, PR); arb_abs(x, gp); arb_div(W, W, x, PR); arb_mul(x, pi, t, PR); arb_rsqrt(x, x, PR); arb_mul(W, W, x, PR); arb_mul(W, W, Zb, PR); arb_mul_2exp_si(W, W, 1);
    /* Lp = L - r(1 + Y_t/2) */
    arb_mul_2exp_si(x, Y, -1); arb_add_ui(x, x, 1, PR); rfun(z, x); arb_sub(Lp, L, z, PR);
    /* side conditions */
    int side = 1;
    arb_one(x); side &= arb_ge(T, x);
    arb_mul_2exp_si(x, Y, -1); arb_neg(x, x); arb_add_ui(x, x, 1, PR); arb_add(x, x, h, PR); side &= arb_gt(x, b);      /* mu_- > b */
    arb_inv(x, s, PR); side &= arb_ge(L, x);                                                                              /* L >= 1/s_t */
    arb_sub(x, b, sminus, PR); arb_mul_2exp_si(x, x, 1); arb_div(x, x, t, PR); side &= arb_ge(L, x);                   /* L >= 2(b - sigma_-)/t */
    side &= arb_is_negative(gp);                                                                                          /* g' < 0 */
    side &= arb_is_positive(Lp);
    arb_set_ui(x, 3); arb_div_ui(x, x, 8, PR); side &= arb_lt(t, x);                                                  /* 4t/3 < 1/2 (monotony in L) */
    if (print)
    {
        printf("L = %s, T = %s, X = 2T = ", arb_get_str(L, 12, 0), arb_get_str(T, 15, 0)); arb_mul_2exp_si(x, T, 1); printf("%s\n", arb_get_str(x, 15, 0));
        printf("h = %s, mu_+ = %s, S = %s, c_T = %s, e^{p(S)} = %s, M = %s, W = %s, g' = %s\n", arb_get_str(h, 10, 0), arb_get_str(mup, 10, 0), arb_get_str(S, 10, 0),
               arb_get_str(cT, 10, 0), arb_get_str(epS, 10, 0), arb_get_str(Mmom, 6, 0), arb_get_str(W, 4, 0), arb_get_str(gp, 8, 0));
        printf("side conditions (T >= 1, mu_- > b, L >= 1/s_t, L >= 2(b - sigma_-)/t, g' < 0, L > r(1+Y_t/2), t < 3/8): %s\n", side ? "hold" : "FAIL");
    }
    arb_clear(x); arb_clear(z); arb_clear(g); arb_clear(gp);
    return side;
}

int main(int argc, char **argv)
{
    if (argc < 10) { printf("usage: kbox4 tnum tden y2num y2den epsnum epsden n1 Lnum Lden [dL ...]\n"); return 1; }
    arb_t y0, x, z, L0; arb_init(y0); arb_init(x); arb_init(z); arb_init(L0);
    arb_init(pi); arb_init(t); arb_init(L); arb_init(T); arb_init(eps); arb_init(v); arb_init(s); arb_init(Y); arb_init(h); arb_init(b);
    arb_init(kappa); arb_init(cT); arb_init(mup); arb_init(sminus); arb_init(S); arb_init(W); arb_init(Zb); arb_init(Lp); arb_init(cst); arb_init(Aeps);
    arb_init(Mmom); arb_init(epS);
    arb_const_pi(pi, PR);
    arb_set_si(t, atol(argv[1])); arb_div_si(t, t, atol(argv[2]), PR);
    arb_set_si(y0, atol(argv[3])); arb_div_si(y0, y0, atol(argv[4]), PR); arb_sqrt(y0, y0, PR);
    arb_set_si(eps, atol(argv[5])); arb_div_si(eps, eps, atol(argv[6]), PR);
    n1 = atol(argv[7]);
    arb_set_si(L0, atol(argv[8])); arb_div_si(L0, L0, atol(argv[9]), PR);
    make_an(); make_C();
    printf("a_2..a_13 of 11a1: %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld;  primes up to 10^7: %ld\n", avals[2], avals[3], avals[4], avals[5], avals[6], avals[7], avals[8], avals[9], avals[10], avals[11], avals[12], avals[13], (long) npr);
    { slong k, bad = 0; for (k = 0; k < npr; k++) if ((double) aps[k] * aps[k] > 4.0 * primes[k]) bad++; printf("primes violating |a_p| <= 2 sqrt p: %ld\n", (long) bad); if (bad) return 1; }
    printf("C(m) = m^{3/2} lambda_3(m), m = 1..12: "); for (int m = 1; m <= 12; m++) printf("%ld ", Cm[m]); printf("\n");
    { slong m, bad = 0; for (m = 1; m <= N0; m++) { long d4 = 1, q = m; for (long p = 2; p * p <= q; p++) { int e = 0; while (q % p == 0) { q /= p; e++; } d4 *= (long) (e + 1) * (e + 2) * (e + 3) / 6; } if (q > 1) d4 *= 4;
        /* |C(m)| <= d_4(m) m^{3/2}, checked exactly as C(m)^2 <= d_4(m)^2 m^3 */
        __int128 lhs = (__int128) Cm[m] * Cm[m], rhs = (__int128) d4 * d4 * m * m * m; if (lhs > rhs) bad++; }
      printf("m <= 10^5 with |lambda_3(m)| > d_4(m): %ld\n", (long) bad); if (bad) return 1; }
    arb_mul_2exp_si(v, t, -1); arb_sqrt(s, v, PR);
    arb_mul_2exp_si(x, t, 1); arb_sub_ui(x, x, 1, PR); arb_neg(x, x); arb_sqrt(Y, x, PR);
    arb_set_d(b, 1.5); arb_add(b, b, eps, PR);
    arb_mul_2exp_si(sminus, Y, -1); arb_neg(sminus, sminus); arb_add_ui(sminus, sminus, 1, PR);
    arb_mul(kappa, pi, pi, PR); arb_mul(kappa, kappa, t, PR); arb_mul_2exp_si(kappa, kappa, -2); arb_exp(kappa, kappa, PR);
    /* c = c_3(t) = 2/12 + 3/2 + 1/2 = 13/6 */
    arb_set_ui(cst, 13); arb_div_ui(cst, cst, 6, PR);
    /* A_eps = e^{1/300}: the ratio is < 1 for 0 <= T' <= 200 (program gam4) and <= e^{2/(3T')} beyond */
    arb_set_ui(Aeps, 1); arb_div_ui(Aeps, Aeps, 300, PR); arb_exp(Aeps, Aeps, PR);
    Zfun(Zb, b);
    { arb_t pb; arb_init(pb); partial(pb, b); printf("Zcal(b) <= %s, partial sum to 10^5 = %s\n", arb_get_str(Zb, 12, 0), arb_get_str(pb, 12, 0)); arb_clear(pb); }
    printf("t = %s, y0 = %s, eps = %s, n1 = %ld, b = %s, Y_t = %s, kappa = %s, c = %s\n", arb_get_str(t, 10, 0), arb_get_str(y0, 15, 0), arb_get_str(eps, 10, 0), (long) n1,
           arb_get_str(b, 10, 0), arb_get_str(Y, 15, 0), arb_get_str(kappa, 12, 0), arb_get_str(cst, 12, 0));
    arb_set_d(x, 0.5); if (!(arb_is_positive(t) && arb_lt(t, x) && arb_is_positive(eps) && arb_le(eps, x) && arb_is_positive(y0) && arb_lt(y0, Y))) { printf("parameters out of range\n"); return 1; }
    if (argc > 10 && !strcmp(argv[10], "bisect"))
    {   /* bisect: least L on the grid 0.001 Z in [L0, L0 + span] at which the hypotheses hold (assuming they hold at the top) */
        double lo = arf_get_d(arb_midref(L0), ARF_RND_NEAR), hi = lo + atof(argv[11]); quiet = 1;
        while (hi - lo > 0.0015)
        {
            double mid = 0.001 * floor((lo + hi) / 2 / 0.001 + 0.5); if (mid <= lo || mid >= hi) break;
            arb_set_si(z, (slong) llround(mid * 1000)); arb_div_ui(z, z, 1000, PR);
            int side = setup(z, 0); ncells = 0; minmargin = 1e300;
            int ok = side && cells_ok(y0, Y, 0);
            printf("  L = %.3f: %s\n", mid, ok ? "holds" : "fails"); fflush(stdout);
            if (ok) hi = mid; else lo = mid;
        }
        printf("BISECT: least certified L on the grid = %.3f\n", hi);
        return 0;
    }
    int k, nL = argc - 9; int allok = 1;
    for (k = 0; k < nL; k++)
    {
        arb_set(z, L0); if (k > 0) { arb_set_d(x, atof(argv[9 + k])); arb_add(z, z, x, PR); }
        printf("%s--- L = L0%s%s\n", k ? "\n" : "", k ? " + " : "", k ? argv[9 + k] : "");
        int side = setup(z, 1);
        ncells = 0; minmargin = 1e300;
        int ok = side && cells_ok(y0, Y, 0);
        printf("cells = %ld, least margin 1 - lhs/Delta^- = %.4e\n", (long) ncells, minmargin);
        printf("RESULT: %s\n", ok ? "CERTIFIED: the hypotheses of the theorem hold at this L" : "NOT CERTIFIED");
        allok &= ok;
    }
    return allok ? 0 : 2;
}
