/* seam.c -- rigorous (ball arithmetic, FLINT/Arb) computations for the seam
   H_t(z) = int e^{t u^2} Phi(u) e^{izu} du of the elliptic curve 11a1,
   Phi(u) = 2x f(ix/sqrt N), x = e^{2u}, f = q prod (1-q^n)^2 (1-q^{11n})^2, N = 11, w = +1.

   Method.  Shift the contour to u + iv, 2v = pi/2 - delta:
       Hhat_t(z) := e^{zv} H_t(z) = int G_t(u) e^{izu} du,  G_t(u) = e^{t(u+iv)^2} Phi(u+iv),
   and G_t(-u) = conj(G_t(u)).  The integral is replaced by the trapezoidal sum with step h
   over |u| <= U = J h.  Every error is bounded rigorously:
     (E1) truncation of the q-series at each node            (added to the radius of the sample)
     (E2) truncation of the sum to |u| <= U                  eps_U
     (E3) trapezoidal (aliasing) error, strip half-width d=delta/4   eps_alias
     (E4) truncation of Taylor expansions                    explicit remainders
   modes:
     samples X                       -> writes samples_X.txt
     zeros   X K P                   -> zero count and sign changes on (0,X]
     barrier X X0 t0num t0den y2num y2den   -> barrier region of Theorem "Barrier criterion"
     point   X t re im               -> prints H_t(z) (for validation)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#include <flint/flint.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/arb_poly.h>
#include <flint/acb_poly.h>
#include <flint/acb_dft.h>

#define NCOND 11
static slong PREC = 256;
static slong CPREC = 128;   /* storage precision of the Taylor coefficients in mode zeros (rounding error goes into the radius) */
static slong Xint, J;
static arb_t delta, vsh, hstep, sqrtN, c0, c2, Uex, dstrip, pi;
static double c0d, Ud;

static void ub(arb_t r, const arb_t x)   /* r = exact upper bound of |x| */
{ arf_t a; mag_t m; arf_init(a); mag_init(m); arb_get_mag(m, x); arf_set_mag(a, m); arb_set_arf(r, a); arf_clear(a); mag_clear(m); }

static void init_params(slong X)
{
    Xint = X;
    arb_init(delta); arb_init(vsh); arb_init(hstep); arb_init(sqrtN); arb_init(c0); arb_init(c2);
    arb_init(Uex); arb_init(dstrip); arb_init(pi);
    arb_const_pi(pi, PREC);
    arb_set_ui(delta, 100); arb_div_si(delta, delta, X, PREC);          /* delta = 100/X */
    arb_mul_2exp_si(vsh, pi, -1); arb_sub(vsh, vsh, delta, PREC); arb_mul_2exp_si(vsh, vsh, -1); /* v */
    arb_one(hstep); arb_div_si(hstep, hstep, X, PREC);                   /* h = 1/X */
    arb_sqrt_ui(sqrtN, NCOND, PREC);
    arb_t s; arb_init(s);
    arb_sin(s, delta, PREC); arb_mul(c0, s, pi, PREC); arb_mul_2exp_si(c0, c0, 1); arb_div(c0, c0, sqrtN, PREC);
    arb_mul_2exp_si(s, delta, -1); arb_sin(s, s, PREC); arb_mul(c2, s, pi, PREC); arb_mul_2exp_si(c2, c2, 1); arb_div(c2, c2, sqrtN, PREC);
    arb_mul_2exp_si(dstrip, delta, -2);
    c0d = arf_get_d(arb_midref(c0), ARF_RND_NEAR);
    Ud = 0.5 * log(200.0 / c0d);
    J = (slong) ceil(Ud * (double) X);
    arb_set_si(Uex, J); arb_div_si(Uex, Uex, X, PREC);
    Ud = (double) J / (double) X;
    arb_clear(s);
}

/* tail(c): bound of 2 * int_U^inf e^{t u^2 + a u} 4 e^{2u} q/(1-q)^2 du, q = exp(-c e^{2u})  (see notes) */
static void tail_bound(arb_t res, const arb_t c, double t, double a)
{
    arb_t Y, qU, kap, cp, tt, aa, x;
    arb_init(Y); arb_init(qU); arb_init(kap); arb_init(cp); arb_init(tt); arb_init(aa); arb_init(x);
    arb_set_d(tt, t); arb_set_d(aa, a);
    arb_mul_2exp_si(Y, Uex, 1); arb_exp(Y, Y, PREC);
    arb_mul(qU, c, Y, PREC); arb_neg(qU, qU); arb_exp(qU, qU, PREC);
    arb_mul(kap, Uex, Uex, PREC); arb_mul(kap, kap, tt, PREC);
    arb_add_ui(x, aa, 2, PREC); arb_mul(x, x, Uex, PREC); arb_add(kap, kap, x, PREC); arb_div(kap, kap, Y, PREC);
    arb_sub(cp, c, kap, PREC);
    if (!arb_is_positive(cp)) { flint_printf("tail_bound: c' not positive\n"); flint_abort(); }
    arb_mul(x, cp, Y, PREC); arb_neg(res, x); arb_exp(res, res, PREC); arb_div(res, res, x, PREC); /* e^{-c'Y}/(c'Y) */
    arb_mul_2exp_si(res, res, -1);
    arb_sub_ui(x, qU, 1, PREC); arb_mul(x, x, x, PREC); arb_div(res, res, x, PREC);
    arb_mul_ui(res, res, 8, PREC);
    ub(res, res);
    arb_clear(Y); arb_clear(qU); arb_clear(kap); arb_clear(cp); arb_clear(tt); arb_clear(aa); arb_clear(x);
}

/* global error eps_U + eps_alias for A_t(z), valid for 0<=t'<=t, |Im z|<=a, |Re z|<=Xre */
static void global_err(arb_t res, double t, double a, double Xre)
{
    arb_t eU, M, x, y, tt, aa;
    arb_init(eU); arb_init(M); arb_init(x); arb_init(y); arb_init(tt); arb_init(aa);
    arb_set_d(tt, t); arb_set_d(aa, a);
    tail_bound(eU, c0, t, a);
    /* M <= e^{Xre d} * [ 2 e^{tU^2} (4/c2^2) U max(1,e^{(a-2)U}) + tail(c2) ] */
    arb_mul(x, Uex, Uex, PREC); arb_mul(x, x, tt, PREC); arb_exp(x, x, PREC);
    arb_mul(y, c2, c2, PREC); arb_div(x, x, y, PREC); arb_mul_ui(x, x, 8, PREC); arb_mul(x, x, Uex, PREC);
    if (a > 2.0) { arb_sub_ui(y, aa, 2, PREC); arb_mul(y, y, Uex, PREC); arb_exp(y, y, PREC); arb_mul(x, x, y, PREC); }
    tail_bound(y, c2, t, a);
    arb_add(M, x, y, PREC);
    arb_set_d(x, Xre); arb_mul(x, x, dstrip, PREC); arb_exp(x, x, PREC); arb_mul(M, M, x, PREC);
    /* 2M/(e^{2 pi d/h}-1) */
    arb_mul(x, pi, dstrip, PREC); arb_mul_2exp_si(x, x, 1); arb_div(x, x, hstep, PREC); arb_exp(x, x, PREC); arb_sub_ui(x, x, 1, PREC);
    arb_div(M, M, x, PREC); arb_mul_2exp_si(M, M, 1);
    arb_add(res, eU, M, PREC); ub(res, res);
    arb_clear(eU); arb_clear(M); arb_clear(x); arb_clear(y); arb_clear(tt); arb_clear(aa);
}

/* rho_K(s) = sum_{k>=K} s^k/k! <= s^K/K! * (K+1)/(K+1-s), s < K+1 */
static void rho(arb_t res, const arb_t s, slong K)
{
    arb_t f, x; arb_init(f); arb_init(x);
    arb_pow_ui(res, s, K, PREC); arb_fac_ui(f, K, PREC); arb_div(res, res, f, PREC);
    arb_set_si(x, K + 1); arb_sub(x, x, s, PREC);
    if (!arb_is_positive(x)) { flint_printf("rho: s too large\n"); flint_abort(); }
    arb_div(res, res, x, PREC); arb_mul_si(res, res, K + 1, PREC);
    ub(res, res);
    arb_clear(f); arb_clear(x);
}

/* ---------- samples ---------- */
static long *an;
static void make_an(slong M)
{   /* a_n of 11a1 from the eta product, exact integers */
    slong n, k;
    long *p = calloc(M + 2, sizeof(long));
    p[0] = 1;
    for (int rep = 0; rep < 2; rep++)
        for (n = 1; n <= M; n++) for (k = M; k >= n; k--) p[k] -= p[k - n];
    for (int rep = 0; rep < 2; rep++)
        for (n = 11; n <= M; n += 11) for (k = M; k >= n; k--) p[k] -= p[k - n];
    an = calloc(M + 2, sizeof(long));
    for (n = 1; n <= M; n++) an[n] = p[n - 1];
    free(p);
}

static void write_acb(FILE *f, const acb_t z)
{ char *s = arb_dump_str(acb_realref(z)); fprintf(f, "%s\n", s); flint_free(s);
  s = arb_dump_str(acb_imagref(z)); fprintf(f, "%s\n", s); flint_free(s); }

#define MOD_AMAX 4000

/* ---------- modular samples (seam3) ----------
   f(tau) for the newform of 11a1 by reduction to the standard fundamental domain of SL2(Z):
   tau' = M tau, M = [[A,B],[C,D]] in SL2(Z) (integer, chosen in double precision; the choice
   only affects speed, the evaluation below is exact for any M in SL2(Z)).  With
   M^{-1} = [[a,b],[c,d]] = [[D,-B],[-C,A]] and Fricke f(-1/(11 tau)) = -11 tau^2 f(tau):
     11 | c :  f(tau) = (c tau' + d)^2 f(tau'),
     else   :  f(tau) = -(c tau' + d)^2 / 11 * f((tau' + j)/11),  j = d c^{-1} mod 11.
   (Coset decomposition M^{-1} = g r, g in Gamma0(11), r = [[0,-1],[1,j]].)
   f(sigma) = sum a_n e^{2 pi i n sigma} is summed to M terms with the tail
   |sum_{n>M} a_n q^n| <= 2 (M+1)|q|^{M+1}/(1-|q|)^2 (|a_n| <= 2n) added to the radius. */
static void qseries_f(acb_t res, const acb_t sigma, slong prec)
{
    acb_t q, s; arb_t aq, err, t1; slong n, M;
    acb_init(q); acb_init(s); arb_init(aq); arb_init(err); arb_init(t1);
    acb_mul_onei(q, sigma); acb_mul_arb(q, q, pi, prec); acb_mul_2exp_si(q, q, 1); acb_exp(q, q, prec); /* e^{2 pi i sigma} */
    acb_abs(aq, q, prec); ub(aq, aq);
    double aqd = arf_get_d(arb_midref(aq), ARF_RND_UP) + mag_get_d(arb_radref(aq));
    if (!(aqd < 0.95)) { flint_printf("qseries_f: |q| = %g too large\n", aqd); flint_abort(); }
    M = (slong) ceil((double) (prec + 40) * 0.6931471805599453 / (-log(aqd))) + 2;
    if (M > MOD_AMAX) { flint_printf("qseries_f: M=%wd too large\n", M); flint_abort(); }
    acb_zero(s);
    for (n = M; n >= 1; n--) { acb_mul(s, s, q, prec); acb_add_si(s, s, an[n], prec); }
    acb_mul(s, s, q, prec);
    arb_pow_ui(err, aq, M + 1, prec); arb_mul_si(err, err, 2 * (M + 1), prec);
    arb_sub_ui(t1, aq, 1, prec); arb_mul(t1, t1, t1, prec); arb_div(err, err, t1, prec);
    arb_add_error(acb_realref(s), err); arb_add_error(acb_imagref(s), err);
    acb_set(res, s);
    acb_clear(q); acb_clear(s); arb_clear(aq); arb_clear(err); arb_clear(t1);
}

static void modular_f(acb_t res, const acb_t tau, double tre, double tim, slong prec)
{
    /* reduce (tre + i tim) to the fundamental domain, tracking M */
    long A = 1, B = 0, C = 0, D = 1, k, t;
    double xr = tre, xi = tim;
    for (int it = 0; it < 10000; it++)
    {
        k = (long) floor(xr + 0.5);
        xr -= (double) k; A -= k * C; B -= k * D;
        double r2 = xr * xr + xi * xi;
        if (r2 < 1.0 - 1e-9) { xr = -xr / r2; xi = xi / r2; t = A; A = -C; C = t; t = B; B = -D; D = t; }
        else break;
    }
    /* tau' = (A tau + B)/(C tau + D) in balls */
    acb_t tp, num, den, w, val; arb_t r;
    acb_init(tp); acb_init(num); acb_init(den); acb_init(w); acb_init(val); arb_init(r);
    acb_mul_si(num, tau, A, prec); acb_add_si(num, num, B, prec);
    acb_mul_si(den, tau, C, prec); acb_add_si(den, den, D, prec);
    acb_div(tp, num, den, prec);
    long a = D, b = -B, c = -C, d = A;
    (void) a; (void) b;
    acb_mul_si(w, tp, c, prec); acb_add_si(w, w, d, prec); acb_mul(w, w, w, prec);   /* (c tau' + d)^2 */
    long cm = ((c % 11) + 11) % 11;
    if (cm == 0)
    {
        qseries_f(val, tp, prec);
        acb_mul(res, w, val, prec);
    }
    else
    {
        long inv = 1; while ((cm * inv) % 11 != 1) inv++;
        long j = (((d % 11) + 11) % 11) * inv % 11;
        acb_t sg; acb_init(sg);
        acb_add_si(sg, tp, j, prec); acb_div_si(sg, sg, 11, prec);
        qseries_f(val, sg, prec);
        acb_mul(res, w, val, prec); acb_div_si(res, res, 11, prec); acb_neg(res, res);
        acb_clear(sg);
    }
    acb_clear(tp); acb_clear(num); acb_clear(den); acb_clear(w); acb_clear(val); arb_clear(r);
}

/* the sample Phi(jh + iv) = 2 x f(i x / sqrt N), x = e^{2u} e^{i(pi/2 - delta)}, by the modular method */
static void sample_modular(acb_t res, slong j)
{
    arb_t u, ex; acb_t Xc, tau;
    arb_init(u); arb_init(ex); acb_init(Xc); acb_init(tau);
    arb_set_si(u, j); arb_div_si(u, u, Xint, PREC);
    arb_mul_2exp_si(ex, u, 1); arb_exp(ex, ex, PREC);
    arb_sin_cos(acb_realref(Xc), acb_imagref(Xc), delta, PREC);
    acb_mul_arb(Xc, Xc, ex, PREC);
    acb_mul_onei(tau, Xc); acb_div_arb(tau, tau, sqrtN, PREC);      /* tau = i x / sqrt N */
    double tre = arf_get_d(arb_midref(acb_realref(tau)), ARF_RND_NEAR);
    double tim = arf_get_d(arb_midref(acb_imagref(tau)), ARF_RND_NEAR);
    modular_f(res, tau, tre, tim, PREC);
    acb_mul(res, res, Xc, PREC); acb_mul_2exp_si(res, res, 1);
    arb_clear(u); arb_clear(ex); acb_clear(Xc); acb_clear(tau);
}

static void mode_samples(void)
{
    slong M0 = (slong) ceil(160.0 / c0d) + 2, j;
    flint_printf("samples: X=%wd J=%wd U=%.6f M0=%wd prec=%wd\n", Xint, J, Ud, M0, PREC);
    make_an(M0);
    flint_printf("a_2..a_13: %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld %ld\n", an[2],an[3],an[4],an[5],an[6],an[7],an[8],an[9],an[10],an[11],an[12],an[13]);
    for (j = 1; j <= M0; j++) if (labs(an[j]) > 2 * j) { flint_printf("|a_n|>2n?!\n"); flint_abort(); }
    acb_ptr Phi = _acb_vec_init(J + 1);
    #pragma omp parallel for schedule(dynamic, 64)
    for (j = 0; j <= J; j++)
    {
        arb_t u, ex, t1, err, aq; acb_t Xc, q, s; slong n, M;
        arb_init(u); arb_init(ex); arb_init(t1); arb_init(err); arb_init(aq); acb_init(Xc); acb_init(q); acb_init(s);
        arb_set_si(u, j); arb_div_si(u, u, Xint, PREC);
        arb_mul_2exp_si(ex, u, 1); arb_exp(ex, ex, PREC);
        arb_sin_cos(acb_realref(Xc), acb_imagref(Xc), delta, PREC);   /* e^{i(pi/2-delta)} = sin d + i cos d */
        acb_mul_arb(Xc, Xc, ex, PREC);
        acb_mul_arb(q, Xc, pi, PREC); acb_mul_2exp_si(q, q, 1); acb_div_arb(q, q, sqrtN, PREC); acb_neg(q, q); acb_exp(q, q, PREC);
        M = (slong) ceil(160.0 / (c0d * exp(2.0 * (double) j / (double) Xint))) + 1;
        if (M > M0) M = M0;
        /* Horner on midpoints with a separately tracked Euclidean error bound eps:
           (rectangular ball multiplication would inflate the radius by up to sqrt2 per step)
           s_n = s_{n+1} q + a_n;  |s_n - s^_n| <= eps_{n+1} |q| + |s^_{n+1}| |q - q^| + rounding */
        {
            mag_t eps, qup, dq, sup, tm; acb_t qm;
            mag_init(eps); mag_init(qup); mag_init(dq); mag_init(sup); mag_init(tm); acb_init(qm);
            acb_get_mag(qup, q);
            mag_add(dq, arb_radref(acb_realref(q)), arb_radref(acb_imagref(q)));
            acb_get_mid(qm, q);
            acb_zero(s);
            for (n = M; n >= 0; n--)
            {
                acb_get_mag(sup, s);
                acb_mul(s, s, qm, PREC);
                if (n >= 1) acb_add_si(s, s, an[n], PREC);
                mag_mul(eps, eps, qup); mag_addmul(eps, sup, dq);
                mag_add(eps, eps, arb_radref(acb_realref(s))); mag_add(eps, eps, arb_radref(acb_imagref(s)));
                mag_zero(arb_radref(acb_realref(s))); mag_zero(arb_radref(acb_imagref(s)));
            }
            acb_add_error_mag(s, eps);
            mag_clear(eps); mag_clear(qup); mag_clear(dq); mag_clear(sup); mag_clear(tm); acb_clear(qm);
        }
        acb_mul(s, s, Xc, PREC); acb_mul_2exp_si(s, s, 1);
        /* (E1): 4 e^{2u} (M+1) |q|^{M+1} / (1-|q|)^2 */
        acb_abs(aq, q, PREC); ub(aq, aq);
        arb_pow_ui(err, aq, M + 1, PREC); arb_mul_si(err, err, 4 * (M + 1), PREC); arb_mul(err, err, ex, PREC);
        arb_sub_ui(t1, aq, 1, PREC); arb_mul(t1, t1, t1, PREC); arb_div(err, err, t1, PREC);
        arb_add_error(acb_realref(s), err); arb_add_error(acb_imagref(s), err);
        acb_set(Phi + j, s);
        arb_clear(u); arb_clear(ex); arb_clear(t1); arb_clear(err); arb_clear(aq); acb_clear(Xc); acb_clear(q); acb_clear(s);
    }
    char fn[64]; sprintf(fn, "samples_%ld.txt", (long) Xint);
    FILE *f = fopen(fn, "w");
    for (j = 0; j <= J; j++) write_acb(f, Phi + j);
    fclose(f);
    flint_printf("Phi(0+iv) = "); acb_printn(Phi, 30, 0); flint_printf("\nwritten %s\n", fn);
}


static void mode_msamples(slong Mdir)
{
    slong j, nmod = 0;
    slong M0 = Mdir + 2; if (M0 < MOD_AMAX) M0 = MOD_AMAX;
    flint_printf("msamples: X=%wd J=%wd U=%.6f direct up to M=%wd, modular otherwise, prec=%wd\n", Xint, J, Ud, Mdir, PREC);
    make_an(M0);
    for (j = 1; j <= M0; j++) if (labs(an[j]) > 2 * j) { flint_printf("|a_n|>2n?!\n"); flint_abort(); }
    acb_ptr Phi = _acb_vec_init(J + 1);
    #pragma omp parallel for schedule(dynamic, 256) reduction(+:nmod)
    for (j = 0; j <= J; j++)
    {
        slong M = (slong) ceil(160.0 / (c0d * exp(2.0 * (double) j / (double) Xint))) + 1;
        if (M > Mdir) { sample_modular(Phi + j, j); nmod++; continue; }
        arb_t u, ex, t1, err, aq; acb_t Xc, q, s; slong n;
        arb_init(u); arb_init(ex); arb_init(t1); arb_init(err); arb_init(aq); acb_init(Xc); acb_init(q); acb_init(s);
        arb_set_si(u, j); arb_div_si(u, u, Xint, PREC);
        arb_mul_2exp_si(ex, u, 1); arb_exp(ex, ex, PREC);
        arb_sin_cos(acb_realref(Xc), acb_imagref(Xc), delta, PREC);
        acb_mul_arb(Xc, Xc, ex, PREC);
        acb_mul_arb(q, Xc, pi, PREC); acb_mul_2exp_si(q, q, 1); acb_div_arb(q, q, sqrtN, PREC); acb_neg(q, q); acb_exp(q, q, PREC);
        acb_zero(s);
        for (n = M; n >= 1; n--) { acb_mul(s, s, q, PREC); acb_add_si(s, s, an[n], PREC); }
        acb_mul(s, s, q, PREC);
        acb_mul(s, s, Xc, PREC); acb_mul_2exp_si(s, s, 1);
        acb_abs(aq, q, PREC); ub(aq, aq);
        arb_pow_ui(err, aq, M + 1, PREC); arb_mul_si(err, err, 4 * (M + 1), PREC); arb_mul(err, err, ex, PREC);
        arb_sub_ui(t1, aq, 1, PREC); arb_mul(t1, t1, t1, PREC); arb_div(err, err, t1, PREC);
        arb_add_error(acb_realref(s), err); arb_add_error(acb_imagref(s), err);
        acb_set(Phi + j, s);
        arb_clear(u); arb_clear(ex); arb_clear(t1); arb_clear(err); arb_clear(aq); acb_clear(Xc); acb_clear(q); acb_clear(s);
    }
    double maxrad = 0; for (j = 0; j <= J; j++) { double r = mag_get_d(arb_radref(acb_realref(Phi + j))) / (1e-300 + fabs(arf_get_d(arb_midref(acb_realref(Phi + j)), ARF_RND_NEAR))); if (r > maxrad && fabs(arf_get_d(arb_midref(acb_realref(Phi + j)), ARF_RND_NEAR)) > 1e-200) maxrad = r; }
    char fn[64]; sprintf(fn, "samples_%ld.txt", (long) Xint);
    FILE *f = fopen(fn, "w");
    for (j = 0; j <= J; j++) write_acb(f, Phi + j);
    fclose(f);
    flint_printf("modular samples: %wd of %wd; largest relative radius of a real part %.3e\n", nmod, J + 1, maxrad);
    flint_printf("Phi(0+iv) = "); acb_printn(Phi, 30, 0); flint_printf("\nwritten %s\n", fn);
}

/* comparison of the two methods at nodes j = j0, j0+step, ... */
static void mode_cmp(slong j0, slong step, slong cnt)
{
    slong M0 = (slong) ceil(160.0 / c0d) + 2; if (M0 < MOD_AMAX) M0 = MOD_AMAX;
    make_an(M0);
    for (slong i = 0; i < cnt; i++)
    {
        slong j = j0 + i * step;
        acb_t m, dd, q, Xc; arb_t u, ex; slong n, M;
        acb_init(m); acb_init(dd); acb_init(q); acb_init(Xc); arb_init(u); arb_init(ex);
        sample_modular(m, j);
        arb_set_si(u, j); arb_div_si(u, u, Xint, PREC); arb_mul_2exp_si(ex, u, 1); arb_exp(ex, ex, PREC);
        arb_sin_cos(acb_realref(Xc), acb_imagref(Xc), delta, PREC); acb_mul_arb(Xc, Xc, ex, PREC);
        acb_mul_arb(q, Xc, pi, PREC); acb_mul_2exp_si(q, q, 1); acb_div_arb(q, q, sqrtN, PREC); acb_neg(q, q); acb_exp(q, q, PREC);
        M = (slong) ceil(160.0 / (c0d * exp(2.0 * (double) j / (double) Xint))) + 1; if (M > M0) M = M0;
        acb_zero(dd); for (n = M; n >= 1; n--) { acb_mul(dd, dd, q, PREC); acb_add_si(dd, dd, an[n], PREC); }
        acb_mul(dd, dd, q, PREC); acb_mul(dd, dd, Xc, PREC); acb_mul_2exp_si(dd, dd, 1);
        acb_sub(q, m, dd, PREC);
        flint_printf("j=%wd M=%wd  modular ", j, M); acb_printn(m, 20, 0); flint_printf("\n         direct  "); acb_printn(dd, 20, 0);
        flint_printf("\n         |diff| "); { arb_t a; arb_init(a); acb_abs(a, q, 64); arb_printn(a, 5, 0); arb_clear(a); } flint_printf("\n");
        acb_clear(m); acb_clear(dd); acb_clear(q); acb_clear(Xc); arb_clear(u); arb_clear(ex);
    }
}

static acb_ptr load_samples(void)
{
    char fn[64]; sprintf(fn, "samples_%ld.txt", (long) Xint);
    FILE *f = fopen(fn, "r"); if (!f) { printf("no samples file\n"); exit(1); }
    acb_ptr Phi = _acb_vec_init(J + 1);
    char *line = NULL; size_t cap = 0; slong j;
    for (j = 0; j <= J; j++)
    {
        if (getline(&line, &cap, f) < 0 || arb_load_str(acb_realref(Phi + j), line)) { printf("load error\n"); exit(1); }
        if (getline(&line, &cap, f) < 0 || arb_load_str(acb_imagref(Phi + j), line)) { printf("load error\n"); exit(1); }
    }
    fclose(f); free(line);
    return Phi;
}

/* moments mu_n(zc) = h sum_{j=-J..J} G_j e^{i zc u_j} (i zeta_j)^n / n!,  n < n_max,
   G_j = e^{tc zeta_j^2} Phi_j, zeta_j = u_j + i v  (use_zeta) or (i u_j)^n (use_zeta = 0);
   also S = h sum_j |G_j e^{i zc u_j}| (upper bound) */
static void moments(acb_ptr mu, arb_t S, acb_srcptr Phi, const arb_t tc, const acb_t zc, slong nmax, int use_zeta)
{
    int nth = omp_get_max_threads(), th;
    acb_ptr *part = malloc(nth * sizeof(acb_ptr)); arb_ptr Sp = _arb_vec_init(nth);
    for (th = 0; th < nth; th++) part[th] = _acb_vec_init(nmax);
    #pragma omp parallel
    {
        int me = omp_get_thread_num(); slong j, n;
        acb_t zeta, iz, G, e1, e2, p1, p2, tt; arb_t u, ab;
        acb_init(zeta); acb_init(iz); acb_init(G); acb_init(e1); acb_init(e2); acb_init(p1); acb_init(p2); acb_init(tt); arb_init(u); arb_init(ab);
        #pragma omp for schedule(static)
        for (j = 0; j <= J; j++)
        {
            arb_set_si(u, j); arb_div_si(u, u, Xint, PREC);
            acb_set_arb_arb(zeta, u, vsh);
            acb_mul(G, zeta, zeta, PREC); acb_mul_arb(G, G, tc, PREC); acb_exp(G, G, PREC); acb_mul(G, G, Phi + j, PREC);
            /* e1 = G e^{i zc u},  e2 = conj(G) e^{-i zc u} */
            acb_mul_arb(tt, zc, u, PREC); acb_mul_onei(tt, tt); acb_exp(e1, tt, PREC);
            acb_neg(tt, tt); acb_exp(e2, tt, PREC);
            acb_mul(e1, e1, G, PREC); acb_conj(G, G); acb_mul(e2, e2, G, PREC);
            if (j == 0) acb_zero(e2);
            acb_abs(ab, e1, PREC); arb_add(Sp + me, Sp + me, ab, PREC);
            acb_abs(ab, e2, PREC); arb_add(Sp + me, Sp + me, ab, PREC);
            if (use_zeta) acb_mul_onei(iz, zeta); else { acb_zero(iz); arb_set(acb_imagref(iz), u); }
            acb_set(p1, e1); acb_set(p2, e2);
            for (n = 0; n < nmax; n++)
            {
                if (n > 0) { acb_mul(p1, p1, iz, PREC); acb_div_si(p1, p1, n, PREC);
                             acb_conj(tt, iz); acb_mul(p2, p2, tt, PREC); acb_div_si(p2, p2, n, PREC); }
                acb_add(part[me] + n, part[me] + n, p1, PREC);
                acb_add(part[me] + n, part[me] + n, p2, PREC);
            }
        }
        acb_clear(zeta); acb_clear(iz); acb_clear(G); acb_clear(e1); acb_clear(e2); acb_clear(p1); acb_clear(p2); acb_clear(tt); arb_clear(u); arb_clear(ab);
    }
    slong n; _acb_vec_zero(mu, nmax); arb_zero(S);
    for (th = 0; th < nth; th++) { for (n = 0; n < nmax; n++) acb_add(mu + n, mu + n, part[th] + n, PREC); arb_add(S, S, Sp + th, PREC); _acb_vec_clear(part[th], nmax); }
    for (n = 0; n < nmax; n++) acb_mul_arb(mu + n, mu + n, hstep, PREC);
    arb_mul(S, S, hstep, PREC); ub(S, S);
    free(part); _arb_vec_clear(Sp, nth);
}

/* ---------- point evaluation: H_t(z) ---------- */
static void mode_point(double t, double re, double im)
{
    acb_ptr Phi = load_samples(); acb_t zc, mu, f; arb_t tc, S, e;
    acb_init(zc); acb_init(mu); acb_init(f); arb_init(tc); arb_init(S); arb_init(e);
    arb_set_d(tc, t); acb_set_d_d(zc, re, im);
    moments(mu, S, Phi, tc, zc, 1, 1);
    global_err(e, t, fabs(im), fabs(re));
    arb_add_error(acb_realref(mu), e); arb_add_error(acb_imagref(mu), e);
    flint_printf("Hhat_t(z) = "); acb_printn(mu, 30, 0);
    acb_mul_arb(f, zc, vsh, PREC); acb_neg(f, f); acb_exp(f, f, PREC); acb_mul(mu, mu, f, PREC);
    flint_printf("\nH_t(z)    = "); acb_printn(mu, 30, 0); flint_printf("\n(global error "); arb_printn(e, 5, 0); flint_printf(", S="); arb_printn(S, 5, 0); flint_printf(")\n");
}

/* L(s) from Hhat(z), z = -2i(s-1):  L = Hhat e^{-zv} / ((sqrtN/2pi)^s Gamma(s)) */
static void L_from_Hhat(acb_t L, const acb_t Hh, const acb_t z)
{
    acb_t s, e, t; arb_t lg; acb_init(s); acb_init(e); acb_init(t); arb_init(lg);
    acb_mul_onei(s, z); acb_mul_2exp_si(s, s, -1); acb_add_ui(s, s, 1, PREC);     /* s = 1 + iz/2 */
    acb_mul_arb(e, z, vsh, PREC); acb_neg(e, e);
    arb_mul_2exp_si(lg, pi, 1); arb_div(lg, sqrtN, lg, PREC); arb_log(lg, lg, PREC);
    acb_mul_arb(t, s, lg, PREC); acb_sub(e, e, t, PREC);
    acb_lgamma(t, s, PREC); acb_sub(e, e, t, PREC);
    acb_exp(e, e, PREC); acb_mul(L, Hh, e, PREC);
    acb_clear(s); acb_clear(e); acb_clear(t); arb_clear(lg);
}

/* ---------- zeros ---------- */
static void mode_zeros(slong K, slong P)
{
    acb_ptr Phi = load_samples();
    slong N = 0, j, k, m, i, a, b;
    /* the least N >= 2J+2 of the form 2^a * {1,3,5,7}; acb_dft_precomp handles any length */
    for (b = 1; b <= 7; b += 2) for (a = 1; ; a *= 2) if (b * a >= 2 * J + 2) { if (N == 0 || b * a < N) N = b * a; break; }
    arb_t Dz, S0, ab, Rrem, eps, err, x, w, zpt, val, Xarb;
    arb_init(Dz); arb_init(S0); arb_init(ab); arb_init(Rrem); arb_init(eps); arb_init(err); arb_init(x); arb_init(w); arb_init(zpt); arb_init(val); arb_init(Xarb);
    arb_set_si(Xarb, Xint);
    arb_mul_si(Dz, hstep, N, PREC); arb_div(Dz, pi, Dz, PREC); arb_mul_2exp_si(Dz, Dz, 1);    /* 2pi/(N h) */
    double Dzd = arf_get_d(arb_midref(Dz), ARF_RND_NEAR);
    slong mmax = (slong) floor((double) Xint / Dzd) + 2;
    flint_printf("zeros: X=%wd N=%wd Dz=%.6f mmax=%wd K=%wd P=%wd coefprec=%wd\n", Xint, N, Dzd, mmax, K, P, CPREC);
    for (j = 0; j <= J; j++) { acb_abs(ab, Phi + j, PREC); if (j) arb_mul_2exp_si(ab, ab, 1); arb_add(S0, S0, ab, PREC); }
    arb_mul(S0, S0, hstep, PREC); ub(S0, S0);
    arb_mul(x, Dz, Uex, PREC); arb_mul_2exp_si(x, x, -1); ub(x, x); rho(Rrem, x, K); arb_mul(Rrem, Rrem, S0, PREC);
    global_err(eps, 0.0, 0.0, (double) Xint + 1.0);
    arb_add(err, Rrem, eps, PREC); ub(err, err);
    flint_printf("S0="); arb_printn(S0, 5, 0); flint_printf("  Taylor remainder="); arb_printn(Rrem, 5, 0); flint_printf("  global="); arb_printn(eps, 5, 0); flint_printf("\n");

    arb_ptr coef = _arb_vec_init((mmax + 1) * K);
    acb_ptr val_j = _acb_vec_init(J + 1), arr = _acb_vec_init(N), out = _acb_vec_init(N);
    acb_dft_pre_t pre; acb_dft_precomp_init(pre, N, PREC);
    for (j = 0; j <= J; j++) acb_mul_arb(val_j + j, Phi + j, hstep, PREC);
    acb_t iu; acb_init(iu);
    for (k = 0; k < K; k++)
    {
        if (k > 0)
            for (j = 0; j <= J; j++) { arb_set_si(x, j); arb_div_si(x, x, Xint, PREC); arb_div_si(x, x, k, PREC);
                acb_mul_arb(val_j + j, val_j + j, x, PREC); acb_mul_onei(val_j + j, val_j + j); }
        _acb_vec_zero(arr, N);
        for (j = 0; j <= J; j++) { acb_set(arr + j, val_j + j); if (j) acb_conj(arr + N - j, val_j + j); }
        acb_dft_inverse_precomp(out, arr, pre, PREC);
        for (m = 0; m <= mmax; m++)
        {
            acb_mul_ui(out + m, out + m, (ulong) N, PREC);   /* the inverse DFT divides by N */
            if (!arb_contains_zero(acb_imagref(out + m))) { flint_printf("imag part not zero at m=%wd k=%wd\n", m, k); flint_abort(); }
            arb_set_round(coef + m * K + k, acb_realref(out + m), CPREC);
        }
        if (k % 8 == 0) { flint_printf("  fft %wd done\n", k); fflush(stdout); }
    }
    acb_dft_precomp_clear(pre); _acb_vec_clear(arr, N); _acb_vec_clear(out, N);

    /* Hhat(0) = Lambda(1) */
    arb_set(val, coef + 0); arb_add_error(val, err);
    flint_printf("Lambda(1,E) = "); arb_printn(val, 25, 0);
    arb_mul_2exp_si(x, pi, 1); arb_div(x, x, sqrtN, PREC); arb_mul(x, x, val, PREC);
    flint_printf("\nL(1,E)      = "); arb_printn(x, 25, 0); flint_printf("\n");

    /* sign changes on (0, X] */
    int rank0 = arb_is_positive(val);
    slong changes = 0, undecided = 0, npts = 0; int last = 0;
    double minratio = 1e300;
    for (m = 0; m <= mmax; m++)
        for (i = 0; i < P; i++)
        {
            arb_set_si(w, 2 * i + 1 - P); arb_div_si(w, w, 2 * P, PREC); arb_mul(w, w, Dz, PREC);
            arb_mul_si(zpt, Dz, m, PREC); arb_add(zpt, zpt, w, PREC);
            if (!arb_is_positive(zpt) || !arb_le(zpt, Xarb)) continue;
            _arb_poly_evaluate(val, coef + m * K, K, w, PREC);
            double rat = fabs(arf_get_d(arb_midref(val), ARF_RND_NEAR)) / arf_get_d(arb_midref(err), ARF_RND_NEAR);
            arb_add_error(val, err);
            npts++;
            int sg = arb_is_positive(val) ? 1 : (arb_is_negative(val) ? -1 : 0);
            if (sg == 0) { undecided++; continue; }
            if (rat < minratio) minratio = rat;
            if (last != 0 && sg != last) changes++;
            last = sg;
        }
    flint_printf("points=%wd undecided=%wd sign changes on (0,X] = %wd  (min |value|/error among decided = %.3e)\n", npts, undecided, changes, minratio);

    /* N(T) by the argument principle: arg L along s = sigma + iT, sigma from 3 to 1 */
    slong K2 = 60, nseg = 800, c;
    acb_ptr mu = _acb_vec_init(K2), sh = _acb_vec_init(K2);
    acb_t zc, z, om, Hh, Lprev, Lcur, Lseg, r; arb_t S, rem, e2, argsum, tc0, theta, rr;
    acb_init(zc); acb_init(z); acb_init(om); acb_init(Hh); acb_init(Lprev); acb_init(Lcur); acb_init(Lseg); acb_init(r);
    arb_init(S); arb_init(rem); arb_init(e2); arb_init(argsum); arb_init(tc0); arb_init(theta); arb_init(rr);
    global_err(e2, 0.0, 4.1, (double) Xint + 1.0);
    int ok = 1;
    for (c = 0; c < 4; c++)
    {   /* centre zc = X - i(3.5 - c): covers Im z in [-4+c, -3+c], i.e. sigma from 3-c/2 down to 2.5-c/2 */
        acb_set_si(zc, Xint); arb_set_d(acb_imagref(zc), -(3.5 - (double) c));
        moments(mu, S, Phi, tc0, zc, K2, 0);
        arb_set_d(x, 0.55); arb_mul(x, x, Uex, PREC); ub(x, x); rho(rem, x, K2); arb_mul(rem, rem, S, PREC); arb_add(rem, rem, e2, PREC); ub(rem, rem);
        for (i = 0; i <= nseg / 4; i++)
        {
            /* node i: Im z = -4 + c + i*(4/nseg) */
            double yn = -4.0 + (double) c + (double) i * 4.0 / (double) nseg, half = 2.0 / (double) nseg;
            acb_zero(om); arb_set_d(acb_imagref(om), yn + 3.5 - (double) c);
            _acb_poly_evaluate(Hh, mu, K2, om, PREC);
            arb_add_error(acb_realref(Hh), rem); arb_add_error(acb_imagref(Hh), rem);
            acb_add(z, zc, om, PREC); L_from_Hhat(Lcur, Hh, z);
            if (c == 0 && i == 0)
            {
                flint_printf("L(3+iT)  = "); acb_printn(Lcur, 20, 0); flint_printf("\n");
                if (!arb_is_positive(acb_realref(Lcur))) { ok = 0; flint_printf("Re L(3+iT) not positive\n"); }
                acb_arg(argsum, Lcur, PREC);
            }
            else if (i > 0)
            {
                acb_conj(r, Lprev); acb_mul(r, r, Lcur, PREC);
                if (!arb_is_positive(acb_realref(r))) { ok = 0; flint_printf("node half-plane test failed c=%wd i=%wd\n", c, i); }
                acb_arg(rr, r, PREC); arb_add(argsum, argsum, rr, PREC);
            }
            if (i > 0)
            {   /* enclosure on the segment between node i-1 and node i: shift to its midpoint */
                acb_zero(om); arb_set_d(acb_imagref(om), yn - half + 3.5 - (double) c);
                _acb_vec_set(sh, mu, K2); _acb_poly_taylor_shift(sh, om, K2, PREC);
                acb_t ob; acb_init(ob); arb_zero(acb_imagref(ob)); arb_zero(acb_realref(ob));
                mag_set_d(arb_radref(acb_imagref(ob)), half * 1.0000001);
                _acb_poly_evaluate(Hh, sh, K2, ob, PREC);
                arb_add_error(acb_realref(Hh), rem); arb_add_error(acb_imagref(Hh), rem);
                acb_add(z, zc, om, PREC); acb_add(z, z, ob, PREC); L_from_Hhat(Lseg, Hh, z);
                acb_conj(r, Lprev); acb_mul(r, r, Lseg, PREC);
                if (!arb_is_positive(acb_realref(r))) { ok = 0; flint_printf("segment half-plane test failed c=%wd i=%wd\n", c, i); }
                acb_clear(ob);
            }
            acb_set(Lprev, Lcur);
        }
    }
    flint_printf("L(1+iT)  = "); acb_printn(Lcur, 20, 0); flint_printf("\narg L(1+iT) (continuous) = "); arb_printn(argsum, 20, 0); flint_printf("\n");
    /* theta(T) = T log(sqrtN/2pi) + Im lgamma(1+iT), T = X/2 */
    acb_t s1; acb_init(s1); acb_one(s1); arb_set_si(acb_imagref(s1), Xint); arb_mul_2exp_si(acb_imagref(s1), acb_imagref(s1), -1);
    acb_lgamma(r, s1, PREC);
    arb_mul_2exp_si(x, pi, 1); arb_div(x, sqrtN, x, PREC); arb_log(x, x, PREC); arb_mul(x, x, acb_imagref(s1), PREC);
    arb_add(theta, x, acb_imagref(r), PREC);
    arb_div(x, theta, pi, PREC); flint_printf("theta(T)/pi = "); arb_printn(x, 20, 0); flint_printf("\n");
    arb_add(x, theta, argsum, PREC); arb_div(x, x, pi, PREC);
    flint_printf("N(T) = (theta + arg L)/pi = "); arb_printn(x, 20, 0); flint_printf("\n");
    fmpz_t Nz; fmpz_init(Nz);
    int uniq = arb_get_unique_fmpz(Nz, x);
    flint_printf("argument-principle tests ok=%d  unique integer=%d  N(T)=", ok, uniq); fmpz_print(Nz);
    flint_printf("\nRESULT: %s\n", (ok && rank0 && uniq && fmpz_equal_si(Nz, changes)) ? "CERTIFIED: all zeros with 0<gamma<=T are simple and on the line" : "NOT CERTIFIED");
}

/* ---------- barrier ---------- */
typedef struct { acb_ptr mu; slong K, L; arb_t err; double xc, yc, tc; } model_t;

int check_cell_full(const model_t *, double, double, double, double, double, double, int, slong *, double *);

static void mode_barrier(slong X0, slong t0n, slong t0d, slong y2n, slong y2d)
{
    acb_ptr Phi = load_samples();
    double t0 = (double) t0n / (double) t0d, y02 = (double) y2n / (double) y2d;
    slong K = 56, L = 28, nmom = K + 2 * L, nsl = (slong) ceil(t0 / 0.02 - 1e-9), sl, n, k, l;
    double dt = t0 / (double) nsl;
    flint_printf("barrier: X0=%wd t0=%.4f y0^2=%.4f slabs=%wd K=%wd L=%wd\n", X0, t0, y02, nsl, K, L);
    if ((double) X0 + 1.0 > (double) Xint) { flint_printf("samples do not cover X0+1\n"); return; }
    int allok = 1; slong totcells = 0; double minmargin = 1e300;
    acb_ptr mu = _acb_vec_init(nmom);
    for (sl = 0; sl < nsl; sl++)
    {
        double tlo = sl * dt, thi = (sl + 1) * dt, tcd = 0.5 * (tlo + thi);
        /* y_b is decreasing in t: lowest floor of the slab is y_b(thi) = sqrt(y0^2 + 2(t0 - thi)); round down */
        double ylo = sqrt(y02 + 2.0 * (t0 - thi)) * (1.0 - 1e-9) - 1e-9, yhi = 1.0;
        model_t M; M.K = K; M.L = L; M.mu = mu; M.xc = (double) X0 + 0.5; M.yc = 0.5 * (ylo + yhi); M.tc = tcd; arb_init(M.err);
        double r = sqrt(0.25 + 0.25 * (yhi - ylo) * (yhi - ylo)) * 1.000001, sm = 0.5 * dt * 1.000001;
        acb_t zc; arb_t tc, S, Zm, x, y, r1, r2, e, g; acb_init(zc); arb_init(tc); arb_init(S); arb_init(Zm); arb_init(x); arb_init(y); arb_init(r1); arb_init(r2); arb_init(e); arb_init(g);
        acb_set_d_d(zc, M.xc, M.yc); arb_set_d(tc, tcd);
        moments(mu, S, Phi, tc, zc, nmom, 1);
        /* remainder: S [ rho_K(r Zm) e^{sm Zm^2} + e^{r Zm} rho_L(sm Zm^2) ],  Zm = sqrt(U^2+v^2) */
        arb_mul(Zm, Uex, Uex, PREC); arb_mul(x, vsh, vsh, PREC); arb_add(Zm, Zm, x, PREC); arb_sqrt(Zm, Zm, PREC); ub(Zm, Zm);
        arb_set_d(x, r); arb_mul(x, x, Zm, PREC); ub(x, x); rho(r1, x, K);
        arb_set_d(y, sm); arb_mul(y, y, Zm, PREC); arb_mul(y, y, Zm, PREC); ub(y, y); rho(r2, y, L);
        arb_exp(y, y, PREC); arb_mul(r1, r1, y, PREC); arb_exp(x, x, PREC); arb_mul(r2, r2, x, PREC);
        arb_add(e, r1, r2, PREC); arb_mul(e, e, S, PREC);
        global_err(g, thi, 1.0, (double) X0 + 1.0);
        arb_set_d(x, r); arb_mul(x, x, vsh, PREC); arb_exp(x, x, PREC); arb_mul(g, g, x, PREC);
        arb_add(M.err, e, g, PREC); ub(M.err, M.err);
        /* table full[l*K+k] = moment_{k+2l}/k!, so that c_{k,l} = full[l*K+k] (-1)^l / l! */
        acb_ptr full = _acb_vec_init(K * L); arb_t fk, fn; arb_init(fk); arb_init(fn);
        for (l = 0; l < L; l++) for (k = 0; k < K; k++)
        {   /* moment_{k+2l}/k! = mu[k+2l] * (k+2l)!/k! */
            arb_fac_ui(fn, k + 2 * l, PREC); arb_fac_ui(fk, k, PREC); arb_div(fn, fn, fk, PREC);
            acb_mul_arb(full + l * K + k, mu + k + 2 * l, fn, PREC);
        }
        /* run cells with a local model whose mu pointer is 'full' and a flag */
        slong nx = 20, ny = (slong) ceil((yhi - ylo) / 0.05), ix, iy, it, nt = 4, cells = 0; int ok = 1;
        #pragma omp parallel for collapse(2) schedule(dynamic) reduction(&:ok) reduction(+:cells)
        for (ix = 0; ix < nx; ix++) for (iy = 0; iy < ny; iy++)
        {
            /* build per-(x,y) values q_l on the cell, then loop t sub-cells; on failure fall back to recursive subdivision */
            double hx = 0.5 / nx, hy = 0.5 * (yhi - ylo) / ny, cx = (double) X0 + (2 * ix + 1) * hx, cy = ylo + (2 * iy + 1) * hy;
            slong kk, ll, tt2; double mm = 1e300; slong nc = 0;
            for (tt2 = 0; tt2 < nt; tt2++)
            {
                double slo = -0.5 * dt + tt2 * dt / nt, shi = slo + dt / nt;
                /* recursive checker on a model view */
                model_t V = M; V.mu = full;
                int rr = check_cell_full(&V, cx, cy, hx, hy, slo, shi, 0, &nc, &mm);
                ok &= rr;
            }
            cells += nc;
            #pragma omp critical
            { if (mm < minmargin) minmargin = mm; }
            (void) kk; (void) ll;
        }
        totcells += cells; allok &= ok;
        flint_printf(" slab %2wd t in [%.4f,%.4f] y in [%.5f,1] S=", sl, tlo, thi, ylo); arb_printn(S, 4, 0);
        flint_printf(" err="); arb_printn(M.err, 4, 0); flint_printf(" |mu0|="); arb_t a0; arb_init(a0); acb_abs(a0, mu, PREC); arb_printn(a0, 4, 0); arb_clear(a0);
        flint_printf(" cells=%wd ok=%d\n", cells, ok); fflush(stdout);
        _acb_vec_clear(full, K * L); arb_clear(fk); arb_clear(fn);
        acb_clear(zc); arb_clear(tc); arb_clear(S); arb_clear(Zm); arb_clear(x); arb_clear(y); arb_clear(r1); arb_clear(r2); arb_clear(e); arb_clear(g); arb_clear(M.err);
        (void) n;
    }
    flint_printf("total cells=%wd  min relative margin=%.4f\nRESULT: %s\n", totcells, minmargin,
        allok ? "CERTIFIED: H_t has no zero with X0<=Re z<=X0+1, y_b(t)<=Im z<=1, 0<=t<=t0" : "NOT CERTIFIED");
}

/* same as check_cell but reading the full table c_{k,l} l!(-1)^l = full[l*K+k] */
int check_cell_full(const model_t *M, double cx, double cy, double hx, double hy, double slo, double shi, int depth, slong *ncells, double *minmargin)
{
    slong K = M->K, L = M->L, k, l; int res = 0;
    acb_ptr pl = _acb_vec_init(K), ql = _acb_vec_init(L);
    acb_t w0, ob, sb, val; arb_t f, ab; acb_init(w0); acb_init(ob); acb_init(sb); acb_init(val); arb_init(f); arb_init(ab);
    acb_set_d_d(w0, cx - M->xc, cy - M->yc);
    acb_zero(ob); mag_set_d(arb_radref(acb_realref(ob)), hx * 1.0000001); mag_set_d(arb_radref(acb_imagref(ob)), hy * 1.0000001);
    for (l = 0; l < L; l++)
    {
        arb_fac_ui(f, l, PREC); if (l & 1) arb_neg(f, f);
        for (k = 0; k < K; k++) acb_div_arb(pl + k, M->mu + l * K + k, f, PREC);
        _acb_poly_taylor_shift(pl, w0, K, PREC);
        _acb_poly_evaluate(ql + l, pl, K, ob, PREC);
    }
    acb_zero(sb); arb_set_d(acb_realref(sb), 0.5 * (slo + shi)); mag_set_d(arb_radref(acb_realref(sb)), 0.5 * (shi - slo) * 1.0000001);
    _acb_poly_evaluate(val, ql, L, sb, PREC);
    acb_abs(ab, ql, PREC);
    arb_add_error(acb_realref(val), M->err); arb_add_error(acb_imagref(val), M->err);
    if (!acb_contains_zero(val))
    {
        res = 1; (*ncells)++;
        arf_t lo; arf_init(lo); acb_get_abs_lbound_arf(lo, val, PREC);
        double mg = arf_get_d(lo, ARF_RND_DOWN) / arf_get_d(arb_midref(ab), ARF_RND_NEAR);
        if (mg < *minmargin) *minmargin = mg;
        arf_clear(lo);
    }
    _acb_vec_clear(pl, K); _acb_vec_clear(ql, L); acb_clear(w0); acb_clear(ob); acb_clear(sb); acb_clear(val); arb_clear(f); arb_clear(ab);
    if (res) return 1;
    if (depth >= 5) {
        #pragma omp critical
        flint_printf("FAIL cell x=%.5f y=%.5f t in [%.6f,%.6f]\n", cx, cy, M->tc + slo, M->tc + shi);
        return 0; }
    int a, b, c2, all = 1; double sm = 0.5 * (slo + shi);
    for (a = -1; a <= 1; a += 2) for (b = -1; b <= 1; b += 2) for (c2 = 0; c2 < 2; c2++)
        all &= check_cell_full(M, cx + a * hx / 2, cy + b * hy / 2, hx / 2, hy / 2, c2 ? sm : slo, c2 ? shi : sm, depth + 1, ncells, minmargin);
    return all;
}

int main(int argc, char **argv)
{
    if (argc < 3) { printf("usage\n"); return 1; }
    slong X = atol(argv[2]);
    if (getenv("SEAM_PREC")) PREC = atol(getenv("SEAM_PREC"));
    init_params(X);
    if (!strcmp(argv[1], "samples")) mode_samples();
    else if (!strcmp(argv[1], "msamples")) mode_msamples(argc > 3 ? atol(argv[3]) : 600);
    else if (!strcmp(argv[1], "cmp")) mode_cmp(atol(argv[3]), atol(argv[4]), atol(argv[5]));
    else if (!strcmp(argv[1], "zeros")) mode_zeros(atol(argv[3]), atol(argv[4]));
    else if (!strcmp(argv[1], "barrier")) mode_barrier(atol(argv[3]), atol(argv[4]), atol(argv[5]), atol(argv[6]), atol(argv[7]));
    else if (!strcmp(argv[1], "point")) mode_point(atof(argv[3]), atof(argv[4]), atof(argv[5]));
    flint_cleanup_master();
    return 0;
}
