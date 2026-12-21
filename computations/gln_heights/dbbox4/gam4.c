/* gam4.c -- ball-arithmetic check of the Gamma-factor inequality of the strip lemma in degree four (Sym^3 of a curve):
   for u = -eps + i T' (T' in [0, Tmax]) and s = u + 1/2,
       |gamma(1-u)/gamma(u)| <= (|s+Q|/(2 pi))^{2(1+2eps)}   (q cancels),
   with gamma(u) = Gamma_C(u+1/2) Gamma_C(u+3/2) = Gamma_R(u+1/2) Gamma_R(u+3/2)^2 Gamma_R(u+5/2), Q = 2 + 2 eps.
   It checks f(T') = log|gamma(1-u)| - log|gamma(u)| - 2(1+2eps) log(|s+Q|/(2pi)) < 0 on [0, Tmax] by
   adaptive bisection, each piece a ball.   usage: gam4 epsnum epsden Tmax */
#include <stdio.h>
#include <stdlib.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_hypgeom.h>
#define PR 96
static arb_t eps, Q, logpi, log2pi, ex;
static void loggR(arb_t r, const acb_t z)   /* log|Gamma_R(z)| = -(Re z/2) log pi + Re lgamma(z/2) */
{ acb_t h, g; acb_init(h); acb_init(g); acb_mul_2exp_si(h, z, -1); acb_lgamma(g, h, PR);
  arb_mul(r, acb_realref(h), logpi, PR); arb_neg(r, r); arb_add(r, r, acb_realref(g), PR); acb_clear(h); acb_clear(g); }
static void f(arb_t res, const arb_t Tp)
{
    /* gamma_3(u) = Gamma_R(u+1/2) Gamma_R(u+3/2)^2 Gamma_R(u+5/2) = Gamma_C(u+1/2) Gamma_C(u+3/2) */
    acb_t u, w, z; arb_t x, y, h; acb_init(u); acb_init(w); acb_init(z); arb_init(x); arb_init(y); arb_init(h);
    arb_neg(acb_realref(u), eps); arb_set(acb_imagref(u), Tp);
    arb_zero(res); arb_set_d(h, 0.5);
    acb_neg(w, u);                                                     /* w = -u; 1-u+mu = w + 1 + mu */
    double mus[4] = {0.5, 1.5, 1.5, 2.5};
    for (int j = 0; j < 4; j++)
    {
        arb_set_d(y, 1 + mus[j]); acb_add_arb(z, w, y, PR); loggR(x, z); arb_add(res, res, x, PR);     /* + log|G_R(1-u+mu)| */
        arb_set_d(y, mus[j]); acb_add_arb(z, u, y, PR); loggR(x, z); arb_sub(res, res, x, PR);         /* - log|G_R(u+mu)| */
    }
    /* - ex log(|s+Q|/2pi), s + Q = (1/2 - eps + Q) + i T', ex = 2(1+2eps) */
    arb_set_d(x, 0.5); arb_sub(x, x, eps, PR); arb_add(x, x, Q, PR); arb_hypot(x, x, Tp, PR); arb_log(x, x, PR); arb_sub(x, x, log2pi, PR);
    arb_mul(x, x, ex, PR); arb_sub(res, res, x, PR);
    acb_clear(u); acb_clear(w); acb_clear(z); arb_clear(x); arb_clear(y); arb_clear(h);
}
static long npieces = 0; static double worst = -1e300;
static int check(double a, double b, int depth)
{
    arb_t Tp, r; arf_t lo, hi; arb_init(Tp); arb_init(r); arf_init(lo); arf_init(hi);
    arf_set_d(lo, a); arf_set_d(hi, b); arb_set_interval_arf(Tp, lo, hi, PR);
    f(r, Tp); int ok = arb_is_negative(r);
    if (ok) { npieces++; arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, r, PR); double d = arf_get_d(ub, ARF_RND_UP); if (d > worst) worst = d; arf_clear(ub); }
    else if (depth < 40) ok = check(a, (a + b) / 2, depth + 1) && check((a + b) / 2, b, depth + 1);
    else printf("FAIL near T' = %.10f: %s\n", a, arb_get_str(r, 10, 0));
    arb_clear(Tp); arb_clear(r); arf_clear(lo); arf_clear(hi);
    return ok;
}
int main(int argc, char **argv)
{
    if (argc < 4) { printf("usage: gam4 epsnum epsden Tmax\n"); return 1; }
    arb_init(eps); arb_init(Q); arb_init(logpi); arb_init(log2pi); arb_init(ex);
    arb_set_si(eps, atol(argv[1])); arb_div_si(eps, eps, atol(argv[2]), PR);
    double Tmax = atof(argv[3]);
    arb_set_d(Q, 2.0); arb_addmul_ui(Q, eps, 2, PR);
    arb_const_pi(logpi, PR); arb_mul_2exp_si(log2pi, logpi, 1); arb_log(logpi, logpi, PR); arb_log(log2pi, log2pi, PR);
    arb_mul_2exp_si(ex, eps, 1); arb_add_ui(ex, ex, 1, PR); arb_mul_2exp_si(ex, ex, 1);
    int ok = 1; double step = 1.0;
    for (double a = 0; a < Tmax - 1e-12; a += step) ok &= check(a, a + step, 0);
    printf("degree 4: eps = %s/%s, Q = 2 + 2 eps, T' in [0, %g]: %ld pieces, largest upper bound of f = %.3e\n", argv[1], argv[2], Tmax, npieces, worst);
    printf("RESULT: %s\n", ok ? "f < 0 on the whole range" : "NOT VERIFIED");
    return !ok;
}
