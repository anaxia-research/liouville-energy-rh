/* bar4.c -- barrier for the seam of degree four, H_{3,t} of Sym^3 of 11a1, in ball arithmetic.
   (The program bar3.c of degree three with the constants of degree four: four Gamma_R factors with 2 mu = 3, 5, 1, 3,
   q = 11^3, theta = pi, root number +1, and the bound for |Lambda| off the disc taken from the lemmas of degree four.)
   Claim checked: for every t in [0, t0], H_{3,t}(z) != 0 for X0 <= Re z <= X0 + 1, y_b(t) <= Im z <= 1,
   y_b(t) = (y0^2 + 2(t0 - t))^{1/2}.
   Method.  H_{3,t}(z) = E_v[ Lambda(1/2 + iz/2 + v sqrt(t/2)) ], v ~ N(0,1), Lambda = Lambda_3 (analytic normalisation,
   Lambda(u) = Lambda(1-u)), alpha = 1.  Around u_c = 1/2 + i z_c/2:
     (1) Lambda(u) g(u) = S(u) + e1(u) on |u - u_c| <= R0, S the windowed trapezoidal sum of the contour formula
         (the values A_l = Lambda(c + ilh) are read from the dump of the evaluator lsymd), |e1| <= exp(lE1) + exp(lE2)
         (the bounds of the evaluator, with sre = max(Re u, 1 - Re u) over the disc);
     (2) S is replaced by its Taylor polynomial of degree K, 1/g by its Taylor polynomial of degree K, and the product
         is truncated to degree K: Lambda = P + E on the disc, sup|E| <= epsE (all three remainders bounded);
     (3) the model M(w,t) = E_v[P(u_c + iw/2 + v sqrt(t/2))] is an exact polynomial in (w,t) (Gaussian moments);
     (4) H - M = E_v[(Lambda - P) 1_{|v|<=V}] + E_v[Lambda 1_{|v|>V}] - E_v[P 1_{|v|>V}], bounded by epsE, a global
         bound for |Lambda| (Euler product, convexity, functional equation, Stirling) and the coefficients of P.
   The model, truncated to degree J in t and KW in w (dropped part bounded), is evaluated on cells as a ball.
   usage: bar4 dumpfile X0 t0num t0den y2num y2den Zb eps [K R0 V J KW]  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_poly.h>
#include <flint/arb_poly.h>
#include <flint/arb_hypgeom.h>

static void arb_mul_d(arb_t r,const arb_t x,double d,slong prec){ arb_t t; arb_init(t); arb_set_d(t,d); arb_mul(r,x,t,prec); arb_clear(t);}
static void acb_mul_d(acb_t r,const acb_t x,double d,slong prec){ arb_t t; arb_init(t); arb_set_d(t,d); acb_mul_arb(r,x,t,prec); arb_clear(t);}
static char* acb_get_str(const acb_t z,slong d,int f){ static char buf[1024]; snprintf(buf,1024,"%s + i %s",arb_get_str(acb_realref(z),d,f),arb_get_str(acb_imagref(z),d,f)); return buf;}
static int M = 4, EPS = 1; static double MU2[4] = {3, 5, 1, 3};
static slong P; static double C_, D_, BETA, THETA, HH, Y_, YFAR;
static arb_t LOGQ, LOGPI;

/* ---- the error bounds of the evaluator lsym.c, copied verbatim ---- */
static double log_box_bound(double xl,double xh,double yl,double yh,double t0,double sre){
  slong pr=64; arb_t x,y,t,u,res; acb_t w,z,gm; arb_init(x);arb_init(y);arb_init(t);arb_init(u);arb_init(res);
  acb_init(w);acb_init(z);acb_init(gm);
  { arf_t a,b; arf_init(a);arf_init(b); arf_set_d(a,xl); arf_set_d(b,xh); arb_set_interval_arf(x,a,b,pr);
    arf_set_d(a,yl); arf_set_d(b,yh); arb_set_interval_arf(y,a,b,pr); arf_clear(a);arf_clear(b);}
  arb_zero(res);
  for(int j=0;j<M;j++){ arb_set_d(t,MU2[j]/2.0); arb_add(t,t,x,pr); arb_mul_2exp_si(t,t,-1);
    arb_set(acb_realref(z),t); arb_mul_2exp_si(acb_imagref(z),y,-1);
    acb_lgamma(gm,z,pr); arb_add(res,res,acb_realref(gm),pr);
    arb_mul(u,t,LOGPI,pr); arb_sub(res,res,u,pr); }
  arb_mul(t,x,LOGQ,pr); arb_mul_2exp_si(t,t,-1); arb_add(res,res,t,pr);
  arb_set_d(t,xl); arb_zeta(t,t,pr); arb_log(t,t,pr); arb_mul_si(t,t,M,pr); arb_add(res,res,t,pr);
  arb_set_d(t,0.5); arb_sub(t,x,t,pr); arb_sqr(t,t,pr); arb_set_d(u,t0); arb_sub(u,y,u,pr);
  { arb_t v; arb_init(v); arb_sqr(v,u,pr); arb_sub(t,t,v,pr); arb_mul_d(t,t,BETA,pr); arb_mul_d(u,u,THETA,pr); arb_add(t,t,u,pr); arb_clear(v);} arb_add(res,res,t,pr);
  arb_set_d(t,xl-sre); arb_log(t,t,pr); arb_sub(res,res,t,pr);
  arf_t ub; arf_init(ub); arb_get_ubound_arf(ub,res,pr); double r=arf_get_d(ub,ARF_RND_UP); arf_clear(ub);
  arb_clear(x);arb_clear(y);arb_clear(t);arb_clear(u);arb_clear(res);acb_clear(w);acb_clear(z);acb_clear(gm);
  if(!isfinite(r)) r=1e300; return r;
}
static double logaddexp(double a,double b){ if(a<b){double t=a;a=b;b=t;} return a+log1p(exp(b-a)); }
static double log_pref(double x,double xz,double xd,double sre){
  slong pr=64; arb_t t,u,res; arb_init(t);arb_init(u);arb_init(res); arb_zero(res);
  for(int j=0;j<M;j++){ arb_set_d(t,(x+MU2[j]/2.0)/2); arb_lgamma(u,t,pr); arb_add(res,res,u,pr); arb_mul(u,t,LOGPI,pr); arb_sub(res,res,u,pr);}
  arb_set_d(t,x/2); arb_mul(t,t,LOGQ,pr); arb_add(res,res,t,pr);
  arb_set_d(t,xz); arb_zeta(t,t,pr); arb_log(t,t,pr); arb_mul_si(t,t,M,pr); arb_add(res,res,t,pr);
  arf_t ub; arf_init(ub); arb_get_ubound_arf(ub,res,pr); double r=arf_get_d(ub,ARF_RND_UP); arf_clear(ub);
  arb_clear(t);arb_clear(u);arb_clear(res);
  return r + BETA*(x-0.5)*(x-0.5) - log(xd-sre);
}
static void error_bounds(double t0,double sre,double *lE1,double *lE2){
  double xs=1.0, ys=0.5; double lM=-1e300;
  for(double yl=t0-YFAR; yl<t0+YFAR-1e-9; yl+=ys) for(double xl=C_-D_; xl<C_+D_-1e-9; xl+=xs){
      double b=log_box_bound(xl,xl+xs,yl,yl+ys,t0,sre)+log(ys); lM=logaddexp(lM,b);}
  double lg = -BETA*YFAR*YFAR + THETA*YFAR; double den=2*BETA*YFAR-THETA; if(den<=0){fprintf(stderr,"Yfar too small\n");exit(1);}
  lM=logaddexp(lM, log_pref(C_+D_, C_-D_, C_-D_, sre) + log(2.0) + lg - log(den));
  *lE1 = log(2.0) + log(2.0) + lM - log(2*M_PI) - (2*M_PI*D_/HH) - log1p(-exp(-2*M_PI*D_/HH));
  double lS=-1e300;
  for(double yl=t0+Y_; yl<t0+YFAR-1e-9; yl+=ys){ double b=log_box_bound(C_,C_,yl,yl+ys,t0,sre)+log(1.0+ys/HH); lS=logaddexp(lS,b);}
  for(double yl=t0-YFAR; yl<t0-Y_-1e-9; yl+=ys){ double b=log_box_bound(C_,C_,yl,yl+ys,t0,sre)+log(1.0+ys/HH); lS=logaddexp(lS,b);}
  lS=logaddexp(lS, log_pref(C_,C_,C_,sre) + log(2.0) + lg + log(1.0 + 1.0/(HH*den)));
  *lE2 = log(2.0) + log(HH) - log(2*M_PI) + lS;
}
/* ------------------------------------------------------------------ */

static void mag_of(mag_t m, const arb_t x) { arb_get_mag(m, x); }
static void acb_abs_ub(arb_t r, const acb_t z) { acb_abs(r, z, 64); arb_add_error_mag(r, arb_radref(r)); }

/* log|Lambda_inf(s)|, s = sigma + i tau in the analytic normalisation: (s/2) log q + sum_j log|Gamma_R(s + mu_j)| */
static void loglaminf(arb_t r, const arb_t sig, const arb_t tau, slong pr)
{
    acb_t z, g; arb_t u; acb_init(z); acb_init(g); arb_init(u);
    arb_mul(r, sig, LOGQ, pr); arb_mul_2exp_si(r, r, -1);
    for (int j = 0; j < M; j++)
    {
        arb_set_d(u, MU2[j] / 2.0); arb_add(acb_realref(z), sig, u, pr); arb_set(acb_imagref(z), tau); acb_mul_2exp_si(z, z, -1);
        acb_lgamma(g, z, pr); arb_add(r, r, acb_realref(g), pr); arb_mul(u, acb_realref(z), LOGPI, pr); arb_sub(r, r, u, pr);
    }
    acb_clear(z); acb_clear(g); arb_clear(u);
}


/* E[(a + b|v|)^m 1_{|v|>V}] <= 2 (a+bV)^m e^{-lam V + lam^2/2} Phibar(V - lam),  lam = m b/(a + bV) */
static void Phibar(arb_t r, const arb_t z, slong pr)
{ arb_t x; arb_init(x); arb_sqrt_ui(x, 2, pr); arb_div(x, z, x, pr); arb_hypgeom_erfc(r, x, pr); arb_mul_2exp_si(r, r, -1); arb_clear(x); }
static void tailmom(arb_t res, slong m, const arb_t a, const arb_t b, const arb_t V)
{
    arb_t q, lam, x; arb_init(q); arb_init(lam); arb_init(x);
    arb_mul(q, b, V, 64); arb_add(q, q, a, 64);
    arb_mul_si(lam, b, m, 64); arb_div(lam, lam, q, 64);
    arb_pow_ui(res, q, m, 64);
    arb_mul(x, lam, V, 64); arb_neg(x, x); { arb_t y; arb_init(y); arb_sqr(y, lam, 64); arb_mul_2exp_si(y, y, -1); arb_add(x, x, y, 64); arb_clear(y); }
    arb_exp(x, x, 64); arb_mul(res, res, x, 64);
    arb_sub(x, V, lam, 64); Phibar(x, x, 64); arb_mul(res, res, x, 64); arb_mul_2exp_si(res, res, 1);
    arb_clear(q); arb_clear(lam); arb_clear(x);
}

static int J, KW; static acb_ptr coef;     /* coef[j*(KW+1)+k] multiplies t^j w^k */
static acb_ptr ncoef; static acb_t ELL; static mag_t TAILN; static int JN = 90, KN = 60;   /* N = M exp(-i l w/2 - t l^2/4), truncated */
static void nmodel(acb_t res, const acb_t w, const arb_t t, slong pr)
{
    acb_t inner, tt, e, x; acb_init(inner); acb_init(tt); acb_init(e); acb_init(x); acb_zero(res); acb_set_arb(tt, t);
    for (int j = JN; j >= 0; j--)
    {
        acb_zero(inner);
        for (int k = KN; k >= 0; k--) { acb_mul(inner, inner, w, pr); acb_add(inner, inner, ncoef + j * (KN + 1) + k, pr); }
        acb_mul(res, res, tt, pr); acb_add(res, res, inner, pr);
    }
    acb_add_error_mag(res, TAILN);
    acb_mul(e, ELL, w, pr); acb_mul_onei(e, e); acb_mul_2exp_si(e, e, -1);
    acb_sqr(x, ELL, pr); acb_mul_arb(x, x, t, pr); acb_mul_2exp_si(x, x, -2); acb_add(e, e, x, pr); acb_exp(e, e, pr);
    acb_mul(res, res, e, pr);
    acb_clear(inner); acb_clear(tt); acb_clear(e); acb_clear(x);
}
/* per-slab model: H(z_c + w, t_c + s) = e^{i ell w/2} ( sum_{j<=JS, k<=KN} sc[j][k] s^j w^k  +- STW ) +- (STS + ERR) */
static int JS = 12; static acb_ptr sc, scs; static mag_t STW, STS, ERR; static acb_t WC;
static void smodel(acb_t res, const acb_t w, const arb_t s, slong pr)
{
    acb_t inner, ss, e, om; acb_init(inner); acb_init(ss); acb_init(e); acb_init(om); acb_zero(res); acb_set_arb(ss, s); acb_sub(om, w, WC, pr);
    for (int j = JS; j >= 0; j--)
    {
        acb_zero(inner);
        for (int k = KN; k >= 0; k--) { acb_mul(inner, inner, om, pr); acb_add(inner, inner, scs + j * (KN + 1) + k, pr); }
        acb_mul(res, res, ss, pr); acb_add(res, res, inner, pr);
    }
    acb_clear(om);
    acb_add_error_mag(res, STW);
    acb_mul(e, ELL, w, pr); acb_mul_onei(e, e); acb_mul_2exp_si(e, e, -1); acb_exp(e, e, pr);
    acb_mul(res, res, e, pr); acb_add_error_mag(res, STS);
    acb_clear(inner); acb_clear(ss); acb_clear(e);
}
static acb_ptr EwG; static double rG;
/* build the slab model about t_c with half-width ht */
static void build_slab(double tcd, double ht)
{
    slong pr = P; acb_ptr m = _acb_vec_init((JS + 1) * (KW + 1)); arb_t tc, x, y, ab, bin, tot, sum; arb_init(tc); arb_init(x); arb_init(y); arb_init(ab); arb_init(bin); arb_init(tot); arb_init(sum);
    arb_set_d(tc, tcd);
    /* m[j'][k] = sum_{j >= j'} C(j, j') tc^{j-j'} coef[j][k], j' <= JS; and the tail over j' > JS */
    arb_zero(tot);
    for (int jp = 0; jp <= J; jp++)
        for (int k = 0; k <= KW; k++)
        {
            acb_t s_; acb_init(s_); acb_zero(s_);
            for (int j = jp; j <= J; j++) { arb_bin_uiui(bin, j, jp, pr); arb_pow_ui(x, tc, j - jp, pr); arb_mul(bin, bin, x, pr); acb_addmul_arb(s_, coef + j * (KW + 1) + k, bin, pr); }
            if (jp <= JS) acb_set(m + jp * (KW + 1) + k, s_);
            else { acb_abs(ab, s_, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_set_d(x, ht); arb_pow_ui(x, x, jp, 64); arb_mul(ab, ab, x, 64); arb_set_d(x, rG); arb_pow_ui(x, x, k, 64); arb_mul(ab, ab, x, 64); arb_add(tot, tot, ab, 64); }
            acb_clear(s_);
        }
    mag_zero(STS); arb_get_mag(STS, tot); mag_add(STS, STS, ERR);
    /* sc[j][k] = sum_b m[j][k-b] Ew[b], k <= KN; tail: sum |m[j][k']| ht^j r^k' (e^{be} - S_b(KN-k')) */
    for (int j = 0; j <= JS; j++)
        for (int k = 0; k <= KN; k++)
        {
            acb_t s_; acb_init(s_); acb_zero(s_);
            for (int b = (k > KW ? k - KW : 0); b <= k; b++) acb_addmul(s_, m + j * (KW + 1) + k - b, EwG + b, pr);
            acb_set(sc + j * (KN + 1) + k, s_); acb_clear(s_);
        }
    arb_t be, ex, term, Sb; arb_init(be); arb_init(ex); arb_init(term); arb_init(Sb);
    acb_abs(be, ELL, 256); arb_set_d(x, rG); arb_mul(be, be, x, 256); arb_mul_2exp_si(be, be, -1); arb_exp(ex, be, 256);
    arb_ptr Sbv = _arb_vec_init(KN + 1); arb_one(term); arb_one(Sbv); for (int b = 1; b <= KN; b++) { arb_mul(term, term, be, 256); arb_div_ui(term, term, b, 256); arb_add(Sbv + b, Sbv + b - 1, term, 256); }
    arb_zero(tot);
    for (int j = 0; j <= JS; j++) for (int k = 0; k <= KW; k++)
    {
        acb_abs(ab, m + j * (KW + 1) + k, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_set_d(x, ht); arb_pow_ui(x, x, j, 64); arb_mul(ab, ab, x, 64); arb_set_d(x, rG); arb_pow_ui(x, x, k, 64); arb_mul(ab, ab, x, 64);
        arb_sub(term, ex, Sbv + (KN - k), 256); { arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, term, 256); arb_set_arf(term, ub); arf_clear(ub); }
        arb_addmul(tot, ab, term, 64);
    }
    mag_zero(STW); arb_get_mag(STW, tot);
    _arb_vec_clear(Sbv, KN + 1); arb_clear(be); arb_clear(ex); arb_clear(term); arb_clear(Sb);
    _acb_vec_clear(m, (JS + 1) * (KW + 1)); arb_clear(tc); arb_clear(x); arb_clear(y); arb_clear(ab); arb_clear(bin); arb_clear(tot); arb_clear(sum);
}
/* scs = sc re-expanded about w = WC (exact polynomial shift) */
static void shift_block(double wr, double wi)
{
    arb_set_d(acb_realref(WC), wr); arb_set_d(acb_imagref(WC), wi);
    acb_poly_t p; acb_poly_init(p);
    for (int j = 0; j <= JS; j++)
    {
        acb_poly_zero(p); for (int k = 0; k <= KN; k++) acb_poly_set_coeff_acb(p, k, sc + j * (KN + 1) + k);
        acb_poly_taylor_shift(p, p, WC, P);
        for (int k = 0; k <= KN; k++) acb_poly_get_coeff_acb(scs + j * (KN + 1) + k, p, k);
    }
    acb_poly_clear(p);
}
static void model(acb_t res, const acb_t w, const arb_t t, slong pr)
{
    acb_t inner, tt; acb_init(inner); acb_init(tt); acb_zero(res); acb_set_arb(tt, t);
    for (int j = J; j >= 0; j--)
    {
        acb_zero(inner);
        for (int k = KW; k >= 0; k--) { acb_mul(inner, inner, w, pr); acb_add(inner, inner, coef + j * (KW + 1) + k, pr); }
        acb_mul(res, res, tt, pr); acb_add(res, res, inner, pr);
    }
    acb_clear(inner); acb_clear(tt);
}

static slong PC = 128; static long ncell = 0, nsub = 0; static double minrel = 1e300;
static double X0g, ycg, TCG;
/* cell: x in [xa,xb] (Re z), y in [ya,yb] (Im z), t in [ta,tb]; returns 1 if |H| > 0 proved on the cell */
static int cell(double xa, double xb, double ya, double yb, double ta, double tb, int depth)
{
    acb_t w, val; arb_t t, ab; arf_t lo, hi; acb_init(w); acb_init(val); arb_init(t); arb_init(ab); arf_init(lo); arf_init(hi);
    /* every interval is widened by 1e-12 on both sides, which covers the rounding of the double subtractions */
    arf_set_d(lo, xa - (X0g + 0.5) - 1e-12); arf_set_d(hi, xb - (X0g + 0.5) + 1e-12); arb_set_interval_arf(acb_realref(w), lo, hi, 64);
    arf_set_d(lo, ya - ycg - 1e-12); arf_set_d(hi, yb - ycg + 1e-12); arb_set_interval_arf(acb_imagref(w), lo, hi, 64);
    arf_set_d(lo, ta - TCG - 1e-12); arf_set_d(hi, tb - TCG + 1e-12); arb_set_interval_arf(t, lo, hi, 64);
    smodel(val, w, t, PC);
    int ok = !acb_contains_zero(val);
    if (ok)
    {
        ncell++;
        acb_abs(ab, val, 64);
        { arf_t l_, u_; arf_init(l_); arf_init(u_); arb_get_lbound_arf(l_, ab, 64); arb_get_ubound_arf(u_, ab, 64);
          if (arf_sgn(l_) > 0) { arf_div(l_, l_, u_, 64, ARF_RND_DOWN); double rel = arf_get_d(l_, ARF_RND_DOWN); if (rel < minrel) minrel = rel; }
          else minrel = 0; arf_clear(l_); arf_clear(u_); }
    }
    else if (depth < 6)
    {
        nsub++;
        double xm = (xa + xb) / 2, ym = (ya + yb) / 2, tm = (ta + tb) / 2;
        ok = cell(xa, xm, ya, ym, ta, tm, depth + 1) && cell(xm, xb, ya, ym, ta, tm, depth + 1) && cell(xa, xm, ym, yb, ta, tm, depth + 1) && cell(xm, xb, ym, yb, ta, tm, depth + 1)
          && cell(xa, xm, ya, ym, tm, tb, depth + 1) && cell(xm, xb, ya, ym, tm, tb, depth + 1) && cell(xa, xm, ym, yb, tm, tb, depth + 1) && cell(xm, xb, ym, yb, tm, tb, depth + 1);
    }
    else printf("FAIL: cell x [%.5f,%.5f] y [%.5f,%.5f] t [%.6f,%.6f]: %s\n", xa, xb, ya, yb, ta, tb, acb_get_str(val, 6, 0));
    acb_clear(w); acb_clear(val); arb_clear(t); arb_clear(ab); arf_clear(lo); arf_clear(hi);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc < 9) { fprintf(stderr, "usage: bar4 dumpfile X0 t0num t0den y2num y2den Zb epsnum/epsden-as-decimal [K R0 V J KW]\n"); return 1; }
    const char *dumpf = argv[1]; double X0 = atof(argv[2]);
    double t0 = atof(argv[3]) / atof(argv[4]), y2 = atof(argv[5]) / atof(argv[6]), y0 = sqrt(y2);
    double Zbd = atof(argv[7]), epsd = atof(argv[8]);
    int K = argc > 9 ? atoi(argv[9]) : 360; double R0 = argc > 10 ? atof(argv[10]) : 8.0, Vd = argc > 11 ? atof(argv[11]) : 14.0;
    J = argc > 12 ? atoi(argv[12]) : 60; KW = argc > 13 ? atoi(argv[13]) : 45;
    FILE *fd = fopen(dumpf, "r"); if (!fd) { perror("dump"); return 1; }
    int kk; long Pd, Nd; if (fscanf(fd, "%d %lf %lf %ld %ld", &kk, &C_, &HH, &Pd, &Nd) != 5 || kk != 3) { fprintf(stderr, "dump header\n"); return 1; }
    P = Pd + 64; D_ = getenv("BAR_D") ? atof(getenv("BAR_D")) : (C_ - 0.5) / 2; BETA = getenv("BAR_BETA") ? atof(getenv("BAR_BETA")) : 0.01; THETA = M_PI; Y_ = getenv("BAR_Y") ? atof(getenv("BAR_Y")) : 225; YFAR = getenv("BAR_YFAR") ? atof(getenv("BAR_YFAR")) : 603;
    arb_init(LOGQ); arb_init(LOGPI); arb_set_ui(LOGQ, 1331); arb_log(LOGQ, LOGQ, P); arb_const_pi(LOGPI, P); arb_log(LOGPI, LOGPI, P);
    double yc = (y0 + 1) / 2, r = sqrt(0.25 + (1 - yc) * (1 - yc)) + 1e-9;
    double tauc = (X0 + 0.5) / 2, ucr = 0.5 - yc / 2;
    double bt = sqrt(t0 / 2), R1 = r / 2 + Vd * bt;
    X0g = X0; ycg = yc;
    /* Omega = { d : |Re d| <= R1, |Im d| <= iota }, iota = 1/4 (= max |Re w|/2); it lies in the disc |d| <= ROm <= R0 */
    double iota = 0.25 + 1e-12, ROm = sqrt(R1 * R1 + iota * iota) + 1e-12;
    if (sqrt(R1 * R1 + 0.0625) >= R0) { fprintf(stderr, "R1 = %g too large for R0\n", R1); return 1; }
    printf("X0 = %.3f, t0 = %g, y0^2 = %g, z_c = X0 + 1/2 + %.6f i, r = %.6f, u_c = %.6f + %.4f i\n", X0, t0, y2, yc, r, ucr, tauc);
    printf("evaluator: c = %g, h = %g, d = %g, beta = %g, Y = %g, Yfar = %g, N = %ld, P = %ld; K = %d, R0 = %g, V = %g, R1 = %.4f, J = %d, KW = %d\n",
           C_, HH, D_, BETA, Y_, YFAR, Nd, (long) P, K, R0, Vd, R1, J, KW);
    /* (1) read A_l, |lh - tauc| <= Y */
    slong cap = 8192, nl = 0; slong *ls = malloc(cap * sizeof(slong)); acb_ptr A = _acb_vec_init(cap);
    { long l; static char a[40000], bs[40000], t1[20000], t2[100], t3[100], t4[100], u1[20000], u2[100], u3[100], u4[100];
      while (fscanf(fd, "%ld %19999s %99s %99s %99s %19999s %99s %99s %99s", &l, t1, t2, t3, t4, u1, u2, u3, u4) == 9)
      {
          snprintf(a, sizeof a, "%s %s %s %s", t1, t2, t3, t4); snprintf(bs, sizeof bs, "%s %s %s %s", u1, u2, u3, u4);
          double y = l * HH; if (fabs(y - tauc) > Y_) continue;
          if (nl == cap) { fprintf(stderr, "cap\n"); return 1; }
          ls[nl] = l; if (arb_load_str(acb_realref(A + nl), a) || arb_load_str(acb_imagref(A + nl), bs)) { fprintf(stderr, "load\n"); return 1; } nl++;
      } }
    fclose(fd);
    printf("nodes read: %ld, l from %ld to %ld\n", (long) nl, (long) ls[0], (long) ls[nl - 1]);
    if (ls[0] * HH > tauc - Y_ + HH || ls[nl - 1] * HH < tauc + Y_ - HH) { fprintf(stderr, "dump does not cover the window\n"); return 1; }
    double sre = fmax(ucr + R0, 1 - (ucr - R0));
    double lE1, lE2; error_bounds(tauc, sre, &lE1, &lE2);
    printf("log of the evaluator errors on the disc: discretisation %.2f, window %.2f (sre = %.3f)\n", lE1, lE2, sre);
    /* Taylor coefficients S_k of the windowed sum at u_c */
    acb_t uc, s0, w, iv, p, g, tmp; acb_init(uc); acb_init(s0); acb_init(w); acb_init(iv); acb_init(p); acb_init(g); acb_init(tmp);
    arb_set_d(acb_realref(uc), ucr); arb_set_d(acb_imagref(uc), tauc);
    arb_set_d(acb_realref(s0), 0.5); arb_set_d(acb_imagref(s0), tauc);
    arb_t hp, sumF, ab, x, y; arb_init(hp); arb_init(sumF); arb_init(ab); arb_init(x); arb_init(y);
    arb_const_pi(hp, P); arb_mul_2exp_si(hp, hp, 1); arb_inv(hp, hp, P); arb_set_d(ab, HH); arb_mul(hp, hp, ab, P);
    acb_ptr Sk = _acb_vec_init(K + 1); arb_zero(sumF);
    for (slong i = 0; i < nl; i++)
        for (int side = 0; side < 2; side++)
        {
            arb_set_d(acb_realref(w), side == 0 ? C_ : 1 - C_); arb_set_si(acb_imagref(w), ls[i]); arb_mul_d(acb_imagref(w), acb_imagref(w), HH, P);
            acb_sub(tmp, w, s0, P); acb_sqr(g, tmp, P); acb_mul_d(g, g, BETA, P); acb_mul_onei(iv, tmp); acb_mul_d(iv, iv, THETA, P); acb_sub(g, g, iv, P); acb_exp(g, g, P); acb_mul_arb(g, g, hp, P);
            if (side == 0) acb_mul(p, A + i, g, P); else { acb_conj(tmp, A + i); acb_mul(p, tmp, g, P); if (EPS < 0) acb_neg(p, p); acb_neg(p, p); }
            acb_sub(iv, w, uc, P); acb_inv(iv, iv, P); acb_mul(p, p, iv, P);
            acb_abs(ab, p, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_add(sumF, sumF, ab, 64);
            for (int k = 0; k <= K; k++) { acb_add(Sk + k, Sk + k, p, P); acb_mul(p, p, iv, P); }
        }
    double dist = fmin(C_ - ucr, ucr - (1 - C_)), rho = R0 / dist;
    arb_t e1, eS; arb_init(e1); arb_init(eS);
    arb_set_d(x, rho); arb_pow_ui(eS, x, K + 1, 64); arb_set_d(x, 1 - rho); arb_div(eS, eS, x, 64); arb_mul(eS, eS, sumF, 64);
    arb_set_d(x, lE1); arb_exp(e1, x, 64); arb_set_d(x, lE2); arb_exp(x, x, 64); arb_add(e1, e1, x, 64); arb_add(e1, e1, eS, 64);
    /* (2) 1/g(u_c + d) = exp(c0 + c1 d - beta d^2), a = u_c - s0 real */
    double a = ucr - 0.5;
    acb_t c0, c1; acb_init(c0); acb_init(c1);
    arb_set_d(acb_realref(c0), -BETA * a * a); arb_set_d(acb_imagref(c0), THETA * a);
    arb_set_d(acb_realref(c1), -2 * BETA * a); arb_set_d(acb_imagref(c1), THETA);
    acb_poly_t qd, Gs, Sp, Pf; acb_poly_init(qd); acb_poly_init(Gs); acb_poly_init(Sp); acb_poly_init(Pf);
    acb_poly_set_coeff_acb(qd, 0, c0); acb_poly_set_coeff_acb(qd, 1, c1); { acb_t c2; acb_init(c2); acb_set_d(c2, -BETA); acb_poly_set_coeff_acb(qd, 2, c2); acb_clear(c2); }
    acb_poly_exp_series(Gs, qd, K + 1, P);
    for (int k = 0; k <= K; k++) acb_poly_set_coeff_acb(Sp, k, Sk + k);
    acb_poly_mul(Pf, Sp, Gs, P);                                          /* degree 2K */
    /* majorant of the coefficients of exp(c1 d - beta d^2): exp(|c1| d + beta d^2); tail beyond K at R0 */
    arb_t eG, supG, supS, ehigh, epsE, a1; arb_init(eG); arb_init(supG); arb_init(supS); arb_init(ehigh); arb_init(epsE); arb_init(a1);
    {
        arb_poly_t mq, mg; arb_poly_init(mq); arb_poly_init(mg);
        acb_abs(a1, c1, 128); arb_add_error_mag(a1, arb_radref(a1));
        arb_poly_set_coeff_arb(mq, 1, a1); arb_set_d(x, BETA); arb_poly_set_coeff_arb(mq, 2, x);
        arb_poly_exp_series(mg, mq, K + 1, 256);
        /* tail of the majorant: maj_m <= exp(|c1| rh + beta rh^2)/rh^m (Cauchy, rh = 4 ROm), so
           sum_{m>K} maj_m ROm^m <= exp(|c1| rh + beta rh^2) 4^{-(K+1)} (4/3) */
        arb_set_d(x, 4 * ROm); arb_mul(eG, a1, x, 256); arb_set_d(ab, BETA); arb_mul(ab, ab, x, 256); arb_mul(ab, ab, x, 256); arb_add(eG, eG, ab, 256); arb_exp(eG, eG, 256);
        arb_set_ui(y, 4); arb_pow_ui(y, y, K + 1, 256); arb_div(eG, eG, y, 256); arb_mul_ui(eG, eG, 4, 256); arb_div_ui(eG, eG, 3, 256);
        arb_exp(x, acb_realref(c0), 128); arb_mul(eG, eG, x, 128);       /* times |e^{c0}| */
        /* sup of |1/g(u_c + d)| on Omega: exp(-beta (a + Re d)^2 + beta (Im d)^2 - theta Im d) <= exp(beta iota^2 + theta iota) */
        arb_set_d(supG, BETA * iota * iota + THETA * iota); arb_exp(supG, supG, 128);
        arb_poly_clear(mq); arb_poly_clear(mg);
    }
    /* sup |S_K| <= sum |S_k| R0^k;  tail of the product beyond degree K */
    arb_zero(supS); arb_set_d(x, ROm); arb_one(y);
    for (int k = 0; k <= K; k++) { acb_abs(ab, Sk + k, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_addmul(supS, ab, y, 64); arb_mul(y, y, x, 64); }
    arb_zero(ehigh); arb_pow_ui(y, x, K + 1, 64);
    for (int m = K + 1; m <= 2 * K; m++) { acb_t cm; acb_init(cm); acb_poly_get_coeff_acb(cm, Pf, m); acb_abs(ab, cm, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_addmul(ehigh, ab, y, 64); arb_mul(y, y, x, 64); acb_clear(cm); }
    /* epsE = e1 supG + supS eG + ehigh */
    arb_mul(epsE, e1, supG, 64); arb_addmul(epsE, supS, eG, 64); arb_add(epsE, epsE, ehigh, 64);
    acb_ptr pm = _acb_vec_init(K + 1); for (int m = 0; m <= K; m++) acb_poly_get_coeff_acb(pm + m, Pf, m);
    printf("on Omega: e1 %s, sup|1/g| %s, eG %s, sup|S_K| %s, ehigh %s, epsE %s\n",
           arb_get_str(e1, 3, 0), arb_get_str(supG, 3, 0), arb_get_str(eG, 3, 0), arb_get_str(supS, 3, 0), arb_get_str(ehigh, 3, 0), arb_get_str(epsE, 3, 0));
    { acb_abs(ab, pm + 0, 64); printf("|P(u_c)| = %s\n", arb_get_str(ab, 6, 0)); }
    /* (3) model coefficients c_{jk} = p_{2j+k} (2j+k)!/(k! j! 4^j) (i/2)^k, and the dropped part */
    coef = _acb_vec_init((J + 1) * (KW + 1));
    arb_t eM, tr, rr, fac; arb_init(eM); arb_init(tr); arb_init(rr); arb_init(fac); arb_zero(eM);
    arb_set_d(tr, t0); arb_set_d(rr, r);
    for (int j = 0; 2 * j <= K; j++)
        for (int k = 0; 2 * j + k <= K; k++)
        {
            int m = 2 * j + k; acb_t c; acb_init(c);
            arb_fac_ui(fac, m, P); arb_fac_ui(x, k, P); arb_div(fac, fac, x, P); arb_fac_ui(x, j, P); arb_div(fac, fac, x, P); arb_mul_2exp_si(fac, fac, -2 * j - k);
            acb_mul_arb(c, pm + m, fac, P);
            { int q = k % 4; if (q == 1) acb_mul_onei(c, c); else if (q == 2) acb_neg(c, c); else if (q == 3) { acb_mul_onei(c, c); acb_neg(c, c); } }
            if (j <= J && k <= KW) acb_set(coef + j * (KW + 1) + k, c);
            else { acb_abs(ab, c, 64); arb_add_error_mag(ab, arb_radref(ab)); arb_pow_ui(x, tr, j, 64); arb_mul(ab, ab, x, 64); arb_pow_ui(x, rr, k, 64); arb_mul(ab, ab, x, 64); arb_add(eM, eM, ab, 64); }
            acb_clear(c);
        }
    /* (4) tails of the Gaussian: T3 = sum |p_m| E[(r/2 + |v| bt)^m 1_{|v|>V}] */
    arb_t T3, T2, av, bv, V; arb_init(T3); arb_init(T2); arb_init(av); arb_init(bv); arb_init(V);
    arb_set_d(av, r / 2); arb_set_d(bv, t0 / 2); arb_sqrt(bv, bv, 64); arb_set_d(V, Vd); arb_zero(T3);
    for (int m = 0; m <= K; m++) { acb_abs(ab, pm + m, 64); arb_add_error_mag(ab, arb_radref(ab)); tailmom(x, m, av, bv, V); arb_addmul(T3, ab, x, 64); }
    /* T2 = B |Lambda_inf(1/2 + i tau)| e^{L/2} 2 int_V^inf exp(a0 + a1 v + a2 v^2) phi(v) dv over tau in [X0/2, (X0+1)/2]:
       B = Zb A^{1/2} (1 + (7/2+3eps)^2/tau^2)^{(1+2eps)/2} e^{L(b-1)}, L = L_tau = log(11^{3/2} (tau/2pi)^2),
       a2 = bt^2/tau, a1 = L bt + (31/6) bt/tau, a0 = 5/tau (>= 7/3 tau^{-1}): with x = sigma' - 1/2 <= 1/2 + |v| bt,
       the integral of L + (2 sigma + 13/6)/tau over [1, 1 + x] is L x + (x^2 + 25 x/6)/tau */
    {
        arb_t tau, L, B, e, lam, a0_, a1_, a2_, q; arb_init(tau); arb_init(L); arb_init(B); arb_init(e); arb_init(lam); arb_init(a0_); arb_init(a1_); arb_init(a2_); arb_init(q);
        arf_t lo, hi; arf_init(lo); arf_init(hi); arf_set_d(lo, X0 / 2); arf_set_d(hi, (X0 + 1) / 2); arb_set_interval_arf(tau, lo, hi, 64);
        arb_const_pi(q, 64); arb_mul_2exp_si(q, q, 1); arb_div(L, tau, q, 64); arb_log(L, L, 64); arb_mul_ui(L, L, 2, 64); arb_log_ui(q, 11, 64); arb_mul_ui(q, q, 3, 64); arb_mul_2exp_si(q, q, -1); arb_add(L, L, q, 64);
        arb_set_d(B, Zbd); arb_set_ui(q, 1); arb_div_ui(q, q, 600, 64); arb_exp(q, q, 64); arb_mul(B, B, q, 64);   /* A^{1/2} = e^{1/600} */
        arb_set_d(q, 3.5 + 3 * epsd); arb_div(q, q, tau, 64); arb_sqr(q, q, 64); arb_add_ui(q, q, 1, 64); arb_log(q, q, 64); arb_mul_d(q, q, (1 + 2 * epsd) / 2, 64); arb_exp(q, q, 64); arb_mul(B, B, q, 64);
        arb_mul_d(q, L, 0.5 + epsd, 64); arb_exp(q, q, 64); arb_mul(B, B, q, 64);
        arb_set_d(q, 0.5); loglaminf(e, q, tau, 64); arb_exp(e, e, 64);                                  /* |Lambda_inf(1/2 + i tau)| */
        arb_mul(a2_, bv, bv, 64); arb_div(a2_, a2_, tau, 64);
        arb_mul(a1_, L, bv, 64); arb_set_ui(q, 31); arb_div_ui(q, q, 6, 64); arb_mul(q, q, bv, 64); arb_div(q, q, tau, 64); arb_add(a1_, a1_, q, 64);
        arb_set_ui(a0_, 5); arb_div(a0_, a0_, tau, 64);
        /* int_V^inf e^{a1 v + a2 v^2} phi = (1-2a2)^{-1/2} e^{a1^2/(2(1-2a2))} Phibar(V sqrt(1-2a2) - a1/sqrt(1-2a2)) */
        arb_mul_2exp_si(q, a2_, 1); arb_sub_ui(q, q, 1, 64); arb_neg(q, q);                              /* 1 - 2 a2 */
        arb_sqr(lam, a1_, 64); arb_div(lam, lam, q, 64); arb_mul_2exp_si(lam, lam, -1); arb_exp(lam, lam, 64);
        arb_sqrt(x, q, 64); arb_mul(y, V, x, 64); arb_div(ab, a1_, x, 64); arb_sub(y, y, ab, 64); Phibar(y, y, 64);
        arb_mul(lam, lam, y, 64); arb_div(lam, lam, x, 64);
        arb_exp(y, a0_, 64); arb_mul(lam, lam, y, 64);
        arb_mul_2exp_si(y, L, -1); arb_exp(y, y, 64); arb_mul(lam, lam, y, 64);
        arb_mul(T2, B, e, 64); arb_mul(T2, T2, lam, 64); arb_mul_2exp_si(T2, T2, 1);
        printf("|Lambda_inf(1/2 + i tau)| in %s, B = %s\n", arb_get_str(e, 4, 0), arb_get_str(B, 4, 0));
        arb_clear(tau); arb_clear(L); arb_clear(B); arb_clear(e); arb_clear(lam); arb_clear(a0_); arb_clear(a1_); arb_clear(a2_); arb_clear(q); arf_clear(lo); arf_clear(hi);
    }
    arb_t tot; arb_init(tot); arb_add(tot, epsE, T2, 64); arb_add(tot, tot, T3, 64); arb_add(tot, tot, eM, 64);
    printf("errors: epsE %s, T2 %s, T3 %s, dropped model terms %s; total %s\n", arb_get_str(epsE, 3, 0), arb_get_str(T2, 3, 0), arb_get_str(T3, 3, 0), arb_get_str(eM, 3, 0), arb_get_str(tot, 3, 0));
    mag_init(ERR); arb_get_mag(ERR, tot);
    {   /* ell = L(tau_c) + pi i, L(tau) = log(11^{3/2} (tau/2pi)^2);  N = M exp(-i ell w/2) exp(-t ell^2/4) truncated to the box, with the tail bound */
        arb_t q; arb_init(q); acb_init(ELL);
        arb_set_d(x, tauc); arb_const_pi(q, P); arb_mul_2exp_si(q, q, 1); arb_div(x, x, q, P); arb_log(x, x, P); arb_mul_ui(x, x, 2, P);
        arb_log_ui(q, 11, P); arb_mul_ui(q, q, 3, P); arb_mul_2exp_si(q, q, -1); arb_add(acb_realref(ELL), x, q, P); arb_const_pi(acb_imagref(ELL), P);
        if (getenv("BAR_JN")) JN = atoi(getenv("BAR_JN")); if (getenv("BAR_KN")) KN = atoi(getenv("BAR_KN"));
        if (JN < J || KN < KW) { fprintf(stderr, "N box must contain the M box\n"); exit(1); }
        acb_ptr Ew = _acb_vec_init(KN + 1), Et = _acb_vec_init(JN + 1), tmpv = _acb_vec_init((J + 1) * (KN + 1));
        acb_t ew, et; acb_init(ew); acb_init(et);
        acb_mul_onei(ew, ELL); acb_neg(ew, ew); acb_mul_2exp_si(ew, ew, -1);
        acb_sqr(et, ELL, P); acb_neg(et, et); acb_mul_2exp_si(et, et, -2);
        acb_one(Ew); for (int k = 1; k <= KN; k++) { acb_mul(Ew + k, Ew + k - 1, ew, P); acb_div_ui(Ew + k, Ew + k, k, P); }
        acb_one(Et); for (int j = 1; j <= JN; j++) { acb_mul(Et + j, Et + j - 1, et, P); acb_div_ui(Et + j, Et + j, j, P); }
        acb_t s_; acb_init(s_);
        /* tmp[j][k] = sum_b M[j][k-b] Ew[b]  (j <= J, k <= KN, M[j][k'] = 0 for k' > KW) */
        for (int j = 0; j <= J; j++) for (int k = 0; k <= KN; k++) { acb_zero(s_); for (int b = (k > KW ? k - KW : 0); b <= k; b++) acb_addmul(s_, coef + j * (KW + 1) + k - b, Ew + b, P); acb_set(tmpv + j * (KN + 1) + k, s_); }
        ncoef = _acb_vec_init((JN + 1) * (KN + 1));
        for (int j = 0; j <= JN; j++) for (int k = 0; k <= KN; k++) { acb_zero(s_); for (int a = (j > J ? j - J : 0); a <= j; a++) acb_addmul(s_, tmpv + (j - a) * (KN + 1) + k, Et + a, P); acb_set(ncoef + j * (KN + 1) + k, s_); }
        arb_t al, be, tot2, ex, term, mm; arb_init(al); arb_init(be); arb_init(tot2); arb_init(ex); arb_init(term); arb_init(mm);
        acb_abs(al, ELL, 128); arb_set(be, al); arb_sqr(al, al, 128); arb_mul(al, al, tr, 128); arb_mul_2exp_si(al, al, -2); arb_mul(be, be, rr, 128); arb_mul_2exp_si(be, be, -1);
        arb_add(ex, al, be, 256); arb_exp(ex, ex, 256); arb_zero(tot2);
        arb_ptr Sa = _arb_vec_init(JN + 1), Sb = _arb_vec_init(KN + 1);
        arb_one(term); arb_one(Sa); for (int a = 1; a <= JN; a++) { arb_mul(term, term, al, 256); arb_div_ui(term, term, a, 256); arb_add(Sa + a, Sa + a - 1, term, 256); }
        arb_one(term); arb_one(Sb); for (int b = 1; b <= KN; b++) { arb_mul(term, term, be, 256); arb_div_ui(term, term, b, 256); arb_add(Sb + b, Sb + b - 1, term, 256); }
        for (int j = 0; j <= J; j++) for (int k = 0; k <= KW; k++)
        {
            acb_abs(mm, coef + j * (KW + 1) + k, 64); arb_add_error_mag(mm, arb_radref(mm));
            arb_pow_ui(x, tr, j, 64); arb_mul(mm, mm, x, 64); arb_pow_ui(x, rr, k, 64); arb_mul(mm, mm, x, 64);
            arb_mul(term, Sa + (JN - j), Sb + (KN - k), 256); arb_sub(term, ex, term, 256);
            { arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, term, 256); arb_set_arf(term, ub); arf_clear(ub); }
            arb_addmul(tot2, mm, term, 64);
            if (getenv("DBGTAIL")) { arb_mul(x, mm, term, 64); printf("tail j=%d k=%d |M|t^j r^k=%s factor=%s contrib=%s\n", j, k, arb_get_str(mm, 3, 0), arb_get_str(term, 3, 0), arb_get_str(x, 3, 0)); }
        }
        mag_init(TAILN); arb_get_mag(TAILN, tot2);
        printf("factorised model: ell = %s;  tail of N bounded by %s\n", acb_get_str(ELL, 8, 0), arb_get_str(tot2, 3, 0));
        _acb_vec_clear(Ew, KN + 1); _acb_vec_clear(Et, JN + 1); _acb_vec_clear(tmpv, (J + 1) * (KN + 1)); _arb_vec_clear(Sa, JN + 1); _arb_vec_clear(Sb, KN + 1);
        arb_clear(q); acb_clear(ew); acb_clear(et); acb_clear(s_);
    }
    {   /* sample values of the model */
        acb_t ww, vv; arb_t tt; acb_init(ww); acb_init(vv); arb_init(tt);
        for (int i = 0; i <= 4; i++) { double xr = X0 + 0.25 * i; arb_set_d(acb_realref(ww), xr - (X0 + 0.5)); arb_set_d(acb_imagref(ww), -yc); arb_zero(tt); model(vv, ww, tt, P);
            printf("model at z = %.2f (real), t = 0: %s   [= Lambda(1/2 + %.3f i)]\n", xr, acb_get_str(vv, 10, 0), xr / 2); }
        double ts[3] = {0, t0 / 2, t0};
        for (int i = 0; i < 3; i++) { acb_zero(ww); arb_set_d(acb_imagref(ww), y0 - yc); arb_set_d(tt, ts[i]); model(vv, ww, tt, P);
            printf("model at z = X0 + 1/2 + i y0, t = %g: %s\n", ts[i], acb_get_str(vv, 8, 0)); }
        acb_clear(ww); acb_clear(vv); arb_clear(tt);
    }
    if (getenv("GAUSSCHK"))
    {   /* independent check of the Gaussian moments: E_v[P(u_c + iw/2 + v sqrt(t/2))] by the trapezoidal rule in v, step 1/40 on [-14,14] */
        acb_t ww, vv, acc, d, pv; arb_t tt, phi, vv_, bb; acb_init(ww); acb_init(vv); acb_init(acc); acb_init(d); acb_init(pv); arb_init(tt); arb_init(phi); arb_init(vv_); arb_init(bb);
        double ws[3][2] = {{0.0, 0.3}, {0.3, 0.0}, {-0.4, -0.3}}, tsv[3] = {0.05, 0.15, 0.29};
        for (int a_ = 0; a_ < 3; a_++) for (int b_ = 0; b_ < 3; b_++)
        {
            arb_set_d(acb_realref(ww), ws[a_][0]); arb_set_d(acb_imagref(ww), ws[a_][1]); arb_set_d(tt, tsv[b_]);
            model(vv, ww, tt, P);
            acb_zero(acc); arb_set_d(bb, tsv[b_] / 2); arb_sqrt(bb, bb, P);
            for (int i = -560; i <= 560; i++)
            {
                arb_set_si(vv_, i); arb_div_ui(vv_, vv_, 40, P);
                acb_mul_onei(d, ww); acb_mul_2exp_si(d, d, -1); arb_t q; arb_init(q); arb_mul(q, vv_, bb, P); arb_add(acb_realref(d), acb_realref(d), q, P); arb_clear(q);
                acb_zero(pv); for (int m = K; m >= 0; m--) { acb_mul(pv, pv, d, P); acb_add(pv, pv, pm + m, P); }
                arb_sqr(phi, vv_, P); arb_mul_2exp_si(phi, phi, -1); arb_neg(phi, phi); arb_exp(phi, phi, P);
                acb_addmul_arb(acc, pv, phi, P);
            }
            { arb_t c_; arb_init(c_); arb_const_pi(c_, P); arb_mul_2exp_si(c_, c_, 1); arb_sqrt(c_, c_, P); arb_mul_ui(c_, c_, 40, P); acb_div_arb(acc, acc, c_, P); arb_clear(c_); }
            acb_sub(d, acc, vv, P); acb_div(d, d, vv, P);
            printf("w = %g%+gi t = %g: moments %s\n      trapezoid %s   relative difference %s\n", ws[a_][0], ws[a_][1], tsv[b_], acb_get_str(vv, 12, 0), acb_get_str(acc, 12, 0), arb_get_str(acb_realref(d), 3, 0));
        }
        return 0;
    }
    if (getenv("CELLDBG"))
    {
        acb_t ww, vv, vm; arb_t tt; acb_init(ww); acb_init(vv); acb_init(vm); arb_init(tt);
        double xs[3] = {0.0, 0.3, -0.4}, ysv[3] = {0.3, 0.0, -0.3}, tsv[3] = {0.0, 0.15, 0.29};
        for (int a_ = 0; a_ < 3; a_++) for (int b_ = 0; b_ < 3; b_++)
        {
            arb_set_d(acb_realref(ww), xs[a_]); arb_set_d(acb_imagref(ww), ysv[a_]); arb_set_d(tt, tsv[b_]);
            model(vm, ww, tt, P); nmodel(vv, ww, tt, PC);
            printf("w = %g%+gi t = %g:  M = %s\n      N-form = %s\n", xs[a_], ysv[a_], tsv[b_], acb_get_str(vm, 8, 0), acb_get_str(vv, 8, 0));
            arb_add_error_2exp_si(acb_realref(ww), -6); arb_add_error_2exp_si(acb_imagref(ww), -6); arb_add_error_2exp_si(tt, -9);
            nmodel(vv, ww, tt, PC); printf("      on a cell of radius 2^-6 x 2^-9: %s\n", acb_get_str(vv, 5, 0));
        }
        return 0;
    }
    if (getenv("NOCELLS")) return 0;
    /* (5) cells */
    double dx = getenv("BAR_DX") ? atof(getenv("BAR_DX")) : 0.05, dy = dx, dtc = getenv("BAR_DT") ? atof(getenv("BAR_DT")) : 0.01; int ok = 1; long nslab = (long) ceil(t0 / dtc - 1e-9);
    sc = _acb_vec_init((JS + 1) * (KN + 1)); scs = _acb_vec_init((JS + 1) * (KN + 1)); acb_init(WC); rG = r;
    EwG = _acb_vec_init(KN + 1); { acb_t ew; acb_init(ew); acb_mul_onei(ew, ELL); acb_neg(ew, ew); acb_mul_2exp_si(ew, ew, -1); acb_one(EwG); for (int k = 1; k <= KN; k++) { acb_mul(EwG + k, EwG + k - 1, ew, P); acb_div_ui(EwG + k, EwG + k, k, P); } acb_clear(ew); }
    for (long is = 0; is < nslab; is++)
    {
        double ta = is * dtc, tb = fmin(t0, (is + 1) * dtc);
        TCG = (ta + tb) / 2; build_slab(TCG, (tb - ta) / 2);
        if (is == 0 || is == nslab - 1) { printf("  slab %ld: the remainders of the slab model are below 2^%ld (in t, with the errors above) and 2^%ld (in w)\n", is, (long) MAG_EXP(STS), (long) MAG_EXP(STW)); }
        double yb = sqrt(y2 + 2 * (t0 - tb)) - 1e-12;                         /* below y_b(t) on the slab */
        double BX = 0.25, BY = 0.2;
        for (double by = yb; by < 1 - 1e-12; by += BY)
            for (double bx = X0; bx < X0 + 1 - 1e-12; bx += BX)
            {
                double bx2 = fmin(bx + BX, X0 + 1), by2 = fmin(by + BY, 1.0);
                shift_block((bx + bx2) / 2 - (X0 + 0.5), (by + by2) / 2 - yc);
                for (double ya = by; ya < by2 - 1e-12; ya += dy)
                    for (double xa = bx; xa < bx2 - 1e-12; xa += dx)
                        ok &= cell(xa, fmin(xa + dx, bx2), ya, fmin(ya + dy, by2), ta, tb, 0);
            }
        if (is % 5 == 0) { printf("  slab %ld/%ld t in [%.3f,%.3f]: cells so far %ld, of them from subdivision %ld\n", is, nslab, ta, tb, ncell, nsub); fflush(stdout); }
    }
    printf("cells %ld (%ld cells were subdivided), every enclosure excludes 0\n", ncell, nsub);
    printf("RESULT: %s\n", ok ? "no zero of H_{3,t} in the barrier region for t in [0,t0]" : "NOT PROVED");
    return !ok;
}
