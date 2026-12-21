/* dh.c -- the Davenport-Heilbronn function in ball arithmetic (FLINT 3 / Arb).
   f(s) = (1 - i xi)/2 L(s,chi) + (1 + i xi)/2 L(s,chibar),  chi mod 5 with chi(2) = i,
   xi = (sqrt(10 - 2 sqrt 5) - 2)/(sqrt 5 - 1)   (Titchmarsh, Section 10.25).
   (1) checks chi(2) = i and the functional equation F(s) = F(1-s) of the completed function
       F(s) = (5/pi)^{(s+1)/2} Gamma((s+1)/2) f(s) at sample points (a check; the equation is a theorem);
   (2) certifies zeros off the critical line by the Krawczyk test: for the box B about z0,
       K = z0 - f(z0)/f'(z0) + (1 - f'(B)/f'(z0))(B - z0); if K lies inside B, f has exactly one zero in B.
   usage: dh  */
#include <stdio.h>
#include <flint/acb.h>
#include <flint/acb_dirichlet.h>
#include <flint/dirichlet.h>
#define PR 256
static dirichlet_group_t G; static dirichlet_char_t chi, chib; static acb_t c1, c2;
static void fjet(acb_ptr out, const acb_t s, slong len)   /* out[0..len-1]: f and its derivatives / k! */
{
    acb_ptr a = _acb_vec_init(len), b = _acb_vec_init(len);
    acb_dirichlet_l_jet(a, s, G, chi, 0, len, PR); acb_dirichlet_l_jet(b, s, G, chib, 0, len, PR);
    for (slong k = 0; k < len; k++) { acb_mul(out + k, a + k, c1, PR); acb_addmul(out + k, b + k, c2, PR); }
    _acb_vec_clear(a, len); _acb_vec_clear(b, len);
}
static void completed(acb_t F, const acb_t s)
{
    acb_t t, g, f[1]; arb_t pi; acb_init(t); acb_init(g); acb_init(f[0]); arb_init(pi);
    fjet(f[0], s, 1);
    acb_add_ui(t, s, 1, PR); acb_mul_2exp_si(t, t, -1); acb_gamma(g, t, PR);
    arb_const_pi(pi, PR); acb_set_ui(F, 5); acb_div_arb(F, F, pi, PR); acb_pow(F, F, t, PR);
    acb_mul(F, F, g, PR); acb_mul(F, F, f[0], PR);
    acb_clear(t); acb_clear(g); acb_clear(f[0]); arb_clear(pi);
}
int main(void)
{
    dirichlet_group_init(G, 5); dirichlet_char_init(chi, G); dirichlet_char_init(chib, G);
    dirichlet_char_log(chi, G, 2); dirichlet_char_log(chib, G, 3);
    acb_t v, s, x; acb_init(v); acb_init(s); acb_init(x); acb_init(c1); acb_init(c2);
    acb_dirichlet_chi(v, G, chi, 2, PR); printf("chi(2) = %s + i %s\n", arb_get_str(acb_realref(v), 10, 0), arb_get_str(acb_imagref(v), 10, 0));
    acb_dirichlet_chi(v, G, chib, 2, PR); printf("chibar(2) = %s + i %s\n", arb_get_str(acb_realref(v), 10, 0), arb_get_str(acb_imagref(v), 10, 0));
    arb_t r5, xi, y; arb_init(r5); arb_init(xi); arb_init(y);
    arb_sqrt_ui(r5, 5, PR); arb_mul_2exp_si(y, r5, 1); arb_neg(y, y); arb_add_ui(y, y, 10, PR); arb_sqrt(y, y, PR); arb_sub_ui(y, y, 2, PR);
    arb_sub_ui(xi, r5, 1, PR); arb_div(xi, y, xi, PR);
    printf("xi = %s\n", arb_get_str(xi, 20, 0));
    acb_set_ui(c1, 1); arb_neg(acb_imagref(c1), xi); acb_mul_2exp_si(c1, c1, -1);   /* (1 - i xi)/2 */
    acb_set_ui(c2, 1); arb_set(acb_imagref(c2), xi); acb_mul_2exp_si(c2, c2, -1);   /* (1 + i xi)/2 */
    /* (1) functional equation check at three points */
    double pts[3][2] = {{0.3, 7.0}, {0.9, 40.0}, {-0.4, 85.7}};
    for (int k = 0; k < 3; k++)
    {
        acb_t F1, F2, d; acb_init(F1); acb_init(F2); acb_init(d);
        arb_set_d(acb_realref(s), pts[k][0]); arb_set_d(acb_imagref(s), pts[k][1]); completed(F1, s);
        acb_sub_ui(x, s, 1, PR); acb_neg(x, x); completed(F2, x); acb_sub(d, F1, F2, PR);
        printf("s = %g + %gi: |F(s)| = %s, |F(s) - F(1-s)| <= %s\n", pts[k][0], pts[k][1], arb_get_str(acb_realref(F1), 6, 0), arb_get_str(acb_imagref(d), 3, 0));
        acb_abs(acb_realref(F1), F1, PR); acb_abs(acb_realref(d), d, PR);
        printf("      |F(s)| in %s, |F(s) - F(1-s)| in %s\n", arb_get_str(acb_realref(F1), 6, 0), arb_get_str(acb_realref(d), 3, 0));
        acb_clear(F1); acb_clear(F2); acb_clear(d);
    }
    /* (2) Krawczyk test at the known zeros off the line */
    double z0s[4][2] = {{0.808517, 85.699348}, {0.650830, 114.163343}, {0.574356, 166.479306}, {0.724258, 176.702461}};
    int all = 1;
    for (int k = 0; k < 4; k++)
    {
        acb_t z0, B, f0[2], fB[2], K, t; arf_t rad; acb_init(z0); acb_init(B); acb_init(f0[0]); acb_init(f0[1]); acb_init(fB[0]); acb_init(fB[1]); acb_init(K); acb_init(t); arf_init(rad);
        arb_set_d(acb_realref(z0), z0s[k][0]); arb_set_d(acb_imagref(z0), z0s[k][1]);
        /* refine z0 by a few Newton steps at the midpoint */
        for (int it = 0; it < 8; it++) { acb_ptr jj = _acb_vec_init(2); fjet(jj, z0, 2); acb_div(t, jj + 0, jj + 1, PR); acb_sub(z0, z0, t, PR); acb_get_mid(z0, z0); _acb_vec_clear(jj, 2); }
        double r = 1e-30;
        acb_set(B, z0); mag_set_d(arb_radref(acb_realref(B)), r); mag_set_d(arb_radref(acb_imagref(B)), r);
        acb_ptr j0 = _acb_vec_init(2), jB = _acb_vec_init(2); fjet(j0, z0, 2); fjet(jB, B, 2);
        /* K = z0 - f(z0)/f'(z0) + (1 - f'(B)/f'(z0)) (B - z0) */
        acb_div(K, j0 + 0, j0 + 1, PR); acb_sub(K, z0, K, PR);
        acb_div(t, jB + 1, j0 + 1, PR); acb_sub_ui(t, t, 1, PR); acb_neg(t, t);
        acb_t w; acb_init(w); acb_sub(w, B, z0, PR); acb_mul(t, t, w, PR); acb_add(K, K, t, PR);
        int ok = arb_contains_interior(acb_realref(B), acb_realref(K)) && arb_contains_interior(acb_imagref(B), acb_imagref(K));
        /* contraction for uniqueness: |1 - f'(B)/f'(z0)| < 1 */
        acb_div(t, jB + 1, j0 + 1, PR); acb_sub_ui(t, t, 1, PR); arb_t m; arb_init(m); acb_abs(m, t, PR);
        arb_t one; arb_init(one); arb_one(one); int un = arb_lt(m, one);
        { arb_t h; arb_init(h); arb_set_d(h, 0.5); arb_sub(h, acb_realref(B), h, PR);
          printf("zero %d: box centre %s + %s i, radius %.0e; Krawczyk image %s, contraction %s; Re s - 1/2 in %s\n", k + 1,
               arb_get_str(acb_realref(z0), 25, ARB_STR_NO_RADIUS), arb_get_str(acb_imagref(z0), 25, ARB_STR_NO_RADIUS), r, ok ? "inside the box" : "FAIL", un ? "< 1" : "FAIL",
               arb_get_str(h, 12, 0)); arb_clear(h); }
        all &= ok && un;
        acb_clear(w); arb_clear(m); arb_clear(one); _acb_vec_clear(j0, 2); _acb_vec_clear(jB, 2);
        acb_clear(z0); acb_clear(B); acb_clear(f0[0]); acb_clear(f0[1]); acb_clear(fB[0]); acb_clear(fB[1]); acb_clear(K); acb_clear(t); arf_clear(rad);
    }
    printf("RESULT: %s\n", all ? "each box holds exactly one zero of the Davenport-Heilbronn function, off the critical line" : "NOT PROVED");
    return 0;
}
