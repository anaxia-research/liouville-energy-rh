/* cmpfiles: compare two sample files written by seam (direct) and seam3 msamples (modular).
   Each line is an arb in arb_dump_str format.  Reports the number of pairs of balls that do not
   overlap (must be 0) and the largest |mid(x)-mid(y)| / (rad(x)+rad(y)) (at most 1 when they overlap). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <flint/arb.h>
int main(int argc, char **argv) {
  if (argc < 3) { printf("usage: cmpfiles A B\n"); return 1; }
  FILE *a = fopen(argv[1], "r"), *b = fopen(argv[2], "r");
  char *la = NULL, *lb = NULL; size_t ca = 0, cb = 0; long n = 0, bad = 0;
  arb_t x, y, d; arb_init(x); arb_init(y); arb_init(d); double worst = 0;
  while (getline(&la, &ca, a) > 0 && getline(&lb, &cb, b) > 0) {
    la[strcspn(la, "\n")] = 0; lb[strcspn(lb, "\n")] = 0;
    arb_load_str(x, la); arb_load_str(y, lb);
    if (!arb_overlaps(x, y)) bad++;
    arb_sub(d, x, y, 256);
    double dd = fabs(arf_get_d(arb_midref(d), ARF_RND_NEAR));
    double rr = mag_get_d(arb_radref(x)) + mag_get_d(arb_radref(y));
    if (rr > 0 && dd / rr > worst) worst = dd / rr;
    n++;
  }
  printf("entries %ld, pairs not overlapping %ld, largest |mid difference|/(sum of radii) %.3e\n", n, bad, worst);
  return 0;
}
