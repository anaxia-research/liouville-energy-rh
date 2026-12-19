/* aptab.c -- traces a_p of 11a1 (y^2+y=x^3-x^2-10x-20) for all primes in [lo,hi], by point counting in PARI.
   Short model y^2 = x^3 - 13392 x - 1080432 (c4=496, c6=20008), valid for p>=5; a_2=-2, a_3=-1, a_11=1.
   Output: binary file of int32, one per prime in increasing order.  Usage: aptab lo hi outfile */
#include <pari/pari.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: aptab lo hi out\n"); return 2; }
  uint64_t lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  pari_init(64000000, 0);
  FILE *f = fopen(argv[3], "wb"); if (!f) return 3;
  /* base primes up to sqrt(hi) */
  uint64_t r = 1; while ((r + 1) * (r + 1) <= hi) r++;
  char *small = calloc(r + 1, 1); uint64_t *bp = malloc((r + 1) * sizeof(uint64_t)); size_t nb = 0;
  for (uint64_t i = 2; i <= r; i++) if (!small[i]) { bp[nb++] = i; for (uint64_t j = i * i; j <= r; j += i) small[j] = 1; }
  const uint64_t SEG = 1 << 22; char *seg = malloc(SEG); int32_t *buf = malloc(SEG * sizeof(int32_t));
  uint64_t count = 0, hasse_bad = 0;
  for (uint64_t base = lo; base <= hi; base += SEG) {
    uint64_t top = base + SEG - 1; if (top > hi) top = hi;
    memset(seg, 0, SEG);
    for (size_t k = 0; k < nb; k++) { uint64_t q = bp[k]; if (q * q > top) break;
      uint64_t st = (base + q - 1) / q * q; if (st < q * q) st = q * q;
      for (uint64_t j = st; j <= top; j += q) seg[j - base] = 1; }
    size_t m = 0;
    for (uint64_t n = base; n <= top; n++) { if (n < 2 || seg[n - base]) continue;
      long a;
      if (n == 2) a = -2; else if (n == 3) a = -1; else if (n == 11) a = 1;
      else { pari_sp av = avma; ulong p = (ulong)n;
        ulong a4 = (p - (13392UL % p)) % p, a6 = (p - (1080432UL % p)) % p;
        a = Fl_elltrace(a4, a6, p); set_avma(av); }
      if ((uint64_t)(a * a) > 4 * n) hasse_bad++;
      buf[m++] = (int32_t)a; count++; }
    fwrite(buf, sizeof(int32_t), m, f);
  }
  fclose(f);
  printf("primes in [%llu,%llu]: %llu   Hasse violations: %llu\n", (unsigned long long)lo, (unsigned long long)hi,
         (unsigned long long)count, (unsigned long long)hasse_bad);
  return hasse_bad ? 1 : 0;
}
