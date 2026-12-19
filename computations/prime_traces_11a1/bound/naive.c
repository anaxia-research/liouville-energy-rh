/* naive.c -- a_p of 11a1 for single primes p >= 5, p != 11, by counting points with a table of squares.
   Independent of PARI and of the eta product.  y^2 = x^3 - 13392 x - 1080432.   Usage: naive p1 p2 ... */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
  for (int t = 1; t < argc; t++) {
    uint64_t p = strtoull(argv[t], 0, 10);
    for (uint64_t d = 2; d * d <= p; d++) if (p % d == 0) { fprintf(stderr, "%llu is not prime\n", (unsigned long long)p); return 2; }
    uint8_t *sq = calloc(p / 8 + 1, 1);
    for (uint64_t y = 1; y <= (p - 1) / 2; y++) { uint64_t r = y * y % p; sq[r >> 3] |= (uint8_t)(1u << (r & 7)); }
    uint64_t a4 = p - 13392 % p, a6 = p - 1080432 % p; int64_t sum = 0;
    for (uint64_t x = 0; x < p; x++) { uint64_t f = ((x * x % p) * x + a4 % p * x + a6) % p;
      if (f == 0) continue; sum += ((sq[f >> 3] >> (f & 7)) & 1) ? 1 : -1; }
    printf("%llu %lld\n", (unsigned long long)p, (long long)(-sum)); fflush(stdout); free(sq);
  }
  return 0;
}
