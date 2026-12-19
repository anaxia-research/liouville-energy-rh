// utest.cpp -- the finite check of Proposition N5 (Appendix N) on a longer range, with the traces a_p supplied
// by point counting (aptab.c).  Integer arithmetic for the bounds, as in verify_11a1.cpp; long double only for
// the diagnostic table (means and integrals), which is not part of any proof.
// Build: g++ -std=c++17 -O2 -fopenmp -ftrapv utest.cpp -o utest      Do not use -DNDEBUG.
// Usage: utest N apfile [table]     apfile: int32 a_p for the primes in increasing order (at least those <= N)
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <cassert>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Z = __int128_t; using ll = long long; using ld = long double;
static const Z L = Z(1000000000) * 1000000000;   // 10^18, unit of the logarithms
static const Z F = 1000000, Q = L * F, R = 10000000;
static Z mag(Z x) { return x < 0 ? -x : x; }
static Z logpart(ll a, ll b) {       // lower integer for L * 2 atanh(a/b), 0 <= a/b <= 1/3
  assert(a >= 0 && 3 * a <= b);
  Z z = L * a / b, z2 = z * z / L, w = z, sum = 0;
  for (int j = 0; j < 21; j++) { sum += w / (2 * j + 1); w = w * z2 / L; }
  return 2 * sum;
}
static Z L2;
static Z logfloor(ll p) { int k = 0; while ((2LL << k) <= p) k++; return k * L2 + logpart(p - (1LL << k), p + (1LL << k)); }

int main(int argc, char **argv) {
  assert(argc == 3 || argc == 4);
  const ll N = atoll(argv[1]); assert(N >= 1000 && N <= 2000000000LL);
  L2 = logpart(1, 3);
  // primes up to N
  vector<uint32_t> P;
  { ll r = 1; while ((r + 1) * (r + 1) <= N) r++;
    vector<char> sm(r + 1, 0); vector<ll> bp;
    for (ll i = 2; i <= r; i++) if (!sm[i]) { bp.push_back(i); for (ll j = i * i; j <= r; j += i) sm[j] = 1; }
    const ll SEG = 1 << 22; vector<char> seg(SEG);
    for (ll base = 0; base <= N; base += SEG) { ll top = min(N, base + SEG - 1);
      fill(seg.begin(), seg.end(), 0);
      for (ll q : bp) { if (q * q > top) break; ll st = max(q * q, (base + q - 1) / q * q);
        for (ll j = st; j <= top; j += q) seg[j - base] = 1; }
      for (ll m = max(2LL, base); m <= top; m++) if (!seg[m - base]) P.push_back((uint32_t)m); } }
  const size_t n = P.size();
  vector<int32_t> ap(n);
  { FILE *f = fopen(argv[2], "rb"); assert(f); size_t got = fread(ap.data(), 4, n, f); assert(got == n); fclose(f); }
  for (size_t i = 0; i < n; i++) {
    ll p = P[i], a = ap[i]; assert(a * a <= 4 * p);
    if (p <= 100 && p != 11) { int np = 1;
      for (ll x = 0; x < p; x++) for (ll y = 0; y < p; y++) np += ((y * y + y - x * x * x + x * x + 10 * x + 20) % p == 0);
      assert(a == p + 1 - np); }
    if (p == 11) assert(a == 1);
  }
  printf("Primes through %lld: %zu; Hasse bound and the direct counts for p<=100 hold.\n", N, n);
  if (argc == 4) { FILE *t = fopen(argv[3], "r"); assert(t); long r, c; size_t i = 0;
    while (fscanf(t, "%ld %ld", &r, &c) == 2 && r <= N) { assert(i < n && (long)P[i] == r && ap[i] == c); i++; }
    fclose(t); printf("Supplied table agrees at the first %zu primes.\n", i); }
  vector<Z> ell(n);
  #pragma omp parallel for schedule(static)
  for (size_t i = 0; i < n; i++) { ell[i] = logfloor(P[i]); assert(ell[i] > 0 && ell[i] < 22 * L); }

  // ---- upper bound for |U| : events s = p, 2p, 4p with s = 2x -------------------------------------------
  vector<ll> marks;
  for (ll X : {50LL, 1000LL, 10000LL, 100000LL, 1000000LL, 5000000LL, 10000000LL, 20000000LL, 50000000LL,
               100000000LL, 200000000LL, 500000000LL, 1000000000LL}) if (2 * X < N) marks.push_back(2 * X);
  marks.push_back(N);
  size_t i1 = 0, i2 = 0, i4 = 0, im = 0;
  Z A = 0, B = 0;
  ll count = 0; Z maxu6 = 0; ll maxwhere = 0; Z segu6 = 0; ll segwhere = 0;
  auto test = [&](ll s) {
    Z t1, t2, t3, t4;                                   // checked 128-bit arithmetic: no silent overflow
    bool ov = __builtin_mul_overflow(A, (Z)s, &t1) | __builtin_mul_overflow(t1, (Z)s, &t2) |
              __builtin_mul_overflow(B, 4 * F, &t3) | __builtin_add_overflow(t2, t3, &t4);
    assert(!ov);
    Z num = mag(t4), den = 6 * (Z)s * Q;
    Z u6 = num / (den / 1000000) + 1;                 // rigorous upper bound for the rounded sum, units 1e-6
    if (u6 > maxu6) { maxu6 = u6; maxwhere = s; }
    if (u6 > segu6) { segu6 = u6; segwhere = s; }
    count++;
  };
  // diagnostics in long double
  ld a2 = 0, a0 = 0, am2 = 0;                           // 9 D(x) = a2 x^2 + a0 + am2 / x^2
  auto phase = [&](size_t i, int ph, int sign) {
    ld p = P[i], g = (ld)ap[i] * logl(p), g2 = g * g, p2 = p * p;
    a2 += sign * g2 * (ph == 1 ? 16.0L : 1.0L) / (p2 * p2); a0 += sign * (-8.0L * g2 / p2); am2 += sign * g2 * (ph == 1 ? 1.0L : 16.0L);
  };
  auto recompute = [&]() { a2 = a0 = am2 = 0; for (size_t i = i4; i < i2; i++) phase(i, 2, 1); for (size_t i = i2; i < i1; i++) phase(i, 1, 1); };
  ll lastre = 1; ld xprev = -1, I = 0, DI = 0, UI = 0, segmaxU = 0, segminD = 1e30L, segmaxUsigned = -1e30L, segminUsigned = 1e30L; ld segxU = 0;
  const ld Aconst = (15.0L - 16.0L * logl(2.0L)) / 9.0L;
  printf("\n%12s %14s %10s %12s %12s %12s %10s %10s %10s %12s\n", "X", "max|U| int", "at x", "mean U", "I(X)/X", "D(X)/XlogX",
         "C/XlogX", "min U", "max U", "min D (bp)");
  auto side = [&](ll s, bool left) {
    if (s < 100) return;
    test(s);
    ld x = s / 2.0L, al = (ld)A / (3.0L * (ld)Q), be = (ld)B / (3.0L * (ld)L);
    if (left && xprev > 0 && x > xprev) { ld h = x - xprev, c3 = h * (x * x + x * xprev + xprev * xprev) / 3, cm = h / (x * xprev);
      I += al * al * c3 + 2 * al * be * h + be * be * cm; UI += al * (x * x - xprev * xprev) / 2 + be * logl(x / xprev);
      DI += (a2 * c3 + a0 * h + am2 * cm) / 9; }
    ld U = al * x + be / x, D = (a2 * x * x + a0 + am2 / (x * x)) / 9;
    if (fabsl(U) > segmaxU) { segmaxU = fabsl(U); segxU = x; }
    segmaxUsigned = max(segmaxUsigned, U); segminUsigned = min(segminUsigned, U); segminD = min(segminD, D);
  };
  for (;;) {
    ll s = LLONG_MAX;
    if (i1 < n) s = min(s, (ll)P[i1]);
    if (i2 < n && 2LL * P[i2] <= N) s = min(s, 2LL * P[i2]);
    if (i4 < n && 4LL * P[i4] <= N) s = min(s, 4LL * P[i4]);
    if (im < marks.size()) s = min(s, marks[im]);
    if (s == LLONG_MAX) break;
    side(s, true);
    auto apply = [&](size_t i, int ha, int hb) { Z b = (Z)ap[i] * ell[i], bF, dA, dB;   // |b| < 2^17 * 2^75
      bool ov = __builtin_mul_overflow(b, F, &bF); assert(!ov);
      dA = ha * (bF / ((Z)P[i] * P[i])); dB = hb * b;                                  // truncation toward zero
      ov = __builtin_add_overflow(A, dA, &A) | __builtin_add_overflow(B, dB, &B); assert(!ov); };
    while (i1 < n && (ll)P[i1] == s) { apply(i1, 4, -1); phase(i1, 1, 1); i1++; }
    while (i2 < n && 2LL * P[i2] == s) { apply(i2, -5, 5); phase(i2, 1, -1); phase(i2, 2, 1); i2++; }
    while (i4 < n && 4LL * P[i4] == s) { apply(i4, 1, -4); phase(i4, 2, -1); i4++; }
    if (s >= 2 * lastre) { recompute(); lastre = s; }
    bool mk = false; while (im < marks.size() && marks[im] == s) { im++; mk = true; }
    side(s, false);
    if (s >= 100) xprev = s / 2.0L;
    if (mk && s > 100) { ld X = s / 2.0L, lx = logl(X);
      printf("%12.0Lf %14.6f %10lld %12.6Lf %12.6Lf %12.6Lf %10.6Lf %10.6Lf %10.6Lf %12.6Lf\n", X, (double)segu6 / 1e6, segwhere / 2,
             UI / (X - 50), I / X, DI / (X * lx), (I - DI) / (X * lx), segminUsigned, segmaxUsigned, segminD);
      fflush(stdout);
      segu6 = 0; segwhere = 0; segmaxU = 0; segminD = 1e30L; segmaxUsigned = -1e30L; segminUsigned = 1e30L; }
  }
  printf("\nA = (15-16 log 2)/9 = %.6Lf.  Columns from 'mean U' on are long double diagnostics; rows give the maxima on (previous X, X].\n", Aconst);
  printf("Endpoint checks (both sides): %lld\n", count);
  printf("Largest upper bound before log/truncation error: %lld/1000000 at 2x=%lld\n", (ll)maxu6, maxwhere);

  // ---- lower bound for D on blocks u <= 2x <= v = 17u/16 -------------------------------------------------
  vector<pair<ll, ll>> blocks; for (ll u = 100; u < N;) { ll v = min(N, 17 * u / 16); assert(v > u); blocks.push_back({u, v}); u = v; }
  vector<ll> units(blocks.size());
  #pragma omp parallel for schedule(dynamic)
  for (size_t bidx = 0; bidx < blocks.size(); bidx++) { ll u = blocks[bidx].first, v = blocks[bidx].second; Z sum = 0;
    size_t i = lower_bound(P.begin(), P.end(), (uint32_t)(v / 4)) - P.begin();
    for (; i < n && (ll)P[i] < u; i++) { Z p = P[i], a = u, b = 2 * p;
      if ((Z)u * v > 4 * p * p) { a = 2 * p; b = v; }
      if (2 * a <= b) continue; assert(a <= b);
      Z k = R * (4 * a * a - b * b) / (3 * a * b), d = R * (Z)llabs((ll)ap[i]) * ell[i] / (p * L);
      assert(0 <= k && k <= R && 0 <= d && d <= 2 * R); sum += (k * d) * (k * d); }
    assert(sum > R * R * R * R); units[bidx] = (ll)(sum / (R * R * R * R / 10000)); }
  size_t best = min_element(units.begin(), units.end()) - units.begin();
  printf("Diagonal blocks: %zu\nSmallest lower bound: %lld/10000 in block starting at 2x=%lld\n", blocks.size(), units[best], blocks[best].first);
  printf("DONE: range 50 <= x <= %lld.\n", N / 2);
  return 0;
}
