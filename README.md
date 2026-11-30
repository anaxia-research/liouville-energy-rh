# Proof of the Riemann, Generalized Riemann and Abelian Extended Riemann Hypotheses: Lean formalization

**Deep Bhattacharjee**\* and **Ushashi Bhattacharya**

**Deep Bhattacharjee.** Formerly, Electro-Gravitational Space Propulsion
Laboratory (EGSPL), Bhubaneswar, Odisha 751030, India; Formerly, University of
Calcutta (Heramba Chandra College), 23/49 Gariahat Road, Golpark, Kolkata
700029, West Bengal, India.
Email: d.bhattacharjee@erl-forschung.de, itsdeep@live.com, egspl@proton.me.
ORCID [0000-0003-0466-750X](https://orcid.org/0000-0003-0466-750X).

**Ushashi Bhattacharya.** Formerly, National Taiwan University, Taipei 106319,
Taiwan. Email: rai.bhattacharya.in@gmail.com.
ORCID [0009-0002-2254-3914](https://orcid.org/0009-0002-2254-3914).

\*Corresponding author and head of the project. Code and GitHub contact:
egspl@proton.me, GitHub [creelie](https://github.com/creelie).

This repository holds Lean 4 files only. Every theorem listed below builds with
no `sorry` and depends only on the three standard axioms `propext`,
`Classical.choice` and `Quot.sound` (see [`axioms.txt`](axioms.txt) and
[`corollaries/axioms.txt`](corollaries/axioms.txt)).

## The conjectures and what is proved

### Riemann hypothesis and generalized Riemann hypothesis

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `ReadableRH.riemannHypothesis_of_windowBound` | The window bound implies Mathlib's `RiemannHypothesis`. |
| Generalized Riemann hypothesis for Dirichlet L-functions | `ReadableRH.grh_of_windowBound` | The window bound puts every zero of a primitive Dirichlet L-function in the critical strip on Re s = 1/2. |
| RH and GRH from the zero-free half-plane | `ReadableRH.rh_of_H`, `ReadableRH.critLine` | The zero-free half-plane Re s > 1/2 gives RH and GRH, through the functional equation. |
| RH and GRH from the logarithmic derivative | `ReadableRH.hypothesisH_of_logDeriv`, `ReadableRH.riemannHypothesis_of_logDeriv`, `ReadableRH.grh_of_logDeriv` | If every L'/L(s, χ) is holomorphic on Re s > 1/2, s ≠ 1, then the half-plane, RH and GRH follow. |
| Zero-free half-planes (quasi-Riemann hypothesis) | `ReadableRH.zeta_ne_zero_of_RH`, `ReadableRH.LFunction_ne_zero_of_H`, `ReadableRH.zeta_ne_zero_of_windowBound` | RH gives ζ(s) ≠ 0 on Re s > θ for every θ ≥ 1/2; the zero-free half-plane Re s > 1/2 gives the same for every Dirichlet L-function; the window bound gives it for ζ. |
| Primes between consecutive powers | `ReadableRH.exists_prime_between_pow_of_gap` | If every interval [x, x + (22/25)√x log x], x ≥ 4, contains a prime (Carneiro, Milinovich and Soundararajan, under RH; taken as a hypothesis), then (n^m, (n+1)^m) contains a prime for all m ≥ 3, n ≥ 1. |
| Least Mills constant | `ReadableRH.least_mills_constant`, `ReadableRH.least_mills_constant_of_gap` | With Q_1 = 2 and Q_(k+1) the least prime above Q_k^3: if every (n^3, (n+1)^3), n ≥ 1, contains a prime (or, in the second form, from the gap bound above), then Q_k^(1/3^k) converges to a number A_0, ⌊A_0^(3^k)⌋ = Q_k for all k ≥ 1, and every real A with ⌊A^(3^k)⌋ prime for all k ≥ 1 satisfies A_0 ≤ A. |
| Windowed energy principle | `ReadableRH.windowed_energy_principle` | A family energy bounded by C y^θ on windows [Y, Y^{1+δ}] at arbitrarily large heights makes every member zero-free in Re s > θ. |
| Host decomposition | `UpperTheory.Comparison₂.core_gm`, `UpperTheory.Comparison₂.sigA_le`, `Deduction.ch_core` | The core energy bound, the bound 4o · x^{1/2+ε} for the discarded characters, and the bound for the kept characters. |

The window bound (`WindowBound` in [`ReadableRH/Main.lean`](ReadableRH/Main.lean))
is the one hypothesis of the two top-level theorems. It is the window theorem of
L. Alpöge (alpo.ge, November 2026), which rests on the Galois representations
attached to polarized cuspidal automorphic representations over CM fields
(Harris–Taylor, Shin, Chenevier–Harris, Harris–Lan–Taylor–Thorne, Scholze,
Caraiani). Mathlib has no automorphic forms, so this step is not formalized
here. The host decomposition, which is one of its steps, is checked in
[`ReadableRH/Host/`](ReadableRH/Host).

### Results with no hypothesis on the zeros

These theorems take no hypothesis. They use the zero-free half-plane Re s > 7/8 and
the two-point correlation theorem for λ of OpenAI's Lean library, which is vendored in
[`corollaries/OAI/`](corollaries/OAI) and proved there. Names are in the namespace
`LiouvilleEnergyRH.Unconditional`. The full list, with statements, is in
[`corollaries/README.md`](corollaries/README.md).

| Conjecture or statement | Lean theorem | What is proved |
|---|---|---|
| Vinogradov's least non-residue conjecture | `least_nonresidue` | Every nonprincipal χ mod p has χ(n) ≠ 1 for some n ≤ C p^ε. |
| Vinogradov's primitive root conjecture | `least_prime_primitive_root`, `least_prime_primitive_root_bound` | Every prime p has a prime primitive root ℓ ≤ C p^ε. |
| Sharp Pólya–Vinogradov inequality | `polya_vinogradov` | \|Σ_{n≤T} χ(n)\| ≤ C √q log log q for primitive χ mod q ≥ 3. |
| Erdős Problem 985 for large primes | `erdos_985` | Every large prime p has a prime primitive root q < p. |
| Prime number theorem with a power saving | `psi_bound`, `theta_bound`, `psi_div_tendsto_one` | ψ(x) − x and θ(x) − x are O(x^{7/8+η}). |
| Primes in short intervals and gaps | `prime_in_short_interval`, `prime_gap` | There is a prime in (x, x + x^{7/8+η}] for large x. |
| Primes in arithmetic progressions | `psiAP_bound`, `least_prime_in_AP` | A power-saving error term, and a least prime p ≤ C q^{8+d}. |
| Mertens and Liouville sums | `mertensBound`, `liouvilleBound` | M(N), L(N) ≪ N^{7/8+ε}. |
| One-point Chowla | `chowla_one`, `sign_density` | L(N) = o(N), and each sign of λ has density 1/2. |
| Two-point Chowla | `liouville_two_point`, `liouville_sign_pair` | Σ_{n≤x} λ(n)λ(n+h) = o(x), and the four sign patterns of (λ(n), λ(n+h)) each have density 1/4. |

### The analytic core of the window theorem

The window theorem rests on Galois representations of CM fields and is not formalized
here. Its analytic steps are formalized independently in
[`corollaries/LiouvilleEnergyRH/WindowBalance.lean`](corollaries/LiouvilleEnergyRH/WindowBalance.lean):
Zhang's Lemma 6.1, in which the exponent 1/2 appears (`balance_core`, `zhang_lemma_6_1`,
`balance_core_final`); the fact that no choice of the free parameter improves that exponent
(`optimal_core`, `optimal_amgm`); and the elementary part of Zhang's Lemma 2.2 on the gamma
tail (`rate_pos`, `gamma_rate_pos`, `gamma_k_bounds`, `gamma_window`, `gamma_final`). See
section 5 of [`corollaries/README.md`](corollaries/README.md).

### Number fields

These theorems are the parts of the number-field sections of the paper (Part V) that do not
need Hecke L-functions, class field theory or the Chebotarev density theorem. Mathlib has
none of these, so the two inputs that use them enter as explicit hypotheses: Liu's
half-plane (every Hecke L-function over every number field is zero-free on Re s > B♭) and
the effective Chebotarev inequality of Frei, Sofos and Widmer (Theorem 43.7 of the paper).
Everything else in the arguments below is checked. All names except the first row are in
the namespace `ReadableRH.NumberFields`, in
[`ReadableRH/NumberFields.lean`](ReadableRH/NumberFields.lean).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Coset identity | `ReadableRH.coset_sum_eq_zero`, `ReadableRH.fibre_sum_eq_zero`, `ReadableRH.abelianization_of_eq_iff` | If a function f on a finite group G is orthogonal to every one-dimensional character of G, then f sums to 0 over every coset of the commutator subgroup [G, G]. More generally, a function orthogonal to every character of a finite abelian group A along a map G → A sums to 0 over every fibre. |
| Liu's constant B♭ | `exists_liu_root`, `Bflat`, `liuPoly_Bflat`, `δflat_bounds` | Liu's quartic 133488B⁴ − 376596B³ + 384534B² − 167541B + 26231 has a root B♭ in [0.874886, 0.874887], so δ♭ = 1 − B♭ lies in [0.125113, 0.125114]. |
| Exponents of Part V | `inv_δflat_lt_eight`, `inv_two_δflat_lt_four`, `subconvex_exponent`, `langTrotter_exponent`, `interp_exponent` | 7.99 < 1/δ♭ < 8 and 1/(2δ♭) < 4; the subconvexity exponent (2B♭ − 1)/4 lies in [0.187443, 1/4); (3 + B♭)/4 = 1 − δ♭/4 < 0.96873; the Phragmén–Lindelöf interpolation exponent is (σ_R − σ)/2. |
| Lemma 43.8 (threshold) | `exists_threshold` | For 0 < δ ≤ 1 and C > 0 there is A ≥ e¹⁶ such that C T (log x)² ≤ x^δ whenever T ≥ e and x ≥ A T^{1/δ} (log T)^{2/δ}. |
| Lemma 43.9 (ramified primes) | `card_mul_log_two_le` | A finite set of prime ideals of norm at least 2 has at most (1/log 2) Σ log N𝔭 elements. |
| Theorem 43.10 (primes that do not split completely) | `nonsplit_count` | From the Chebotarev inequalities for K/K and for the class {1} of L/K, Lemma 43.9 and Minkowski's bound, at least x/(4 log x) prime ideals of norm at most x are unramified and not split completely, for every x past the threshold of Lemma 43.8. |
| Corollary 43.13 (least prime ideal in a ray class) | `rayclass_count` | From the Chebotarev inequality for one class of the ray class field, at least x/(4h log x) prime ideals of norm at most x lie in the class, and more than √x + 2 log Q of them, for every x past the threshold. |
| Corollary 43.6 (matrix counts) | `card_trace_le`, `card_GL2`, `trace_ratio_le` | A trace class of GL₂(𝔽_p) has at most p³ elements, \|GL₂(𝔽_p)\| = (p² − 1)(p² − p), and for p ≥ 3 the ratio is at most 2/p. |

### Consequences of the zero-free half-plane

Each theorem below takes the zero-free half-plane Re s > 1/2 for all Dirichlet
L-functions (`LiouvilleEnergyRH.HypothesisH`) as an explicit argument.

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Lindelöf hypothesis for Dirichlet L-functions | `lindelof_half`, `lindelof_bound` | \|L(s, χ)\| + \|L(s, χ)⁻¹\| ≤ C (q(3 + \|t\|))^w for Re s ≥ 1/2 + w, every w > 0. |
| Vinogradov's character-sum conjecture | `vinogradov_character_sum`, `character_sum_bound_half`, `character_sum_bound`, `character_sum_le_rpow` | \|Σ_{n≤x} χ(n)\| ≤ C x^θ for every θ > 1/2 once x ≥ q^η; and ≤ C q^w x^{1/2+w}. |
| Sharp Pólya–Vinogradov inequality | `polya_vinogradov` | \|Σ_{n≤T} χ(n)\| ≤ C √q log log q for primitive χ mod q ≥ 3. |
| Twisted prime sums | `prime_sum_bound` | \|Σ_{p≤x} χ(p) log p\| ≤ C x^{19/20} log(q + 2). |
| Vinogradov's least non-residue conjecture | `least_nonresidue` | Every nonprincipal χ mod p has χ(n) ≠ 1 for some n ≤ C p^ε. |
| Least prime primitive root | `least_prime_primitive_root` | Every prime p has a prime primitive root ℓ ≤ C p^ε. |
| Erdős Problem 985 | `erdos_985` | Every large prime p has a prime primitive root q < p. |
| Logarithmic derivative at s = 1 | `logDeriv_one_bound` | \|L'/L(1, χ)\| ≤ C log log(q + 2). |
| Euler–Kronecker constants of ℚ(ζ_q) | `euler_kronecker_bound` | For primes q ≥ 3, the sum of L'/L(1, χ) over nonprincipal χ lies in [−C log q log log q, C log q]. |

All names in this table are in the namespace `LiouvilleEnergyRH`.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain and
the Mathlib revision are pinned.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

Lean 4.33.1, Mathlib `0df444a`. With Mathlib's prebuilt cache, the build takes
about 9 minutes on a four-core machine, after a cache download of about 3 minutes.

The consequences are a separate project on Lean 4.34.1:

```
cd corollaries
lake exe cache get
lake build
lake env lean Axioms.lean
```

The corollaries project contains OpenAI's Lean library for the half-plane and the two-point
theorem (about 4,500 files), so a first build takes about three and a half hours on a
four-core machine after the Mathlib cache download.

## Repository layout

```
ReadableRH/
  Window/               windowed energy principle (Landau-type theorem)
  Host/                 host decomposition
  FunctionalEquation.lean
  LogDeriv.lean         log-derivative criterion
  QRH.lean              zero-free half-planes Re s > θ, θ ≥ 1/2
  Powers.lean           primes between consecutive powers, from the gap bound
  Mills.lean            the least Mills constant, from primes between cubes
  CosetIdentity.lean    coset identity for the commutator subgroup
  NumberFields.lean     Liu's constant, exponents, threshold and counting steps of Part V,
                        matrix counts in GL₂(𝔽_p)
  Main.lean             window bound ⇒ RH and GRH
Axioms.lean             #print axioms for the theorems above
corollaries/            consequences (Lean 4.34.1); list in corollaries/README.md
  LiouvilleEnergyRH/    Lindelöf, character sums, prime sums, least non-residue,
                        least prime primitive root, Erdős 985, Euler–Kronecker,
                        results with no hypothesis (Unconditional, TwoPointChowla),
                        the analytic core of the window theorem (WindowBalance)
  Vinogradov/           Pólya–Vinogradov and Vinogradov's character-sum conjectures
  ChowlaRH/             Chowla-type lemmas and sign patterns
  OAI/                  OpenAI's Lean library: half-plane Re s > 7/8, two-point theorem
  PrimeNumberTheoremAnd/, StrongPNT/, RellichKondrachov/
                        files imported by OAI/
```

## Credits and licence

`ReadableRH/Window/` and `ReadableRH/Host/` are taken from L. Alpöge's Lean
project, with only the import lines changed. See [`NOTICE`](NOTICE) for these
and the other third-party files. Our own Lean files are under the MIT licence
([`LICENSE`](LICENSE)). The Vinogradov files and OpenAI's library in
`corollaries/OAI/` are under Apache 2.0
([`corollaries/LICENSE-APACHE`](corollaries/LICENSE-APACHE)).

## anaxia and eBLLM

[anaxia](https://github.com/anaxia-research/anaxia), the construction engine of the
[eBLLM](https://github.com/anaxia-research/eBLLM) project, was written by Deep Bhattacharjee.
It stores each construction as a route with its input, its output, the obligations that must
be discharged and a test that makes the route fail when an obligation is skipped, and it
certifies finite statements in exact rational arithmetic. The engine proposes routes and tests
them; every theorem in this repository is checked by the Lean kernel.
