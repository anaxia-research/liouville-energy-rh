# Proof of the Grand Riemann Hypothesis: Lean formalization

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
`Classical.choice` and `Quot.sound` (see [`axioms.txt`](axioms.txt),
[`corollaries/axioms.txt`](corollaries/axioms.txt) and
[`grand/axioms.txt`](grand/axioms.txt)).

## The conjectures and what is proved

### Proof of the Grand Riemann Hypothesis

Part V of the paper (Sections 43 and 44) and its Appendix U rest on OpenAI's formal proof of
the extended Riemann hypothesis for every number field, with every finite-order Hecke and
Artin L-function (release of 12 December 2026; Theorem 43.1 of the paper). It is in the
separate Lake project [`grand/`](grand/README.md): OpenAI's Lean library, copied unchanged
under the Apache License 2.0 and built here from source, together with the consequences
proved for the paper. The comparator challenge statements and the solution declarations
were compared in one environment and are identical. Every theorem in this table depends
only on the three standard axioms ([`grand/axioms.txt`](grand/axioms.txt)).

| Conjecture or statement | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` | Every nontrivial zero of ζ has real part 1/2. |
| Generalized Riemann hypothesis | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` | The same for every Dirichlet L-function. |
| Extended Riemann hypothesis | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` | The same for the Dedekind zeta function of every number field. |
| Hecke L-functions | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction` | Every finite-order Hecke L-function has its zeros in the critical strip on the line. |
| Artin L-functions (Theorem 43.7 of the paper: the Riemann hypothesis over finite Galois groups) | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` | Every Artin L-function has no zero and no pole in the critical strip off the line. |
| Zero-free half-planes (Section 43 of the paper) | `GaloisGRH.riemannZeta_ne_zero_of_half_lt_re`, `GaloisGRH.LFunction_ne_zero_of_half_lt_re`, `GaloisGRH.LFunction_zero_re_eq_half`, `GaloisGRH.dedekindZeta_ne_zero`, `GaloisGRH.heckeLFunction_zero_free`, `GaloisGRH.artinLFunction_regular` | No zero of ζ, of a Dirichlet L-function, of a Dedekind zeta function or of a Hecke L-function, and no zero or pole of an Artin L-function, with 1/2 < Re s < 1 (finitely many Euler factors omitted for Hecke and Artin L-functions). |
| No Siegel zero | `GaloisGRH.no_siegel_zero` | No Dirichlet L-function vanishes at a real point of (1/2, 1). |
| Weight two (Section 44 of the paper) | `GaloisGRH.sq_ne_mul_prime_pow_odd`, `GaloisGRH.gaussian_eq_of_norm_sub_eq_zero`, `GaloisGRH.hodge_pieces_sum` | a² ≠ c·p^k for a ≠ 0, k odd and p not dividing c (the parity step); two Gaussian integers whose difference has norm 0 are equal (each Frobenius map serves one prime); Σ_{a+b=2p} C(n,a)C(n,b) = C(2n,2p) (the Hodge pieces on the powers of y² = x³ − x). |
| Prime transport (Appendix U of the paper) | `GaloisGRH.sato_tate_mean_sin`, `GaloisGRH.sato_tate_mean_cos`, `GaloisGRH.cm_mean_sin` | The Sato–Tate means of sin θ and cos θ are 8/(3π) and 0; the uniform mean of sin θ on [0, π] is 2/π. |
| Windows of the bridge matrix (Remark 44.22 of the paper) | `GaloisGRH.cosh_half_sub`, `GaloisGRH.log_four_lt`, `GaloisGRH.lt_log_five`, `GaloisGRH.window_prime_powers` | cosh((x − y)/2) = cosh(x/2) cosh(y/2) − sinh(x/2) sinh(y/2), so the cancellation matrix is the difference of two rank-one Gram matrices; log 4 < 1.6 < log 5, so a window of length 1.6 admits exactly the prime powers 2, 3 and 4. |
| Abelian Galois groups (Corollary 48.17 of the paper) | `GaloisGRH.card_eq_of_comm_of_transitive`, `GaloisGRH.card_gal_eq_natDegree_of_comm` | A group whose elements commute, acting faithfully and transitively on a finite set, has as many elements as the set; so an irreducible polynomial over ℚ with abelian Galois group has a Galois group of order equal to its degree. |
| Windows of weight two (Propositions 44.23 and 44.25 of the paper) | `GaloisGRH.window_log_three`, `GaloisGRH.window_log_four`, `GaloisGRH.abs_le_two_of_sq_le_eight`, `GaloisGRH.abs_le_three_of_sq_le_twelve`, `GaloisGRH.wall_potential_at_shift`, `GaloisGRH.log_six_sub_log_two`, `GaloisGRH.two_mul_abs_le_sq_add_sq`, `GaloisGRH.one_sub_exp_neg_sub_mul_pos` | The elementary steps of the first three windows: a window of length log 3 admits only the prime 2, one of length log 4 only 2 and 3; \|a₂\| ≤ 2 and \|a₃\| ≤ 3 from Hasse's bounds; the wall potential at the edge is log 6; the overlap bound 2\|xy\| ≤ x² + y²; and the first-window constant increases with the weight. |
| Bhattacharjee's stamp function (Proposition 44.29 and Appendix W of the paper) | `GaloisGRH.stamp_antitone`, `GaloisGRH.antitone_neg_of_neg`, `GaloisGRH.no_uniform_positive_stamp`, `GaloisGRH.add_sq_le_two_mul` | The largest stamp is non-increasing in the window length; once negative it stays negative; a stamp tending to 0 has no positive constant below it; (a + b)² ≤ 2a² + 2b². |
| Bhattacharjee's global certificate (Appendix X of the paper) | `GaloisGRH.margin_of_pointwise`, `GaloisGRH.mass_at_real_ordinate`, `GaloisGRH.norm_sq_le_one_add_sq`, `GaloisGRH.margins_eventually_small`, `GaloisGRH.small_of_tendsto_zero` | A pointwise margin passes to every nonnegative average; at a real ordinate the mass is \|w\|²; \|1/2 + iγ\|² ≤ 1 + γ²; margins of window certificates below a stamp that falls to 0 are eventually below every positive number. |
| The first window for every character (Proposition 44.28 of the paper) | `GaloisGRH.dirichlet_even_mod_one`, `GaloisGRH.dirichlet_even_mod_two`, `GaloisGRH.no_odd_weight_mod_le_two` | Every Dirichlet character of modulus 1 or 2 is even, so newforms of odd weight have level at least 3. |
| Weight two in the windows and Bhattacharjee's bound tube (Appendix X, Corollaries X.8 and X.10 of the paper) | `GaloisGRH.certificate_shrink`, `GaloisGRH.wall_series`, `GaloisGRH.sealed_of_le`, `GaloisGRH.sealed_eq_Ioi_of_unbounded`, `GaloisGRH.fibre_of_le`, `GaloisGRH.boundTube_eq_univ_iff` | A certificate of length log 4 gives one of every shorter length with the same margin; the wall series Σ 2^{−(m+1)/2}/(m+1) = −log(1 − 2^{−1/2}); sealed sets and fibres of non-increasing stamps are intervals from 0, the whole half-line once they reach every length; the tube is full exactly when every fibre is. |
| The Hilbert–Pólya coverage (Theorem X.11 of the paper) | `GaloisGRH.eigenvalue_im_eq_zero`, `GaloisGRH.re_half_add_ordinate`, `GaloisGRH.diagOp_isSymmetric`, `GaloisGRH.diagOp_single` | The eigenvalues of a symmetric operator are real, so its ordinates give zeros on the critical line; a diagonal operator with real entries is symmetric with the standard basis as eigenvectors. |
| The tube equivalences (Appendix Y, Theorem Y.8 of the paper) | `GaloisGRH.sealedSet_eq_Ioi_iff_not_bddAbove`, `GaloisGRH.stamp_nonneg_iff_limit_eq_zero`, `GaloisGRH.fibre_eq_Ioi_iff_forall`, `GaloisGRH.tube_equivalences` | For a non-increasing stamp, a full sealed set, an infinite Bhattacharjee ceiling, a zero Bhattacharjee limit and a nonnegative stamp are equivalent; with Weil's criterion each is the Riemann hypothesis, and a fibre is full exactly when the hypothesis holds for every member. |

The Riemann hypothesis in weight two (elliptic curves over ℚ and modular forms of weight two)
is proved in the windows above; Theorem 44.19 of the paper reduces the rest to one residual
statement, Appendix W shows it is the positivity of the stamp function on every window,
Appendix X shows it is the positivity of the global certificate (the measure of the zeros),
bounded below in every window up to log 4 (Corollary X.8) and equivalent to the weight-two fibre
of Bhattacharjee's bound tube being the whole half-line (Corollary X.10),
and only the finite steps above are formalized.

### The window-bound route to RH and GRH

Parts I and III of the paper prove RH and GRH a second way: the energy method turns a bound
for the energy of a cyclic family on sparse windows (the window bound) into the critical line.
That reduction is formalized in [`ReadableRH/`](ReadableRH).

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

These theorems are the parts of Sections 39 and 40 of the paper (Part IV, the extended Riemann hypothesis) that
do not need Hecke L-functions, class field theory or the Chebotarev density theorem. Mathlib has
none of these, so the two inputs that use them enter as explicit hypotheses: Liu's
half-plane (every Hecke L-function over every number field is zero-free on Re s > B♭) and
the effective Chebotarev inequality of Frei, Sofos and Widmer (Theorem 40.8 of the paper).
Everything else in the arguments below is checked. All names except the first row are in
the namespace `ReadableRH.NumberFields`, in
[`ReadableRH/NumberFields.lean`](ReadableRH/NumberFields.lean).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Coset identity | `ReadableRH.coset_sum_eq_zero`, `ReadableRH.fibre_sum_eq_zero`, `ReadableRH.abelianization_of_eq_iff` | If a function f on a finite group G is orthogonal to every one-dimensional character of G, then f sums to 0 over every coset of the commutator subgroup [G, G]. More generally, a function orthogonal to every character of a finite abelian group A along a map G → A sums to 0 over every fibre. |
| Liu's constant B♭ | `exists_liu_root`, `Bflat`, `liuPoly_Bflat`, `δflat_bounds` | Liu's quartic 133488B⁴ − 376596B³ + 384534B² − 167541B + 26231 has a root B♭ in [0.874886, 0.874887], so δ♭ = 1 − B♭ lies in [0.125113, 0.125114]. |
| Exponents of Part IV | `inv_δflat_lt_eight`, `inv_two_δflat_lt_four`, `subconvex_exponent`, `langTrotter_exponent`, `interp_exponent` | 7.99 < 1/δ♭ < 8 and 1/(2δ♭) < 4; the subconvexity exponent (2B♭ − 1)/4 lies in [0.187443, 1/4); (3 + B♭)/4 = 1 − δ♭/4 < 0.96873; the Phragmén–Lindelöf interpolation exponent is (σ_R − σ)/2. |
| Lemma 40.9 (threshold) | `exists_threshold` | For 0 < δ ≤ 1 and C > 0 there is A ≥ e¹⁶ such that C T (log x)² ≤ x^δ whenever T ≥ e and x ≥ A T^{1/δ} (log T)^{2/δ}. |
| Lemma 40.10 (ramified primes) | `card_mul_log_two_le` | A finite set of prime ideals of norm at least 2 has at most (1/log 2) Σ log N𝔭 elements. |
| Theorem 40.11 (primes that do not split completely) | `nonsplit_count` | From the Chebotarev inequalities for K/K and for the class {1} of L/K, the bound for the ramified prime ideals that Lemma 40.10 gives and the bound for the degree (all three taken as hypotheses), at least x/(4 log x) prime ideals of norm at most x are unramified and not split completely, for every x past the threshold of Lemma 40.9. |
| Corollary 40.14 (least prime ideal in a ray class) | `rayclass_count` | From the Chebotarev inequality for one class of the ray class field, at least x/(4h log x) prime ideals of norm at most x lie in the class, and more than √x + 2 log Q of them, for every x past the threshold. |
| Corollary 40.7 (matrix counts) | `card_trace_le`, `card_GL2`, `trace_ratio_le` | A trace class of GL₂(𝔽_p) has at most p³ elements, \|GL₂(𝔽_p)\| = (p² − 1)(p² − p), and for p ≥ 3 the ratio is at most 2/p. |

### Totally real and CM fields

The extended Riemann hypothesis for totally real and CM fields is the theorem of Axiom Math
(arXiv:2611.01389, Theorems 1.1, 1.3 and 1.4; Theorem 41.1 of the paper): every Hecke
L-function of a totally real field whose character has the same sign at every real place,
and the Dedekind zeta function of every CM field, is zero-free on Re s > 1/2. It rests on
the averaged Colmez conjecture (Yuan–Zhang; Andreatta, Goren, Howard and Madapusi Pera), the
Brumer–Stark conjecture (Dasgupta–Kakde) and the work of Dasgupta, Kakde, Silliman and
Wang. Section 41 of the paper derives from it the Riemann hypothesis for the Artin
L-functions of extensions L/K with L totally real or CM, for every even two-dimensional
representation of Gal(Q̄/Q), the Chebotarev theorem with square-root error and the least
prime of Bach and Sorenson, small generators of the class group of a totally real field, and
the discriminant bounds of Odlyzko and Poitou. Mathlib has no Hecke or Artin L-functions, so
the theorem of Axiom Math, Brauer's induction theorem for Artin L-functions and the explicit
formula of Weil and Poitou are not formalized. The finite steps of these arguments are
checked in the namespace `ReadableRH.TotallyRealCM`, in
[`ReadableRH/TotallyRealCM.lean`](ReadableRH/TotallyRealCM.lean). Appendix Q of the paper
gives the calculations of Section 41 in full and proves (Proposition Q.2) that this input
reaches exactly the Artin L-functions on which complex conjugation acts as a scalar, so that
the first field outside its reach is ℚ(∛2).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Corollary 41.10 (even two-dimensional representations) | `matrix_two_eq_pm_one` | A 2 × 2 complex matrix A with A² = 1 and det A = 1 is 1 or −1, so complex conjugation acts as a scalar in every even two-dimensional representation. |
| Corollary 41.10 (images of odd order) | `eq_one_of_sq_eq_one_of_odd_card` | In a finite group of odd order, an element with g² = 1 is 1. |
| Corollary 41.10 (one complex conjugation) | `eq_of_faithful`, `central_of_faithful` | Under a faithful representation, all complex conjugations with the same scalar image are one element, and that element is central. |
| Corollary 41.12 (generators of the class group) | `closure_eq_top_of_characters` | A subset of a finite commutative group on which no nontrivial character is identically 1 generates the group. |
| Theorem 41.13 (test function) | `G_zero`, `G_one`, `hasDerivAt_G`, `G_antitoneOn`, `G_nonneg`, `G_le_one`, `one_sub_G_le` | G(u) = (1 − u) cos πu + (sin πu)/π has G(0) = 1, G(1) = 0, G′(u) = −π(1 − u) sin πu, is decreasing with 0 ≤ G ≤ 1 on [0, 1], and 1 − G(u) ≤ π²u²/2 there. |
| Theorem 41.13 (kernels) | `inv_two_sinh_le`, `inv_two_cosh_le`, `eight_sinh_lt`, `tail_constant` | 1/(2 sinh(x/2)) ≤ e^{−x/2}/(1 − e^{−4}) for x ≥ 4, 1/(2 cosh(x/2)) ≤ e^{−x/2}, 8 sinh(b/2) < 4e^{b/2} and 2/(1 − e^{−4}) ≤ 2.04. |
| Theorem 41.13 (final inequality) | `disc_bound` | From the explicit formula (taken as a hypothesis) with nonnegative sums over zeros and prime ideals, log Δ_K / n ≥ γ + c + πr₁/(2n) − (83.05 + 76.51 r₁/n)/b² − 4.04 e^{−b/2} − 4e^{b/2}/n. |

### CM fields of small relative class number

Theorem 41.17 of the paper: for every CM field K of degree 2n, log h⁻(K) > 0.2766 n − 13.797.
So h⁻(K) ≥ 2 once [K : ℚ] ≥ 100, and every CM field with class number one has degree at most
98 (Lee and Kwon obtained 104 under the extended Riemann hypothesis). The proof uses the
Riemann hypothesis for ζ_K and ζ_k, k the maximal totally real subfield, from the theorem of
Axiom Math, through the Hadamard product of the completed zeta function, the explicit formula
with the test functions sech(x/2)/(1 + (x/b)²) and G(x/b_O), and the class number formula.
These analytic steps are not formalized. The inequalities between single terms of the zero
sums, the combination with Δ_K ≥ Δ_k², and the final arithmetic are checked in the namespace
`ReadableRH.CMDegreeBound`, in [`ReadableRH/CMDegreeBound.lean`](ReadableRH/CMDegreeBound.lean);
the transcendental constants (three integrals, a supremum, gamma and digamma values) enter as
hypotheses with the enclosures computed in ball arithmetic by `julia/cm/cm_degree_bound.jl` in
[Openproblemsforfieldsmedal1](https://github.com/anaxia-research/Openproblemsforfieldsmedal1).
The namespace `ReadableRH.CMClassNumber`, in
[`ReadableRH/CMClassNumber.lean`](ReadableRH/CMClassNumber.lean), checks the finite facts
behind Remark 41.23 about the list of normal CM fields with class number one of Hofmann and
Sircana (arXiv:2011.12089).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Lemma 41.19 (single terms) | `dist_sq_identity`, `log_one_add_ge`, `term_lower`, `term_upper`, `recip_bound` | (s − 1/2)² + y = (1/4 + y) + s(s − 1); log(1 + z) ≥ z/(1 + z); for 0 ≤ x ≤ 1/2, a² ≥ 1/4, y ≥ 0: x(y − a²)/(a² + y)² ≤ log(1 + x/(1/4 + y)) ≤ x/(1/4 + y); and (1/2)/(1/4 + y) ≤ (2σ₁ − 1)(σ₁ − 1/2)/((σ₁ − 1/2)² + y) for σ₁ ≥ 1. |
| Theorem 41.17 (combination, (41.9)) | `combine` | If αL − βL_k + R ≤ Q with α ≥ 0, L ≥ 2L_k, L_k ≥ P and 2α − β ≥ 0, then (2α − β)P + R ≤ Q. |
| Proposition 41.22 (final arithmetic) | `a_pos`, `slope`, `const0`, `V_pos` | The coefficient a is positive, and from the enclosures of the constants (with Mathlib's bounds for π and log 2) the slope of V(n) exceeds 0.2766, its constant term exceeds −13.797, and V(n) > 0 for every n ≥ 50. |
| Remark 41.23 (centre of S₃) | `perm3_center_trivial` | The symmetric group on three letters has trivial centre, so the Hilbert class field of ℚ(√−23) has no central complex conjugation. |
| Remark 41.23 (discriminant bounds) | `disc_bound_16` … `disc_bound_96`, `disc_bound_56_short`, `disc_bound_88_short`, `disc_bound_56_fixed`, `disc_bound_88_fixed` | α(d)^d ≤ B(d) for the root-discriminant bounds of Lee and Kwon in nine degrees; for d = 56 and d = 88 the stated bounds 10^103 and 10^152 lie below α(d)^d, and 10^104 and 10^153 cover them. |
| Remark 41.23 (counts) | `sum_hOne`, `sum_hMinusOne`, `split_hOne`, `split_hMinusOne` | The tables of Hofmann and Sircana add up to 227 normal CM fields with class number one and 368 with relative class number one, split 172 + 55 and 302 + 66 into abelian and non-abelian fields. |

### Brumer–Stark at the prime 2: inclusion implies equality

Appendix S of the paper reduces the input of Axiom Math at the prime 2 to the theorem of
Dasgupta, Kakde, Silliman and Wang on Fitting ideals of Ritter–Weiss modules, and Theorem S.17
proves in full the step of that theorem which turns an inclusion of Fitting ideals into an
equality. The proof compares orders of finite modules with the class number formula. When the
Galois group is a 2-group, Lemma S.22 obtains the orders of the components directly from the
class number formula, and Corollary S.23 then needs the inclusion for one field and one pair
only. Mathlib has no Ritter–Weiss modules, Stickelberger elements or L-values at s = 0, so
those inputs are not formalized; the finite algebraic steps are checked in the namespace
`ReadableRH.BrumerStarkTwo`, in [`ReadableRH/BrumerStarkTwo.lean`](ReadableRH/BrumerStarkTwo.lean),
and, for the rows on Lemma S.22 and Corollary S.23, in the namespace
`ReadableRH.TwoGroupsAndReach`, in [`ReadableRH/TwoGroupsAndReach.lean`](ReadableRH/TwoGroupsAndReach.lean).
The orbits of Lemma S.22 are orbits of the Galois group, which acts on the values of a
character by ζ ↦ ζ^k; the Lean theorems give the orbit under these powers, and the fact that
every odd k occurs (the irreducibility of the cyclotomic polynomial Φ_{2^n} over ℚ₂) is not
formalized.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Theorem S.17, Step 1 (every inequality is an equality) | `eq_of_le_of_prod_eq`, `eq_of_le_of_prod_eq_nat` | If 0 < a_i ≤ b_i for every i in a finite set and the products agree, then a_i = b_i for every i (over ℝ and over ℕ). |
| Theorem S.17, Step 1 (units 1 − σ_v) | `cyclotomic_eval_one_dvd`, `cyclotomic_eval_one_odd` | Φ_m(1) divides m for m > 1, so it is odd for odd m > 1, and 1 − ζ is a 2-adic unit for every root of unity ζ ≠ 1 of odd order. |
| Theorem S.17, Step 2 (equality of ideals) | `ideal_eq_of_le_of_card_eq` | If I ≤ J are ideals with R/I finite and #(R/I) = #(R/J), then I = J. |
| Theorem S.17, Step 3 (lifting units) | `isUnit_of_isUnit_surj` | In a local ring, an element whose image under a surjection onto a nonzero ring is a unit is a unit. |
| Lemma S.19 (cyclic groups) | `cyclic_unique_order_two`, `cyclic_subgroup_even_mem` | A finite cyclic group has at most one element of order two, and every subgroup of even order contains it. |
| Lemma S.22 (the element c) | `existsUnique_orderOf_eq_two`, `orderOf_pow_two_pow_pred`, `mem_of_ne_bot`, `mem_of_exists_apply_ne_one` | A cyclic group of order 2^n, n ≥ 1, has exactly one element c of order 2, namely g^(2^(n−1)) for a generator g. Every nontrivial subgroup contains c, so every decomposition group on which a character is nontrivial contains c. |
| Lemma S.22 (odd characters) | `injective_iff_apply_ne_one`, `apply_eq_neg_one_iff_injective` | A character α of such a group is faithful if and only if α(c) ≠ 1, and, with values in a domain in which 2 ≠ 0, if and only if α(c) = −1. |
| Lemma S.22 (one orbit) | `exists_odd_pow_eq`, `card_injective_characters` | Any two odd characters with values in a domain differ by an odd power, β = α^k, so the odd characters form one orbit under g ↦ g^k with k odd; if there is one, there are exactly 2^(n−1). |
| Corollary S.23 (Step 2 of Theorem S.17 for one field and one pair) | `eq_one_of_prod_eq_one`, `norm_eq_one_of_norm_prod_eq`, `isUnit_of_card_quotient_eq_one` | If 0 ≤ b_i ≤ 1 and ∏ b_i = 1, then every b_i = 1. So \|∏ α(Θy)\| = \|∏ α(Θ)\| ≠ 0 with \|α(y)\| ≤ 1 for every α in an orbit gives \|α(y)\| = 1 for every α in it, in any normed field. If #(R/yR) = 1, then y is a unit. |

### Brumer–Stark at the prime 2: the cocycle criterion

Subsection S.6 of the paper proves property (1)(d) of the Ritter–Weiss module, the cocycle
criterion (Proposition S.13): a 1-cocycle κ : G_F → N with the stated local conditions gives
a homomorphism of G-modules ∇ → N whose image is generated by κ(G_F) and the elements x_v.
The proof works at one finite level L/F, where it needs three lemmas: cocycles and the
augmentation ideal (Lemma S.14), coinflation for a normal subgroup (Lemma S.15) and duality at a
finite level (Lemma S.16). Mathlib has no Tate sequences, idele class groups or reciprocity
maps, so Lemma S.16 and the local symbols are not formalized; the group theory is checked
in the namespace `ReadableRH.Cocycle`, in
[`ReadableRH/CocycleCriterion.lean`](ReadableRH/CocycleCriterion.lean). There a group X acts on
an abelian group A, `IsCocycle κ` says κ(gh) = κ(g) + g κ(h), `phi κ` is the map
Σ n_g [g] ↦ Σ n_g κ(g) on ℤ[X], and `aug` is the augmentation.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Lemma S.14 (i) | `map_one`, `map_inv`, `phi_basis`, `phi_lmul`, `phi_lmul_of_aug` | κ(1) = 0 and κ(g⁻¹) = −g⁻¹κ(g); φ(g − 1) = κ(g) and φ([h]z) = ε(z)κ(h) + hφ(z), so φ is X-linear on the augmentation ideal. |
| Lemma S.14 (i), coboundaries | `phi_coboundary_of_aug` | If κ(g) = (g − 1)x for all g, then φ(z) = zx on the augmentation ideal. |
| Lemma S.14 (ii) | `map_mul_of_mem`, `map_mul_comm`, `map_conj`, `phi_lmul_sub_of_aug` | On a subgroup Γ acting trivially, κ is a homomorphism, κ(γγ′) = κ(γ′γ), κ(gγg⁻¹) = gκ(γ), and φ((γ − 1)z) = 0 for z in the augmentation ideal. |
| Proposition S.13 (the finite level) | `kerOn_normal`, `map_mul_kerOn`, `map_kerOn_mul` | For a normal subgroup Γ acting trivially, the elements of Γ killed by κ form a normal subgroup K₀, and κ is constant on the cosets of K₀, so it is inflated from X/K₀. |
| Lemma S.15 (coinflation) | `smul_normElt`, `normElt_of_fixed` | For a finite normal subgroup Γ, the norm element a ↦ Σ_{γ∈Γ} γa commutes with the action of X, and it is multiplication by \|Γ\| on elements fixed by Γ. |

### Ramsey numbers of linked double stars

Subsection 23.2 of the paper proves the two conjectures of Karamchedu, Karamchedu, Klawe and
Vindas-Meléndez on the Ramsey numbers of linked double stars S_c(n, m) for long links, and the
even one also for n ≥ 3p − 4 (Theorem 23.4). The lower bound is Burr's (Lemma 23.5), proved
here; the upper bound for long links is the theorem of Montgomery, Pavez-Signé and Yan on
Ramsey numbers of trees with bounded degree (Theorem 23.6), and for m ≥ p − 2 the theorem of
Karamchedu, Karamchedu, Klawe and Vindas-Meléndez. Both published theorems enter as explicit
hypotheses, `MPYStatement` and `KKKVStatement`, and everything else is checked in the
namespace `ReadableRH.DoubleStar`, in
[`ReadableRH/DoubleStarRamsey.lean`](ReadableRH/DoubleStarRamsey.lean). There `S c n m` is the
linked double star, a colouring of K_N is a graph on `Fin N` (its red edges), `Arrow H N`
says that every colouring has a monochromatic copy of H, and `ramsey H` is the least such N.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Lemma 23.5 (Burr's colouring) | `not_arrow_even`, `not_arrow_odd`, `le_ramsey_even`, `le_ramsey_odd`, `le_ramsey_of_not_arrow` | The colouring of K_N, N ≤ 2t₁ − 2, that is red inside two parts and blue between them has no monochromatic S_{2p}(n, m) (t₁ = p + n) or S_{2p+1}(n, m) (t₁ = p + n + m); so r(S) ≥ 2t₁ − 1. |
| Theorem 23.4 (the trees) | `connected_S`, `card_edgeSet_S`, `isTree_S`, `degree_le` | S_c(n, m) is a tree, and its degrees are at most n + 1 when m ≤ n and c ≥ 2. |
| Theorem 23.4 (monotonicity) | `isContained_widen`, `ramsey_le_of_isContained`, `Arrow.of_isContained` | S_c(n, m) ⊆ S_c(n, m′) for m ≤ m′, so r(S_c(n, m)) ≤ r(S_c(n, m′)). |
| Theorem 23.4 (i), n ≥ 3p − 4 | `even_of_KKKV` | From the theorem of Karamchedu, Karamchedu, Klawe and Vindas-Meléndez for m ≥ p − 2, the even identity holds for n ≥ 3p − 4 and every m. |
| Theorem 23.4 (i), (ii), long links | `even_of_MPY`, `odd_of_MPY`, `even_cases` | From the theorem of Montgomery, Pavez-Signé and Yan, both identities hold when n + 1 ≤ γ\|S\|; `even_cases` combines the three cases of (i). |

### Goldbach numbers in short intervals and families of number fields

Corollary 47.30 of the paper: under the Riemann hypothesis, every interval
(x, x + 197 log² x] with x ≥ 2 contains an even integer that is a sum of two odd primes.
The analytic input is Selberg's integral in the explicit form of Chirre and Hagen
(Lemma 47.31); below 4 · 10¹⁸ the corollary follows from the verification of Goldbach's
conjecture by Oliveira e Silva, Herzog and Pardi. Theorem 40.6 is the generalized
Brauer–Siegel theorem for all number fields, from the zero-free region of Theorem 40.2, and
Theorem 41.14 gives the basic inequality of Tsfasman and Vlăduţ and its consequences for
families of totally real and CM fields. The analytic inputs are not formalized; the finite
steps are checked in the namespace `ReadableRH.GoldbachFamilies`, in
[`ReadableRH/GoldbachFamilies.lean`](ReadableRH/GoldbachFamilies.lean). There
`g x u = u² (1 − u/x)` is the weight of the proof of Corollary 47.30.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Corollary 47.30 (the grid) | `pair_sum`, `grid_bounds` | If p lies in G_k = (x/2 + kh/2, x/2 + (k+1)h/2] and q in G_{−k}, then x < p + q ≤ x + h; the grid indices with \|k\| ≤ K stay inside [ax, (1 − a)x]. |
| Corollary 47.30 (the weight) | `g_mirror_identity`, `g_mirror`, `g_mono`, `g_integral` | g(x − u) ≥ g(u) and g is increasing on [0, x/2], and ∫₀^{x/2} g = 5x³/192. |
| Corollary 47.30 (the constants) | `log_two_e18_lt`, `h_lt`, `small_h`, `final_ineq` | log(2 · 10¹⁸) < 42.15; 197 log² x < 2 · 10⁻¹³ x for x ≥ 2 · 10¹⁸; 197 log² 2 > 94; and the final contradiction 2.5571(1 + δ) < 98.5(5/192 − 8a³/3) for δ < a = 10⁻¹³. |
| Theorem 40.6 (Minkowski's bound) | `minkowski_step` | n/5 ≤ n(1 + ½ log(π/4)) − 1 − ½ log n for every integer n ≥ 2, the arithmetic step of g(K) ≥ n/5. |
| Theorem 41.14 (ii) | `lp_bound`, `lp_bound_real`, `constants_cmp` | If Aφ_R + Bφ_C ≤ 1, then φ_R log 2 + φ_C log 2π ≤ (log 2π)/B, and φ_R log 2 ≤ (log 2)/A when φ_C = 0; here log 2 · B < log 2π · A for A = log √(8π) + π/4 + γ/2 and B = log 8π + γ. |

### The reach of the method over an arbitrary number field

Section 42 of the paper finds where the method of Parts I and III stops. Theorem 42.9: ζ_K(s)^a is a
product of powers of Dirichlet L-functions only when K is abelian. Proposition 42.10: if
ρ ≅ ρ ⊗ κ, where κ is the quadratic character of an imaginary quadratic field K, then the
character of ρ vanishes off Gal(M/K); for a ring class character ψ of order at least 3,
Ind ψ is irreducible and isomorphic to its twist by κ, and ρ_ψ(c) is not scalar. Artin
L-functions, the Chebotarev density theorem, the passage from ⟨χ, χ⟩ = 1 to irreducibility
and the passage from equal characters to isomorphic representations are not formalized. The
group theory is checked in the namespace `ReadableRH.TwoGroupsAndReach`, in
[`ReadableRH/TwoGroupsAndReach.lean`](ReadableRH/TwoGroupsAndReach.lean). There `ind A ψ` is
Frobenius' formula |A|⁻¹ Σ_x ψ̇(x g x⁻¹) for the character of Ind_A^G ψ (ψ̇ is ψ extended by
zero), `permChar H g` is the number of cosets xH fixed by g, and κ : G → {±1} is a
homomorphism with kernel A.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Theorem 42.9 (permutation character) | `ind_one_eq_permChar`, `permChar_eq_index_iff`, `le_normalCore_of_permChar_eq` | The value of Ind_H^G 1 at g is the number of cosets xH fixed by g. It equals [G : H] exactly when g lies in the normal core ⋂ xHx⁻¹ of H, so a subgroup on which the permutation character is constant lies in the core. |
| Theorem 42.9, (i) ⇒ (ii) | `commutator_le_normalCore`, `commutator_le_of_eq_sum` | If a · Ind_H^G 1 = Σ_j n_j χ_j with a ≠ 0, integers n_j and one-dimensional characters χ_j with values in a field of characteristic 0, then [G, G] lies in the core of H, and so in H. |
| Proposition 42.10 (i) | `eq_zero_of_mul_sign_eq`, `sum_mul_star_eq_zero` | A function χ with χκ = χ vanishes off A, so Σ_g f(g) χ(g)* = 0 for every f supported on G ∖ A. |
| Proposition 42.10 (ii) (twist by κ) | `ind_eq_zero_of_not_mem`, `ind_mul_sign` | The character of a representation induced from a normal subgroup A vanishes off A, so Ind ψ · κ = Ind ψ. |
| Proposition 42.10 (ii) (irreducibility) | `ind_apply_of_mem`, `norm_ind_eq_one`, `conjChar_eq_inv`, `inv_ne_self_of_three_le_orderOf`, `norm_ind_eq_one_of_inversion` | For A of index 2 and c ∉ A, the restriction of Ind ψ to A is ψ + ψ^c, and ⟨Ind ψ, Ind ψ⟩ = 1 when ψ^c ≠ ψ. If c acts on A by inversion, then ψ^c = ψ⁻¹, which differs from ψ when ψ has order at least 3. |
| Proposition 42.10 (ii) (ρ_ψ(c) is not scalar) | `swap_matrix_props` | The matrix [[0, 1], [1, 0]] squares to 1, has the eigenvalues 1 and −1, and is not scalar. |

### Bhattacharjee's residual factor and the discriminant −23

Theorem 41.36 of the paper (Bhattacharjee's residual factor) writes ζ_K = ζ_{K₀} R_K with K₀ the largest totally
real or CM subfield of K and R_K = ∏ L(s, ρ)^{dim ρ^H} over the irreducible ρ of G = Gal(L/ℚ) on which complex
conjugation c is not scalar; every zero of ζ_K off the critical line is a zero of R_K. Its finite group-theoretic
form in the two examples given after the theorem is checked in the namespace `ReadableRH.ResidualFactor`, in
[`ReadableRH/ResidualFactor.lean`](ReadableRH/ResidualFactor.lean), with explicit permutations of `Fin 3`: for
ℚ(∛2), G = S₃, c a transposition and H of order two; for ℚ(∛2, i), G = S₃ × C₂ with c = (τ, −1) and H = ⟨(τ, 1)⟩.
The identification of these groups with the Galois groups and of ζ_K with L(s, Ind_H^G 1), and Proposition Q.2
(D, generated by the elements g c g⁻¹ c, is normal and cuts out the largest totally real or CM subfield), are not
formalized. Remark 42.20, Proposition 42.21 and Subsection 42.10 study the first field outside
the totally real and CM fields, the Hilbert class field of ℚ(√−23); their finite inputs are checked in the
namespace `ReadableRH.Shuttle23`, in [`ReadableRH/Shuttle23.lean`](ReadableRH/Shuttle23.lean). The positivity
L(σ, ψ) > 0 on (0, 1] (Proposition 42.21) and the 787 zeros of L(s, ψ) with 0 < Im s ≤ 500 on the critical line
(Theorem 42.24), extended to the 11534 zeros with 0 < Im s ≤ 5000 (Theorem 42.33), are certificates in interval
arithmetic in the paper; they are new mathematics, proved in the paper, and not formalized in Lean. Beyond that
height the Riemann hypothesis for L(s, ψ), a Hecke L-function of ℚ(√−23), is a case of the extended Riemann
hypothesis in [`grand/`](grand/README.md) (Corollary 43.5 of the paper).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Theorem 41.36, Deep Bhattacharjee's residual factor for ℚ(∛2) | `orthonormal`, `multiplicities_S3`, `multiplicities_any_transposition`, `scalar_S3` | The characters 1, sgn and ρ (fixed points minus one) of S₃ are orthonormal; with H generated by a transposition, Σ_{h∈H} χ(h) = 2 dim χ^H gives the multiplicities 1, 0, 1 of 1, sgn, ρ in Ind_H^G 1; c is scalar on 1 and sgn and not on ρ (χ_ρ(c) = 0, χ_ρ(1) = 2), so R_K = L(s, ρ). |
| Theorem 41.36, the subgroup D for ℚ(∛2) | `commutators_S3`, `D_S3`, `HD_S3` | The elements g c g⁻¹ c are exactly the even permutations, the subgroup they generate is A₃, and H A₃ = S₃, so K₀ = ℚ. |
| Theorem 41.36, Deep Bhattacharjee's residual factor for ℚ(∛2, i) | `multiplicities_S3C2`, `scalar_S3C2` | In S₃ × C₂ the constituents of Ind_H^G 1 are 1, χ₋₄, ρ and ρ ⊗ χ₋₄, each once, of degrees 1 + 1 + 2 + 2 = 6; c is not scalar exactly on ρ and ρ ⊗ χ₋₄, so R_K = L(s, ρ) L(s, ρ ⊗ χ₋₄), each with multiplicity one. |
| Theorem 41.36, the subgroup D for ℚ(∛2, i) | `commutators_S3C2`, `HD_S3C2` | The elements g c g⁻¹ c are exactly the pairs (d, 1) with d even, so D = A₃ × 1, and H D = S₃ × 1, of index two: K₀ = ℚ(i). |
| Deep Bhattacharjee's shuttle (Remark 42.20), the class group of ℚ(√−23) | `disc_m23`, `class_number_three` | x³ − x − 1 has discriminant −23, and the reduced forms of discriminant −23 are x² + xy + 6y² and 2x² ± xy + 3y², so the class number is 3. |
| Remark 42.20 and Proposition 42.21 (the Euler factors) | `splitting_dictionary`, `ramified_23`, `nroots_small`, `bp_small` | For every prime p < 150, p ≠ 23, x³ − x − 1 has 0, 1 or 3 roots modulo p, three exactly when p is represented by x² + xy + 6y²; 23 is ramified, x³ − x − 1 ≡ (x − 3)(x − 10)²; b_p = #roots − 1 for p ≤ 13, and 59 splits completely. |
| Proposition 42.23 (iii) (the coefficients of η(z)η(23z)) and Sturm's bound | `eta_first`, `sturm_bound` | The coefficients 1, −1, −1, 0, 0, 1, 0, 1, 0, 0, 0, 0, −1 of q ∏ (1 − qⁿ)(1 − q²³ⁿ) up to q¹³, in agreement with b_n; [SL₂(ℤ) : Γ₀(23)]/12 = 2. |
| Proposition 42.23 (ii) (Rankin–Selberg) | `rankin_selberg`, `rho_c_not_scalar` | ρ ⊗ ρ̄ = 1 ⊕ sgn ⊕ ρ on the characters of S₃, and ρ(c) is not scalar. |
| Proposition 42.21 and Theorems 42.24, 42.33 (no real zero; the zeros up to height 5000) | — | new mathematics, proved in the paper (interval-arithmetic certificates); not formalized in Lean |

### Consequences of the zero-free half-plane

Each theorem below takes the zero-free half-plane Re s > 1/2 for all Dirichlet
L-functions (`LiouvilleEnergyRH.HypothesisH`) as an explicit argument. The half-plane itself
is proved in [`grand/`](grand/README.md) (`GaloisGRH.LFunction_ne_zero_of_half_lt_re`); the
two Lake projects are built separately, so the theorems here keep it as an argument.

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

The formalization for *Proof of the Grand Riemann Hypothesis* is a third project, also on Lean 4.34.1:

```
cd grand
lake exe cache get
lake build GaloisGRH
lake env lean Check/Axioms.lean
lake env lean Check/AxiomsCons.lean
lake env lean Check/AxiomsW2.lean
```

It builds 10,007 jobs with no errors; the axiom report is in
[`grand/axioms.txt`](grand/axioms.txt).

### Independent build

On 2 December 2026 the main project was built from a clean clone on a second
machine, first at `34cb505` (8863 jobs) and then at `a25d9ac` (8865 jobs), both
with 0 errors. On the same machine,
Sernau's formal proof of the Riemann hypothesis and of the generalized Riemann
hypothesis for Dirichlet L-functions, `lsernau/grh-lean`, was also built (9843
jobs, 0 errors). Every theorem in both axiom reports depends only on `propext`,
`Classical.choice` and `Quot.sound`, or on fewer. The record, the logs and both
axiom reports are in [`verify/`](verify/README.md).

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
  NumberFields.lean     Liu's constant, exponents, threshold and counting steps of Part IV,
                        matrix counts in GL₂(𝔽_p)
  TotallyRealCM.lean    complex conjugation, characters and the test function of Section 41
  CMDegreeBound.lean    single terms, combination step and final arithmetic of Theorem 41.17
  CMClassNumber.lean    discriminant bounds, counts and the centre of S₃ (Remark 41.23)
  BrumerStarkTwo.lean   finite steps of Theorem S.17 (Brumer–Stark at the prime 2, step (2))
  CocycleCriterion.lean cocycles, the augmentation ideal and coinflation (Proposition S.13,
                        Lemmas S.14, S.15: the cocycle criterion (1)(d))
  TwoGroupsAndReach.lean
                        cyclic 2-groups and odd characters (Lemma S.22, Corollary S.23);
                        induced and permutation characters (Theorem 42.9, Proposition 42.10)
  DoubleStarRamsey.lean Ramsey numbers of linked double stars (Subsection 23.2)
  ResidualFactor.lean   Bhattacharjee's residual factor for ℚ(∛2) and ℚ(∛2, i) (Theorem 41.36)
  Shuttle23.lean        the discriminant −23: class number, splitting, η(z)η(23z) (Remark 42.20,
                        Propositions 42.21, 42.23)
  GoldbachFamilies.lean Goldbach numbers in short intervals (Corollary 47.30); families of
                        number fields (Theorems 40.6, 41.14)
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
grand/                  separate Lake project (Lean 4.34.1): the Grand Riemann hypothesis over finite Galois groups
  OAI/, ComparatorChallenges/
                        OpenAI's formal proof of the extended Riemann hypothesis
  GaloisGRH/            consequences: zero-free half-planes, no Siegel zero, weight two
  Check/                #print axioms and the comparison of challenge and solution
```

## Credits and licence

`ReadableRH/Window/` and `ReadableRH/Host/` are taken from L. Alpöge's Lean
project, with only the import lines changed. See [`NOTICE`](NOTICE) for these
and the other third-party files. Our own Lean files are under the MIT licence
([`LICENSE`](LICENSE)). The Vinogradov files and OpenAI's library in
`corollaries/OAI/` are under Apache 2.0
([`corollaries/LICENSE-APACHE`](corollaries/LICENSE-APACHE)), and so is
OpenAI's library in `grand/OAI/` and `grand/ComparatorChallenges/`
([`grand/LICENSE-APACHE`](grand/LICENSE-APACHE)).

## anaxia and eBLLM

[anaxia](https://github.com/anaxia-research/anaxia), the construction engine of the
[eBLLM](https://github.com/anaxia-research/eBLLM) project, was written by Deep Bhattacharjee.
It stores each construction as a route with its input, its output, the obligations that must
be discharged and a test that makes the route fail when an obligation is skipped, and it
certifies finite statements in exact rational arithmetic. The engine proposes routes and tests
them; every theorem in this repository is checked by the Lean kernel.
