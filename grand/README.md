# Proof of the Grand Riemann Hypothesis: Lean formalization

This directory is a separate Lake project (Lean v4.34.1, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`). It holds Lean 4 files only. Every
theorem listed below builds with no `sorry` and depends only on the three
standard axioms `propext`, `Classical.choice` and `Quot.sound` (see
[`axioms.txt`](axioms.txt)).

## The cited theorem

[`OAI/`](OAI) and [`ComparatorChallenges/`](ComparatorChallenges) are the Lean
library of OpenAI's preprint *The extended Riemann hypothesis for Dedekind zeta
functions* (release of 12 December 2026), copied unchanged from directory
`lean/` of https://github.com/openai/math at commit `0a7d702`, restricted to
the import closure of the solution (1,083 files). They are under the Apache
License 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)). The comparator challenge
statements and the solution declarations were compared in one environment and
are identical.

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` | Every nontrivial zero of ζ has real part 1/2. |
| Generalized Riemann hypothesis | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` | The same for every Dirichlet L-function. |
| Extended Riemann hypothesis | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` | The same for the Dedekind zeta function of every number field. |
| Hecke L-functions | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction` | Every finite-order Hecke L-function has its zeros in the strip on the line. |
| Artin L-functions | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` | Every Artin L-function has no zero and no pole in the strip off the line. |

## Consequences proved here

Files [`GaloisGRH/Consequences.lean`](GaloisGRH/Consequences.lean),
[`GaloisGRH/WeightTwo.lean`](GaloisGRH/WeightTwo.lean),
[`GaloisGRH/Windows.lean`](GaloisGRH/Windows.lean),
[`GaloisGRH/WeightTwoWindows.lean`](GaloisGRH/WeightTwoWindows.lean),
[`GaloisGRH/FirstWindow.lean`](GaloisGRH/FirstWindow.lean),
[`GaloisGRH/StampFunction.lean`](GaloisGRH/StampFunction.lean),
[`GaloisGRH/GlobalCertificate.lean`](GaloisGRH/GlobalCertificate.lean),
[`GaloisGRH/BoundTube.lean`](GaloisGRH/BoundTube.lean),
[`GaloisGRH/HilbertPolyaCoverage.lean`](GaloisGRH/HilbertPolyaCoverage.lean),
[`GaloisGRH/TubeEquivalences.lean`](GaloisGRH/TubeEquivalences.lean),
[`GaloisGRH/ZetaValues.lean`](GaloisGRH/ZetaValues.lean),
[`GaloisGRH/GroundState.lean`](GaloisGRH/GroundState.lean),
[`GaloisGRH/SealedRegion.lean`](GaloisGRH/SealedRegion.lean),
[`GaloisGRH/WindowFive.lean`](GaloisGRH/WindowFive.lean),
[`GaloisGRH/HigherTube.lean`](GaloisGRH/HigherTube.lean) and
[`GaloisGRH/ERHModel.lean`](GaloisGRH/ERHModel.lean), namespace `GaloisGRH`.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Zero-free half-plane for ζ | `riemannZeta_ne_zero_of_half_lt_re` | ζ(s) ≠ 0 for re s > 1/2. |
| Zero-free half-plane for Dirichlet L-functions | `LFunction_ne_zero_of_half_lt_re_of_primitive`, `LFunction_ne_zero_of_half_lt_re` | L(s, χ) ≠ 0 for re s > 1/2, for primitive and for all χ. |
| Zeros on the line | `LFunction_zero_re_eq_half` | Every zero of L(s, χ) with 0 < re s < 1 has re s = 1/2. |
| Dedekind zeta functions | `dedekindZeta_ne_zero` | No zero with 1/2 < re s < 1, for every number field. |
| Hecke L-functions | `heckeLFunction_zero_free` | No zero with 1/2 < re s < 1, after omitting finitely many Euler factors. |
| Artin L-functions | `artinLFunction_regular` | No zero and no pole with 1/2 < re s < 1, after omitting finitely many Euler factors. |
| No Siegel zero | `no_siegel_zero` | No Dirichlet L-function vanishes at a real point of (1/2, 1). |
| The cancellation matrix of ζ (Appendix G) | `cosh_half_sub` | cosh((x − y)/2) = cosh(x/2) cosh(y/2) − sinh(x/2) sinh(y/2). |
| Abelian Galois groups act regularly | `card_eq_of_comm_of_transitive`, `card_gal_eq_natDegree_of_comm` | A faithful transitive action of a group whose elements commute has trivial stabilizers; an irreducible polynomial over ℚ with abelian Galois group has a Galois group of order equal to its degree. |
| The window of the prime 2 (Proposition 23.1) | `window_log_three` | The only integer n ≥ 2 with log n < log 3 is n = 2. |
| Hasse's bound at 2 (Proposition 23.1) | `abs_le_two_of_sq_le_eight` | An integer a with a² ≤ 8 has \|a\| ≤ 2. |
| The wall potential (Proposition 23.1) | `wall_potential_at_shift`, `log_six_sub_log_two` | −log(1 − e^{−(log 3 − log 2)}) − log(1 − e^{−log 2}) = log 6, and log 6 − log 2 = log 3. |
| The overlap term (Proposition 23.1) | `two_mul_abs_le_sq_add_sq` | 2\|xy\| ≤ x² + y². |
| The window of the primes 2 and 3 (Proposition 23.1) | `window_log_four`, `abs_le_three_of_sq_le_twelve` | The integers n ≥ 2 with log n < log 4 are 2 and 3; an integer a with a² ≤ 12 has \|a\| ≤ 3 (Hasse's bound at 3). |
| The first window in every weight (Proposition 23.5) | `one_sub_exp_neg_sub_mul_pos` | 1 − e^{−u} − u e^{−u} > 0 for u > 0, so the constant of the first window increases with the weight. |
| The first window for every character (Proposition 23.5) | `dirichlet_even_mod_one`, `dirichlet_even_mod_two`, `neg_one_pow_odd_ne_one`, `no_odd_weight_mod_le_two` | Every Dirichlet character of modulus 1 or 2 is even, so a newform of odd weight, whose character satisfies χ(−1) = (−1)^k, has level at least 3. |
| Bhattacharjee's stamp function (Proposition 23.6, Section 24) | `stamp_antitone`, `antitone_neg_of_neg`, `no_uniform_positive_stamp`, `add_sq_le_two_mul` | The infimum over nested windows is non-increasing in the length; a non-increasing function negative at one length stays negative beyond it; a function tending to 0 has no positive constant below it; (a + b)² ≤ 2a² + 2b². |
| Bhattacharjee's global certificate (Section 25) | `margin_of_pointwise`, `mass_at_real_ordinate`, `norm_sq_le_one_add_sq`, `margins_eventually_small`, `small_of_tendsto_zero` | A pointwise margin passes to every nonnegative average (Lemma 25.2(b)); at a real ordinate the mass is w·w̄ = \|w\|²; \|1/2 + iγ\|² ≤ 1 + γ²; margins below a non-increasing stamp that falls below every positive number are eventually below every positive number (Theorem 25.4(iv)). |
| Weight two in the windows (Corollary 25.8) | `certificate_shrink`, `cosSum_disjSum`, `freqAtLeast_mono`, `le_log_of_exp_le`, `wall_series`, `abs_inv_sqrt_two_lt_one`, `one_lt_sqrt_two'` | A window certificate of length log 4 gives one of every shorter length with the same margin, the prime terms between e^L and 4 moving into the certificate with frequencies log n ≥ L; Σ_{m≥0} 2^{−(m+1)/2}/(m+1) = −log(1 − 2^{−1/2}). |
| Bhattacharjee's bound tube (Definition 25.9, Corollary 25.10) | `sealed_of_le`, `sealed_eq_Ioi_of_unbounded`, `Ioc_subset_sealed`, `sealed_eq_Ioi_of_nonneg`, `fibre_eq_iInter`, `fibre_of_le`, `boundTube_slice`, `boundTube_eq_univ_iff`, `weil_sum_nonneg` | The sealed set of a non-increasing stamp is an interval with left end 0, and so is every fibre (an intersection of sealed sets); a sealed set that reaches every length is the whole half-line; a stamp ≥ c ≥ 0 at L₀ seals (0, L₀]; the slice of the tube over weight k is the fibre of weight k, and the tube is all of ℕ × (0, ∞) exactly when every fibre is the whole half-line; at real ordinates the explicit formula is a sum of nonnegative masses. |
| The Hilbert–Pólya coverage (Proposition 25.11) | `eigenvalue_im_eq_zero`, `re_half_add_ordinate`, `eq_half_add_of_re`, `diagOp_isSymmetric`, `diagOp_single` | Every eigenvalue of a symmetric operator is real; a real ordinate γ gives the zero 1/2 + iγ on the critical line, and a zero with real part 1/2 is 1/2 + i·Im ρ; a diagonal operator with real entries is symmetric, with the standard basis as eigenvectors. |
| The tube equivalences (Section 26, Theorem 26.8) | `sealedSet_eq_Ioi_iff`, `sealedSet_eq_Ioi_iff_not_bddAbove`, `stamp_neg_beyond`, `limit_le_stamp`, `stamp_nonneg_iff_limit_eq_zero`, `exists_nonneg_stamp_iff`, `fibre_eq_Ioi_iff`, `fibre_eq_Ioi_iff_forall`, `tube_equivalences`, `explicit_term_real` | For a stamp non-increasing on (0, ∞): the sealed set is the half-line exactly when the stamp is nonnegative, exactly when the Cantor length is infinite, exactly when the Cantor limit is 0 (given a limit ≤ 0), exactly when a nonnegative stamp exists; past a negative value it stays negative; a fibre is the half-line exactly when every member's sealed set is; with Weil's criterion each of these is the Riemann hypothesis, and a fibre is full exactly when the hypothesis holds for every member; at a real ordinate a term of the explicit formula is \|w\|². |
| Decimal periods (Remark 30.2) and values of ζ | `ZetaValues.zeta_two`, `ZetaValues.zeta_zero`, `ZetaValues.zeta_trivial_zero`, `ZetaValues.orderOf_ten`, `ZetaValues.fullPeriod_primes`, `ZetaValues.not_fullPeriod_primes` | ζ(2) = π²/6, ζ(0) = −1/2, ζ(−2(n+1)) = 0; 10 has order p − 1 modulo p exactly for the primes 7, 17, 19, 23, 29, 47, 59, 61, 97 among the primes below 100 other than 2 and 5. |
| The ground-state bound (Proposition 23.2, Corollary 23.3) | `GroundState.ground_state_identity`, `GroundState.ground_state_identity'`, `GroundState.ground_state_lower`, `GroundState.prime_term_bound`, `GroundState.abs_mul_kernel_le_one`, `GroundState.lipschitz_kernel_le`, `GroundState.wall_term_nonneg`, `GroundState.exchange`, `GroundState.discrete_ground_state`, `GroundState.form_nonneg_of_weight` | With f = hg, (f(x) − f(y))² = h(x)h(y)(g(x) − g(y))² + (h(x) − h(y))(f(x)²/h(x) − f(y)²/h(y)), so for positive h the square is at least the second term; 2\|f(x)f(y)\| ≤ f(x)²h(y)/h(x) + f(y)²h(x)/h(y); \|u\|(e^{\|u\|} − 1)^{−1} ≤ 1, so a Lipschitz h makes the second term integrable against the kernel; −log(1 − e^{−t}) ≥ 0 for t > 0, so the wall potential is nonnegative; for a symmetric kernel the exchange of the two variables gives Σᵢ Σⱼ (hᵢ − hⱼ)(aᵢ − aⱼ)wᵢⱼ = 2 Σᵢ aᵢ Σⱼ (hᵢ − hⱼ)wᵢⱼ, and with it the discrete ground-state bound ½ Σᵢ Σⱼ (fᵢ − fⱼ)²wᵢⱼ ≥ Σᵢ fᵢ² (Σⱼ (hᵢ − hⱼ)wᵢⱼ)/hᵢ; a nonnegative weight gives ∫ f²W ≥ 0. |
| Bhattacharjee's sealed region (Theorem 26.10, Corollary 26.11) | `SealedRegion.margin_lower`, `SealedRegion.ceiling_length`, `SealedRegion.sealed_up_to`, `SealedRegion.sealed_interval`, `SealedRegion.finite_conductor`, `SealedRegion.length_tendsto` | With a nonnegative wall term and a non-decreasing prime sum A, the margin is at least −A(a) − A(2a⁻); L = 2 log(c/8.32) gives 8.32 e^{L/2} = c, so a stamp bounded below by c − 8.32 e^{L/2} is nonnegative on (0, 2 log(c/8.32)]; a non-increasing stamp nonnegative at L is nonnegative below L; if g(k) → ∞, only finitely many pairs (k, N) with N ≥ 1 have log N + g(k) ≤ X; the guaranteed length 2 log((u_k − C)/8.32) tends to infinity with u_k. |
| The windows of length log 5 and log 7 for elliptic curves (Lemma 26.14, Proposition 26.15) | `WindowFive.window_log_five`, `WindowFive.window_log_seven`, `WindowFive.vonMangoldt_six`, `WindowFive.power_sum_recurrence`, `WindowFive.frobenius_square`, `WindowFive.abs_le_four_of_sq_le_twenty`, `WindowFive.window_five_data_card`, `WindowFive.window_seven_data_card`, `WindowFive.certificate`, `WindowFive.certificate_mono` | The integers n ≥ 2 with log n < log 5 are 2, 3, 4, and those with log n < log 7 are 2, …, 6, with Λ(6) = 0; the Frobenius power sums satisfy s_{ν+2} = a s_{ν+1} − p s_ν, so α² + β² = a² − 2p; a² ≤ 20 gives \|a\| ≤ 4; the window data take at most 56 values at log 5 and at most 504 at log 7; if F̂ ≥ 0, ∫ F̂ q = 0 and H + q ≥ t, then ∫ F̂ H ≥ t ∫ F̂; a certificate at conductor N serves every conductor N′ ≥ N. |
| Bhattacharjee's higher tube for GL(n) (Appendix G: Theorem G.1, Corollaries G.2, G.4 and G.6, Definition G.3, Theorem G.5) | `HigherTube.one_div_one_sub_delta`, `HigherTube.one_sub_delta`, `HigherTube.delta_pos_lt_one`, `HigherTube.partial_summation_factor`, `HigherTube.prime_constant`, `HigherTube.re_inv_le`, `HigherTube.inv_le_of_half_delta`, `HigherTube.archimedean_sum`, `HigherTube.sealed_length`, `HigherTube.sealed_of_conductor`, `HigherTube.sealed_length_tendsto`, `HigherTube.higherTube_slice`, `HigherTube.higherTube_eq_iff`, `HigherTube.higherTube_eq_iff_forall`, `HigherTube.gln_equivalences`, `HigherTube.cantor_limit_neg` | With δ_n = 1/(n² + 1): 1/(1 − δ_n) = (n² + 1)/n², 1 − δ_n = n²/(n² + 1) and 0 < δ_n < 1; 1 + δ/(1 − δ) = 1/(1 − δ) (partial summation); 2n · 1.03883 (n² + 1)/n² < 2.08 (n + 1/n); Re 1/(a + it) ≤ 1/a, and a real part at least δ_n/2 costs at most 2(n² + 1), so n archimedean terms add up to at least −c_n; if X = log N − c_n > 0 and L < (n² + 1)/n² · log(X/D), then X − D e^{(1−δ_n)L} > 0, and this sealed length tends to infinity with X; the higher tube is the whole of ι × (0, ∞) exactly when every sealed set is the half-line, and, given Weil's criterion, exactly when the Riemann hypothesis holds for every member; for one π the Riemann hypothesis, a full sealed set and a zero Cantor limit are equivalent, and a negative stamp makes the Cantor limit negative. |
| The model inequalities and the deduction of the extended Riemann hypothesis (Proposition H.1, Theorem H.7) | `ERHModel.superFactorial_dvd`, `ERHModel.superFactorial_le_abs_det`, `ERHModel.pow_div_dvd_factorial`, `ERHModel.sum_card_Ioi`, `ERHModel.abs_det_le`, `ERHModel.log_superFactorial_le`, `ERHModel.bounds_incompatible` | 1! 2! ⋯ M! divides the Vandermonde determinant of any integers y₀, …, y_M and is at most its absolute value when they are distinct; p^⌊j/p⌋ divides j!; there are M(M − 1)/2 pairs i < j; for yᵢ in [0, H] the determinant is at most H^{M(M−1)/2}, so log(1! ⋯ M!) ≤ C(M + 1, 2) log H; an excess at most ε(A) → 0 and at least c₀A − δ(A)A with δ(A) → 0, c₀ > 0, cannot exist for all large A. |
| The finite residual strip and the final theorem (Theorem I.1(v), Corollary I.2, Theorem I.3) | `ResidualStrip.sealed_of_conductor`, `ResidualStrip.residual_subset`, `ResidualStrip.residual_finite`, `ResidualStrip.residual_empty_of_le`, `ResidualStrip.residual_mono`, `ResidualStrip.lt_of_mem_residual`, `ResidualStrip.sealed_below_blowup`, `ResidualStrip.blowup_tendsto`, `ResidualStrip.residual_empty_iff`, `ResidualStrip.closure_equivalence`, `ResidualStrip.closure_theorem`, `ResidualStrip.residual_subset_exceptional`, `ResidualStrip.s_eight_good`, `ResidualStrip.s_nine_good`, `ResidualStrip.dataAtTwo_card`, `ResidualStrip.dataAtThree_card`, `ResidualStrip.window_nine_data_card`, `ResidualStrip.window_ten_data_card` | If S(L) ≥ log N − C − 8.32 e^{L/2} and log N > C + 8.32 e^{L/2}, the window of length L is sealed; so every curve in the residual set at length L has log N ≤ C + 8.32 e^{L/2}, and when only finitely many curves have conductor below each bound (Shafarevich) the residual set is finite at every length; it is empty up to any length at which every stamp is nonnegative (log 8 in the paper) and grows with the length when the stamps are non-increasing; a curve lies in it only beyond the length 2 log((log N − C)/8.32), which tends to infinity with N; the residual set is empty at every length exactly when every sealed set is the half-line, so, with the tube equivalence, the Riemann hypothesis for every curve is equivalent to an empty residual set at every length; the closure theorem gathers these five statements. Up to log 10 the residual set lies in any set outside which every window up to log 10 is sealed (the isogeny classes 11a, 14a, 15a, 17a in the paper, Proposition 26.17), and the window data at log 9 and log 10 take at most 5544 and 7920 values (Lemma 26.14(iv)). |
| Bhattacharjee's seam and the prime fluid (Lemma I.7, Theorem I.8, Proposition I.9, Table 27) | `Seam.cole_hopf`, `Seam.root_normalisation`, `Seam.conj_of_real_multiple`, `Seam.zeroPoint_spec`, `Seam.zero_point_real_iff`, `Seam.zero_point_strip`, `Seam.strip_zero_iff`, `Seam.strip_closes_at_half`, `Seam.strip_width_one`, `Seam.seam_theorem`, `Seam.pair_term`, `Seam.pair_law`, `Seam.collision_time`, `Seam.table_first_meetings` | If φ solves the heat equation ∂_τφ = ∂_z²φ and does not vanish, v = −2∂_zφ/φ solves the viscous Burgers equation v_τ + v v_z = v_zz (z complex); the gamma-factor normalisation conj(α_E) w_E = α_E for (1, 1) and (i, −1); the zero β + iγ of L(s, E) sits at z = 2γ − i(2β − 1), which is real iff β = 1/2 and has |Im z| ≤ 1 in the critical strip; de Bruijn's strip of half-width (max(Δ² − 2t, 0))^{1/2} is the real line exactly from t = Δ²/2 on, so from t = 1/2 for Δ = 1; if the blurs at which all zeros are real form [Λ, ∞), contain 1/2, and Λ ≥ 0 (Dobner), then 0 ≤ Λ ≤ 1/2, RH ↔ Λ = 0 (and the torus and Cantor-limit forms), and the first blow-up time inf{τ : some pole is not real} equals −Λ; the pair law: for real poles outside [a, b], 2δ·dδ/dτ = −8 + 4δ² Σ 1/((b − q)(a − q)) ≥ −8, so a collision takes fluid time at least δ²/8; the five first meetings of Table 27 satisfy |t_c| ≥ δ²/8. |
| The proofs over finite Galois groups and for elliptic curves (Theorem J.2, Lemma K.4, Theorem K.6, Corollary K.7) | `Seam.galois_junction`, `Seam.kkl_threshold`, `Seam.strict_strip_bound`, `Seam.strict_bound`, `Seam.blowup_time_window` | A de Bruijn–Newman constant with Λ ≤ 0 and Λ ≥ 0 is 0; the blur λ of Ki, Kim and Lee is t/4, so their threshold 1/8 is t = 1/2; if the zeros at blur t₁ lie in |Im z| ≤ Δ₀ with Δ₀² = 1 − 2t₁ and after a further blur λ in |Im z| ≤ Δ with Δ² < Δ₀² − 2λ, then t₁ + λ + Δ²/2 < 1/2; in particular Λ ≤ 3/8 + Δ²/2 with Δ² < 1/4 gives Λ < 1/2, and the first blow-up time −Λ lies in (−1/2, 0]. |

## Building

```
cd grand
lake exe cache get
lake build GaloisGRH
for f in Check/Axioms*.lean; do lake env lean $f; done
```

The library builds with no errors. The fourteen `Check/Axioms*.lean` files print
the axioms of every theorem above; the output is in [`axioms.txt`](axioms.txt).
[`Check/Compare.lean`](Check/Compare.lean) compares the comparator challenge
statements with the solution declarations.
