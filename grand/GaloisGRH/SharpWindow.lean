import Mathlib

/-!
# The window sharpened (Subsection K.6)

The algebraic steps of Lemmas K.22, K.23 and Theorem K.24 of the paper
"Proof of the Grand Riemann Hypothesis": the window of the prime fluid with the convexity
bound in the critical strip and the heat flow of the Dirichlet polynomial carried exactly. The
analytic inputs (Stirling's formula with the remainder bound of DLMF §5.11(ii), the
Phragmén–Lindelöf theorem of Rademacher, Gaussian integrals) enter only through the identities
and inequalities proved here.

* `gamma_ratio_middle`: `(x - 1/2)(xδ + δ²/2) - δx² ≤ 0` for `x ≥ 1`, `0 ≤ δ ≤ 1` (Lemma K.22).
* `half_log_le`: `½ log(1 + (2xδ + δ²)/m) ≤ (xδ + δ²/2)/m` (Lemma K.22).
* `arg_integrand_mono`: `x²/(x²+u²) ≤ r²/(r²+u²)` for `0 < x ≤ r` (Lemma K.22).
* `convex_exponent`: `(1 + 2ε)(b - σ)/(b - a) = b - σ` for `a = ½ - ε`, `b = 3/2 + ε` (Lemma K.23).
* `convex_constant`: `(b - σ)/(3 + 6ε) ≤ 1/6` for `σ ≥ 1` (Theorem K.24, Step 2(b)).
* `heat_coeff`: `t(ℓ - c)²/4 - tℓ²/4 = -(t/2)ℓc + (t/4)c²` (Step 1).
* `heat_B`: `(t/2)(ℓ - c)X = (tℓ/2)X - (t/2)(cX)` (Step 1).
* `heat_re`: the real part of the exponent in Step 1 for `ℓ = L + ia`.
* `stirling_r_sharp`: `7/12 + σ + σ²/(2T) ≤ 1.4 σ` for `σ ≥ 3/2`, `σ² ≤ T/4`, `T ≥ 625`
  (Step 2(c)).
* `exp_constant`: `1.4 e^{0.35} ≤ 2` (Step 2(c)).
* `ct_exponent`: `(3/2) r(2) = 31/(8T) + 3/T²` (Step 2(b)).
* `sqrt_shift`: `√(1 + 16/T²) ≤ 1 + 8/T²` (Step 2(b)).
* `W_constant`: `5 ζ₂ / √π ≤ 20` for `ζ₂ ≤ 6.83` (Step 2(d)).
* `tail_exponent`: `-(σ-μ)²/t + (σ²+σ)/T ≤ -σ²/(5t)` (Step 2(d)).
* `weight_shift`: `|σ - μ| ≤ |σ - (μ - c)| + c` for `c ≥ 0` (Step 2(a)).
* `criterion_sharp`: the closing inequality of Step 3.
-/

namespace GaloisGRH.SharpWindow

open Complex

/-- Lemma K.22: the middle terms of Stirling's formula have a sign. -/
theorem gamma_ratio_middle (x δ : ℝ) (hx : 1 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (x - 1 / 2) * (x * δ + δ ^ 2 / 2) - δ * x ^ 2 ≤ 0 := by
  have h1 : 0 ≤ x * δ * (1 - δ) := mul_nonneg (mul_nonneg (by linarith) hδ0) (by linarith)
  nlinarith [sq_nonneg δ]

/-- Lemma K.22: `½ log(1 + (2xδ + δ²)/m) ≤ (xδ + δ²/2)/m`. -/
theorem half_log_le (x δ m : ℝ) (hm : 0 < m) (hp : 0 ≤ 2 * x * δ + δ ^ 2) :
    Real.log (1 + (2 * x * δ + δ ^ 2) / m) / 2 ≤ (x * δ + δ ^ 2 / 2) / m := by
  have hpos : 0 < 1 + (2 * x * δ + δ ^ 2) / m := by
    have : 0 ≤ (2 * x * δ + δ ^ 2) / m := div_nonneg hp hm.le
    linarith
  have h := Real.log_le_sub_one_of_pos hpos
  have e : (x * δ + δ ^ 2 / 2) / m = ((2 * x * δ + δ ^ 2) / m) / 2 := by
    field_simp
  rw [e]
  linarith

/-- Lemma K.22: `r ↦ r²/(r²+u²)` increases on `r > 0`. -/
theorem arg_integrand_mono (x r u : ℝ) (hx : 0 < x) (hxr : x ≤ r) :
    x ^ 2 / (x ^ 2 + u ^ 2) ≤ r ^ 2 / (r ^ 2 + u ^ 2) := by
  have h1 : 0 < x ^ 2 + u ^ 2 := by positivity
  have h2 : 0 < r ^ 2 + u ^ 2 := by
    have : 0 < r := lt_of_lt_of_le hx hxr
    positivity
  rw [div_le_div_iff₀ h1 h2]
  have : x ^ 2 ≤ r ^ 2 := by nlinarith
  nlinarith [sq_nonneg u]

/-- Lemma K.23: the exponent of the convexity bound. -/
theorem convex_exponent (ε σ : ℝ) (hε : 0 < ε) :
    (1 + 2 * ε) * ((3 / 2 + ε - σ) / ((3 / 2 + ε) - (1 / 2 - ε))) = 3 / 2 + ε - σ := by
  have h : (3 / 2 + ε) - (1 / 2 - ε) = 1 + 2 * ε := by ring
  rw [h]
  have : (1 + 2 * ε) ≠ 0 := by linarith
  field_simp

/-- Theorem K.24, Step 2(b): `e^{(b-σ)/(3+6ε)} ≤ e^{1/6}` on `σ ≥ 1`. -/
theorem convex_constant (ε σ : ℝ) (hε : 0 < ε) (hσ : 1 ≤ σ) :
    (3 / 2 + ε - σ) / (3 + 6 * ε) ≤ 1 / 6 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Step 1: the heat flow of `n^{-s}`, with `c = log n`. -/
theorem heat_coeff (t ℓ c : ℂ) :
    t * (ℓ - c) ^ 2 / 4 - t * ℓ ^ 2 / 4 = -(t / 2) * ℓ * c + (t / 4) * c ^ 2 := by
  ring

/-- Step 1: `M_B = (tℓ/2) M_A - (t/2) C'`, term by term. -/
theorem heat_B (t ℓ c X : ℂ) : (t / 2) * (ℓ - c) * X = (t * ℓ / 2) * X - (t / 2) * (c * X) := by
  ring

/-- Step 1: for `ℓ = L + i a` the modulus of the heat factor is `n^{-tL/2} e^{t (log n)²/4}`. -/
theorem heat_re (t L a c : ℝ) :
    (-((t : ℂ) / 2) * ((L : ℂ) + a * I) * c + ((t : ℂ) / 4) * (c : ℂ) ^ 2).re
      = -(t / 2) * L * c + (t / 4) * c ^ 2 := by
  simp [pow_two]

/-- Step 2(c): `r(σ) ≤ 1.4 σ / T` on `[3/2, S]` when `T ≥ 625`, in the form multiplied by `T`. -/
theorem stirling_r_sharp (σ T : ℝ) (hσ : 3 / 2 ≤ σ) (hS : σ ^ 2 ≤ T / 4) (hT : 625 ≤ T) :
    7 / 12 + σ + σ ^ 2 / (2 * T) ≤ 1.4 * σ := by
  have hTpos : 0 < T := by linarith
  have hσT : σ ≤ T / 50 := by nlinarith
  have h2 : σ ^ 2 / (2 * T) ≤ σ / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Step 2(c): `1.4 e^{0.35} ≤ 2`, so `|e^P - 1| ≤ 2σ²/T`. -/
theorem exp_constant : 1.4 * Real.exp 0.35 ≤ 2 := by
  have h := Real.exp_bound (x := 0.35) (by norm_num [abs_of_nonneg]) (n := 3) (by norm_num)
  have hs : (∑ i ∈ Finset.range 3, (0.35 : ℝ) ^ i / (Nat.factorial i)) = 1 + 0.35 + 0.35 ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  have h' := (abs_le.mp h).2
  norm_num [abs_of_nonneg, Nat.factorial] at h'
  nlinarith

/-- Step 2(b): `(3/2) r(2) = 31/(8T) + 3/T²` with `r(2) = 7/(12T) + 2/T + 2/T²`. -/
theorem ct_exponent (T : ℝ) (hT : T ≠ 0) :
    3 / 2 * (7 / (12 * T) + 2 / T + 2 / T ^ 2) = 31 / (8 * T) + 3 / T ^ 2 := by
  field_simp
  ring

/-- Step 2(b): `√(1 + 16/T²) ≤ 1 + 8/T²`. -/
theorem sqrt_shift (T : ℝ) (hT : 0 < T) : Real.sqrt (1 + 16 / T ^ 2) ≤ 1 + 8 / T ^ 2 := by
  have h0 : 0 ≤ 8 / T ^ 2 := by positivity
  have e : 16 / T ^ 2 = 2 * (8 / T ^ 2) := by ring
  rw [Real.sqrt_le_left (by linarith), e]
  nlinarith [sq_nonneg (8 / T ^ 2)]

/-- Step 2(d): `5 ζ₂ / √π ≤ 20` for `ζ₂ ≤ 6.83`. -/
theorem W_constant (Z : ℝ) (hZ : Z ≤ 6.83) : 5 * Z / Real.sqrt Real.pi ≤ 20 := by
  have hs : 1.71 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    nlinarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Step 2(d): the Gaussian beats the Stirling factor beyond `S`. -/
theorem tail_exponent (σ μ t T : ℝ) (ht : 0 < t) (hT : 40 * t ≤ T) (hσ : 1 ≤ σ)
    (hq : σ ^ 2 / 4 ≤ (σ - μ) ^ 2) :
    -(σ - μ) ^ 2 / t + (σ ^ 2 + σ) / T ≤ -σ ^ 2 / (5 * t) := by
  have hTpos : 0 < T := by linarith
  have h1 : (σ ^ 2 + σ) / T ≤ σ ^ 2 / (20 * t) := by
    rw [div_le_div_iff₀ hTpos (by positivity)]
    have hs : σ ^ 2 + σ ≤ 2 * σ ^ 2 := by nlinarith
    calc (σ ^ 2 + σ) * (20 * t) ≤ 2 * σ ^ 2 * (20 * t) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ = σ ^ 2 * (40 * t) := by ring
      _ ≤ σ ^ 2 * T := mul_le_mul_of_nonneg_left hT (sq_nonneg σ)
  have h2 : -(σ - μ) ^ 2 / t ≤ -(σ ^ 2 / 4) / t := by
    apply div_le_div_of_nonneg_right _ ht.le
    linarith
  have h3 : -(σ ^ 2 / 4) / t + σ ^ 2 / (20 * t) = -σ ^ 2 / (5 * t) := by
    field_simp
    ring
  linarith

/-- Step 2(a): `|σ - μ| ≤ |σ - (μ - c)| + c` for `c ≥ 0`. -/
theorem weight_shift (σ μ c : ℝ) (hc : 0 ≤ c) : |σ - μ| ≤ |σ - (μ - c)| + c := by
  have := abs_sub (σ - (μ - c)) c
  have e : σ - (μ - c) - c = σ - μ := by ring
  rw [e, abs_of_nonneg hc] at this
  exact this

/-- Step 3: if `|M| ≥ 1 - C₀`, `|e| ≤ R_A`, `|N| ≤ K`, `1 - C₀ - R_A > 0` and
`K < h (1 - C₀ - R_A)`, then `Re(z₀ + N/(M + e)) > 0` whenever `Re z₀ = h`. -/
theorem criterion_sharp (M e N z₀ : ℂ) (C₀ RA K h : ℝ) (hM : 1 - C₀ ≤ ‖M‖) (he : ‖e‖ ≤ RA)
    (hN : ‖N‖ ≤ K) (hpos : 0 < 1 - C₀ - RA) (hK : K < h * (1 - C₀ - RA)) (hz : z₀.re = h) :
    0 < (z₀ + N / (M + e)).re := by
  have hden : 1 - C₀ - RA ≤ ‖M + e‖ := by
    have := norm_sub_norm_le M (-e)
    simp only [sub_neg_eq_add, norm_neg] at this
    linarith
  have hdpos : 0 < ‖M + e‖ := lt_of_lt_of_le hpos hden
  have hq : ‖N / (M + e)‖ ≤ K / (1 - C₀ - RA) := by
    rw [norm_div]
    calc ‖N‖ / ‖M + e‖ ≤ K / ‖M + e‖ := div_le_div_of_nonneg_right hN hdpos.le
      _ ≤ K / (1 - C₀ - RA) := by
        apply div_le_div_of_nonneg_left _ hpos hden
        exact le_trans (norm_nonneg N) hN
  have hlt : K / (1 - C₀ - RA) < h := by
    rw [div_lt_iff₀ hpos]
    linarith
  have hre : -(‖N / (M + e)‖) ≤ (N / (M + e)).re := by
    have := Complex.abs_re_le_norm (N / (M + e))
    linarith [neg_abs_le (N / (M + e)).re]
  rw [Complex.add_re, hz]
  linarith

end GaloisGRH.SharpWindow
