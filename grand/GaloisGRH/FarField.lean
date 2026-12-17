import Mathlib

/-!
# The window of the prime fluid (Subsection K.4)

The algebraic steps of Lemmas K.12, K.13 and Theorem K.14 of the paper
"Proof of the Grand Riemann Hypothesis". The analytic inputs (the Gaussian form of the blur,
Binet's formula, the Phragmén–Lindelöf theorem, the sums over `n`) enter as hypotheses or are
used only through the identities proved here.

* `mirror_ne_zero`: if `|A(y)|` is strictly decreasing on `[-Y, Y]`, the mirror pair
  `A(y) + conj A(-y)` does not vanish for `y ≠ 0` (Lemma K.13, first part).
* `mirror_simple`: at a real zero of the mirror pair its `y`-derivative is
  `2 i β Re q ≠ 0`, so the zero is simple (Lemma K.13, second part).
* `ratio_re_pos`: `Re((m + e₂)/(1 + e₁)) > 0` from `Re m > |e₂| + |m||e₁| + |e₁||e₂|`,
  `|e₁| < 1` (Theorem K.14, Step 4).
* `complete_square`, `strip_exponent`, `chernoff_exponent`, `tail_exponent`: the
  completions of the square used in Step 3.
* `gamma_two_sub`, `gamma_ratio_le`: `|Γ(2 - iT)| = |T| |1 - iT| |Γ(iT)| ≤ |1 + iT|² |Γ(iT)|`
  (Step 2, the line `Re s = 0`).
* `stirling_step`: `7/12 + σ + σ²/(2T) ≤ 1.3 σ` for `2 ≤ σ`, `4σ² ≤ T`, `10⁴ ≤ T` (Step 1).
-/

namespace GaloisGRH.FarField

open Complex

/-- Lemma K.13: a strictly decreasing modulus keeps the mirror pair off zero for `y ≠ 0`. -/
theorem mirror_ne_zero (A : ℝ → ℂ) {Y y : ℝ}
    (hA : StrictAntiOn (fun y => ‖A y‖) (Set.Icc (-Y) Y))
    (hy : y ∈ Set.Icc (-Y) Y) (hy0 : y ≠ 0) :
    A y + (starRingEnd ℂ) (A (-y)) ≠ 0 := by
  intro h
  have hneg : -y ∈ Set.Icc (-Y) Y := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have heq : A y = -(starRingEnd ℂ) (A (-y)) := eq_neg_of_add_eq_zero_left h
  have hn : ‖A y‖ = ‖A (-y)‖ := by rw [heq, norm_neg, Complex.norm_conj]
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · have := hA hy hneg (by linarith)
    simp only at this
    linarith
  · have := hA hneg hy (by linarith)
    simp only at this
    linarith

/-- Lemma K.13: at a real zero `a + conj a = 0`, `a ≠ 0`, with `Re q < 0`,
the derivative `a q - conj (a q)` of the mirror pair does not vanish. -/
theorem mirror_simple (a q : ℂ) (ha : a + (starRingEnd ℂ) a = 0) (hne : a ≠ 0)
    (hq : q.re < 0) : a * q - (starRingEnd ℂ) (a * q) ≠ 0 := by
  have hre : a.re = 0 := by
    have := congrArg Complex.re ha
    simp at this
    linarith
  have him : a.im ≠ 0 := by
    intro him
    exact hne (Complex.ext hre him)
  intro h
  have := congrArg Complex.im h
  simp [Complex.mul_im, hre] at this
  rcases this with h1 | h1
  · exact him h1
  · linarith

/-- Theorem K.14, Step 4. -/
theorem ratio_re_pos (m e₁ e₂ : ℂ) (h₁ : ‖e₁‖ < 1)
    (h : ‖e₂‖ + ‖m‖ * ‖e₁‖ + ‖e₁‖ * ‖e₂‖ < m.re) :
    0 < ((m + e₂) / (1 + e₁)).re := by
  have hw : (1 + e₁) ≠ 0 := by
    intro h0
    have : e₁ = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at h₁
    exact lt_irrefl _ h₁
  have hns : 0 < Complex.normSq (1 + e₁) := Complex.normSq_pos.mpr hw
  rw [Complex.div_re]
  have key : 0 < (m + e₂).re * (1 + e₁).re + (m + e₂).im * (1 + e₁).im := by
    have expand : (m + e₂).re * (1 + e₁).re + (m + e₂).im * (1 + e₁).im
        = m.re + e₂.re + ((m * (starRingEnd ℂ) e₁).re + (e₂ * (starRingEnd ℂ) e₁).re) := by
      simp [Complex.mul_re]; ring
    rw [expand]
    have b1 : -‖e₂‖ ≤ e₂.re := by
      have := Complex.abs_re_le_norm e₂; linarith [abs_le.mp this |>.1, neg_abs_le e₂.re]
    have b2 : -(‖m‖ * ‖e₁‖) ≤ (m * (starRingEnd ℂ) e₁).re := by
      have := Complex.abs_re_le_norm (m * (starRingEnd ℂ) e₁)
      rw [norm_mul, Complex.norm_conj] at this
      linarith [neg_abs_le (m * (starRingEnd ℂ) e₁).re]
    have b3 : -(‖e₁‖ * ‖e₂‖) ≤ (e₂ * (starRingEnd ℂ) e₁).re := by
      have := Complex.abs_re_le_norm (e₂ * (starRingEnd ℂ) e₁)
      rw [norm_mul, Complex.norm_conj] at this
      linarith [neg_abs_le (e₂ * (starRingEnd ℂ) e₁).re]
    linarith
  rw [← add_div]
  exact div_pos key hns

/-- Step 3: completing the square in the Gaussian weight. -/
theorem complete_square (σ μ L t : ℝ) (ht : t ≠ 0) :
    -(σ - μ) ^ 2 / t - L * σ = -(σ - (μ - t * L / 2)) ^ 2 / t - L * μ + t * L ^ 2 / 4 := by
  field_simp
  ring

/-- Step 3(a): with `μ = σ₀ + tL/2`, the factor `Q^{2-σ}` moves the Gaussian back to `σ₀`. -/
theorem strip_exponent (L σ₀ t : ℝ) :
    2 * L - L * (σ₀ + t * L / 2) + t * L ^ 2 / 4 = L * (2 - σ₀) - t * L ^ 2 / 4 := by
  ring

/-- Step 3(b): the optimal `λ = log n - (μ - 2)/v` in `1_{σ ≥ 2} ≤ e^{λ(σ-2)}`. -/
theorem chernoff_exponent (μ ℓ v : ℝ) (hv : v ≠ 0) :
    -μ * ℓ + (ℓ - (μ - 2) / v) * (μ - 2) + v * ((ℓ - (μ - 2) / v) - ℓ) ^ 2 / 2
      = -2 * ℓ - (μ - 2) ^ 2 / (2 * v) := by
  field_simp
  ring

/-- Step 3(b): the Gaussian tail of the `n`-th term is `n^{-2} e^{-(μ-2)²/t}` (with `v = t/2`). -/
theorem tail_exponent (μ ℓ t : ℝ) (ht : t ≠ 0) :
    -μ * ℓ + t / 4 * ℓ ^ 2 - (2 - μ + t / 2 * ℓ) ^ 2 / t = -2 * ℓ - (μ - 2) ^ 2 / t := by
  field_simp
  ring

/-- Step 2: `Γ(2 - iT) = (1 - iT)(-iT) Γ(-iT)` and `|Γ(-iT)| = |Γ(iT)|`. -/
theorem gamma_two_sub (T : ℝ) (hT : T ≠ 0) :
    ‖Complex.Gamma (2 - T * I)‖ = |T| * ‖(1 : ℂ) - T * I‖ * ‖Complex.Gamma (T * I)‖ := by
  have h0 : (-(T : ℂ) * I) ≠ 0 := by
    simp [hT]
  have h1 : ((1 : ℂ) - T * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e2 : (2 : ℂ) - T * I = ((1 : ℂ) - T * I) + 1 := by ring
  have e1 : (1 : ℂ) - T * I = (-(T : ℂ) * I) + 1 := by ring
  have hc : (-(T : ℂ) * I) = (starRingEnd ℂ) ((T : ℂ) * I) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [e2, Complex.Gamma_add_one _ h1, e1, Complex.Gamma_add_one _ h0, hc, Complex.Gamma_conj]
  simp only [norm_mul, Complex.norm_conj]
  have : ‖(T : ℂ) * I‖ = |T| := by simp
  rw [show ‖(T : ℂ)‖ * ‖I‖ = |T| by simp]
  ring

/-- Step 2: `|T| |1 - iT| ≤ |1 + iT|² = 1 + T²`. -/
theorem gamma_ratio_le (T : ℝ) : |T| * ‖(1 : ℂ) - T * I‖ ≤ 1 + T ^ 2 := by
  have hn : ‖(1 : ℂ) - T * I‖ = Real.sqrt (1 + T ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [hn]
  have hs : |T| ≤ Real.sqrt (1 + T ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg T])
  have hpos : 0 ≤ Real.sqrt (1 + T ^ 2) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (1 + T ^ 2) * Real.sqrt (1 + T ^ 2) = 1 + T ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  nlinarith [abs_nonneg T]

/-- Step 1: on `[2, √T/2]` with `T ≥ 10⁴`, `T r(σ) = 7/12 + σ + σ²/(2T) ≤ 1.3 σ`. -/
theorem stirling_step (σ T : ℝ) (hσ : 2 ≤ σ) (hS : 4 * σ ^ 2 ≤ T) (hT : 10 ^ 4 ≤ T) :
    7 / 12 + σ + σ ^ 2 / (2 * T) ≤ 13 / 10 * σ := by
  have hTpos : 0 < T := by linarith
  have h200 : 200 * σ ≤ T := by
    by_contra hc
    have hc' : T < 200 * σ := lt_of_not_ge hc
    nlinarith
  have : σ ^ 2 / (2 * T) ≤ σ / 400 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end GaloisGRH.FarField
