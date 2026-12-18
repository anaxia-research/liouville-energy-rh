import Mathlib

/-!
# The box above a height (Subsection K.9)

The algebraic steps of Theorem K.43, Corollary K.44 and Table 40 of the paper. Above a height
`y₀` the two mirror halves are compared by size alone; at the mirror point the strip term carries
`e^(-Ly/2)`, whose logarithmic derivative is negative once `L ≥ 1/s`; and de Bruijn's bound
`Λ ≤ t₀ + y₀²/2` is evaluated at the rows of the table.

* `above_zero_free`: if `‖a y‖ < ‖a (-y)‖` for `y₀ ≤ y ≤ Y`, then `a y + conj (a (-y)) ≠ 0`
  for `y₀ ≤ y ≤ Y` (Theorem K.43).
* `mills_zero_lt_one`: `φ(0)/Φ̄(0) = 2/√(2π) < 1`.
* `mirror_strip_decreasing`: `-L/2 + c/(2s) < 0` for `c < 1`, `s > 0` and `L ≥ 1/s` (Theorem K.43).
* `strip_exponent_anti`: `L ↦ L(b - 1 - y/2) - tL²/4` decreases for `tL ≥ 2(b - 1)`, `y ≥ 0`
  (Corollary K.44).
* `box_half_length`: `|Re z| = 2T` with `T = 2π e^L/√N` is `4π e^L/√N` (Corollary K.44).
* `debruijn_rows`: `t₀ + y₀²/2` at the six rows of Table 40.
-/

namespace GaloisGRH.BoxAboveHeight

open Real

/-- Theorem K.43, abstractly: if `‖a y‖ < ‖a (-y)‖` for `y₀ ≤ y ≤ Y`, then the two mirror halves
do not cancel there. -/
theorem above_zero_free (a : ℝ → ℂ) (y₀ Y : ℝ)
    (hcmp : ∀ y, y₀ ≤ y → y ≤ Y → ‖a y‖ < ‖a (-y)‖)
    (y : ℝ) (hy0 : y₀ ≤ y) (hyY : y ≤ Y) : a y + (starRingEnd ℂ) (a (-y)) ≠ 0 := by
  intro h
  have h1 : a y = -(starRingEnd ℂ) (a (-y)) := eq_neg_of_add_eq_zero_left h
  have h2 : ‖a y‖ = ‖a (-y)‖ := by rw [h1, norm_neg, Complex.norm_conj]
  exact absurd h2 (ne_of_lt (hcmp y hy0 hyY))

/-- `φ(0)/Φ̄(0) = (1/√(2π))/(1/2) = 2/√(2π) < 1`. -/
theorem mills_zero_lt_one : 2 / √(2 * π) < 1 := by
  have hpi : (3 : ℝ) < π := pi_gt_three
  have h4 : (2 : ℝ) < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  rw [div_lt_one (by linarith)]; exact h4

/-- Theorem K.43: with `c < 1`, `s > 0` and `L ≥ 1/s`, the logarithmic derivative
`-L/2 + c/(2s)` of the mirror strip factor is negative. -/
theorem mirror_strip_decreasing (L s c : ℝ) (hs : 0 < s) (hc : c < 1)
    (hL : 1 / s ≤ L) : -L / 2 + c / (2 * s) < 0 := by
  have : c / (2 * s) < 1 / (2 * s) := by
    apply div_lt_div_of_pos_right hc (by positivity)
  have h2 : 1 / (2 * s) ≤ L / 2 := by
    rw [show 1 / (2 * s) = (1 / s) / 2 by field_simp]; linarith
  linarith

/-- Corollary K.44: `L ↦ L(b - 1 - y/2) - tL²/4` decreases on `tL ≥ 2(b - 1)` when `y ≥ 0`. -/
theorem strip_exponent_anti (b y t L₁ L₂ : ℝ) (ht : 0 < t) (hy : 0 ≤ y)
    (h1 : 2 * (b - 1) ≤ t * L₁) (h12 : L₁ ≤ L₂) :
    L₂ * (b - 1 - y / 2) - t * L₂ ^ 2 / 4 ≤ L₁ * (b - 1 - y / 2) - t * L₁ ^ 2 / 4 := by
  nlinarith [mul_nonneg hy (sub_nonneg.mpr h12), mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr h12)
    (sub_nonneg.mpr h12))]

/-- Corollary K.44: with `T = 2π e^L/√N`, the half-length `2T` is `4π e^L/√N`. -/
theorem box_half_length (L N : ℝ) : 2 * (2 * π * exp L / √N) = 4 * π * exp L / √N := by ring

/-- Table 40: the bounds `t₀ + y₀²/2` at the six rows. -/
theorem debruijn_rows :
    (0.38 : ℝ) + 0.374 ^ 2 / 2 = 0.449938 ∧
    (0.39 : ℝ) + (√0.1) ^ 2 / 2 = 0.44 ∧
    (0.37 : ℝ) + (√0.1) ^ 2 / 2 = 0.42 ∧
    (0.36 : ℝ) + (√0.08) ^ 2 / 2 = 0.40 ∧
    (0.34 : ℝ) + (√0.08) ^ 2 / 2 = 0.38 ∧
    (0.32 : ℝ) + (√0.06) ^ 2 / 2 = 0.35 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [sq_sqrt (by norm_num)] <;> norm_num

end GaloisGRH.BoxAboveHeight
