import Mathlib

/-!
# The ground-state bound (Proposition 44.25)

The algebraic steps of the ground-state bound for the window form of an elliptic curve:
the identity behind the substitution `f = h g`, the exchange of the two variables that
turns the second term into `∫ f² (L_a h)/h`, the bound for the prime terms, the bound
`|u| w(u) ≤ 1` for the kernel `w(u) = (e^{|u|} - 1)⁻¹`, the sign of the wall potential `V_a`,
and the discrete form of the bound for a symmetric nonnegative kernel.
-/

namespace GaloisGRH.GroundState

open Finset

/-- The ground-state identity: with `f = h g`,
`(f(x) - f(y))² = h(x) h(y) (g(x) - g(y))² + (h(x) - h(y)) (f(x)²/h(x) - f(y)²/h(y))`
(it holds for all real values, with division by zero read as zero). -/
theorem ground_state_identity (hx hy gx gy : ℝ) :
    (hx * gx - hy * gy) ^ 2
      = hx * hy * (gx - gy) ^ 2 + (hx - hy) * ((hx * gx) ^ 2 / hx - (hy * gy) ^ 2 / hy) := by
  rcases eq_or_ne hx 0 with rfl | hx0
  · rcases eq_or_ne hy 0 with rfl | hy0
    · simp
    · field_simp
      ring
  · rcases eq_or_ne hy 0 with rfl | hy0
    · field_simp
      ring
    · field_simp
      ring

/-- The same identity written in `f` alone, with `g = f / h`. -/
theorem ground_state_identity' (fx fy hx hy : ℝ) (hx0 : hx ≠ 0) (hy0 : hy ≠ 0) :
    (fx - fy) ^ 2
      = hx * hy * (fx / hx - fy / hy) ^ 2 + (hx - hy) * (fx ^ 2 / hx - fy ^ 2 / hy) := by
  field_simp [hx0, hy0]
  ring

/-- For positive `h` the first term of the identity is nonnegative, so
`(f(x) - f(y))² ≥ (h(x) - h(y)) (f(x)²/h(x) - f(y)²/h(y))`. -/
theorem ground_state_lower (fx fy hx hy : ℝ) (hx0 : 0 < hx) (hy0 : 0 < hy) :
    (hx - hy) * (fx ^ 2 / hx - fy ^ 2 / hy) ≤ (fx - fy) ^ 2 := by
  rw [ground_state_identity' fx fy hx hy hx0.ne' hy0.ne']
  have : 0 ≤ hx * hy * (fx / hx - fy / hy) ^ 2 := by positivity
  linarith

/-- The prime terms: `2 |f(x) f(y)| ≤ f(x)² h(y)/h(x) + f(y)² h(x)/h(y)` for positive `h`. -/
theorem prime_term_bound (fx fy hx hy : ℝ) (hx0 : 0 < hx) (hy0 : 0 < hy) :
    2 * |fx * fy| ≤ fx ^ 2 * hy / hx + fy ^ 2 * hx / hy := by
  rw [div_add_div _ _ hx0.ne' hy0.ne', le_div_iff₀ (mul_pos hx0 hy0), abs_mul]
  have h1 : fx ^ 2 = |fx| ^ 2 := (sq_abs fx).symm
  have h2 : fy ^ 2 = |fy| ^ 2 := (sq_abs fy).symm
  rw [h1, h2]
  nlinarith [sq_nonneg (|fx| * hy - |fy| * hx)]

/-- The kernel bound `|u| w(u) ≤ 1` for `w(u) = (e^{|u|} - 1)⁻¹`, `u ≠ 0`. -/
theorem abs_mul_kernel_le_one (u : ℝ) (hu : u ≠ 0) :
    |u| * (Real.exp |u| - 1)⁻¹ ≤ 1 := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hexp : |u| + 1 ≤ Real.exp |u| := Real.add_one_le_exp |u|
  have hden : 0 < Real.exp |u| - 1 := by linarith
  rw [← div_eq_mul_inv, div_le_one hden]
  linarith

/-- With `|h(x) - h(y)| ≤ C |x - y|`, the second term is integrable against `w(x - y)`:
`|h(x) - h(y)| w(x - y) ≤ C`. -/
theorem lipschitz_kernel_le (dh u C : ℝ) (hu : u ≠ 0) (hC : 0 ≤ C) (hlip : |dh| ≤ C * |u|) :
    |dh| * (Real.exp |u| - 1)⁻¹ ≤ C := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hden : 0 < Real.exp |u| - 1 := by
    have := Real.add_one_le_exp |u|
    linarith
  have hinv : 0 ≤ (Real.exp |u| - 1)⁻¹ := inv_nonneg.mpr hden.le
  calc |dh| * (Real.exp |u| - 1)⁻¹ ≤ C * |u| * (Real.exp |u| - 1)⁻¹ :=
        mul_le_mul_of_nonneg_right hlip hinv
    _ = C * (|u| * (Real.exp |u| - 1)⁻¹) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (abs_mul_kernel_le_one u hu) hC
    _ = C := mul_one C

/-- The wall potential is nonnegative: `-log(1 - e^{-t}) ≥ 0` for `t > 0`, so `V_a ≥ 0` on
`(-a, a)`. -/
theorem wall_term_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ -Real.log (1 - Real.exp (-t)) := by
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  have : Real.log (1 - Real.exp (-t)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

/-- The exchange of the two variables, for a symmetric kernel:
`Σᵢ Σⱼ (hᵢ - hⱼ)(aᵢ - aⱼ) wᵢⱼ = 2 Σᵢ aᵢ Σⱼ (hᵢ - hⱼ) wᵢⱼ`. -/
theorem exchange {ι : Type*} [Fintype ι] (h a : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i j, w i j = w j i) :
    ∑ i, ∑ j, (h i - h j) * (a i - a j) * w i j = 2 * ∑ i, a i * ∑ j, (h i - h j) * w i j := by
  have hsplit : ∀ i j, (h i - h j) * (a i - a j) * w i j
      = a i * ((h i - h j) * w i j) + a j * ((h j - h i) * w j i) := by
    intro i j
    rw [hw j i]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a j * ((h j - h i) * w j i))]
  simp_rw [← Finset.mul_sum]
  ring

/-- The discrete ground-state bound: for positive `h` and a symmetric nonnegative kernel,
`½ Σᵢ Σⱼ (fᵢ - fⱼ)² wᵢⱼ ≥ Σᵢ fᵢ² · (Σⱼ (hᵢ - hⱼ) wᵢⱼ) / hᵢ`. -/
theorem discrete_ground_state {ι : Type*} [Fintype ι] (f h : ι → ℝ) (w : ι → ι → ℝ)
    (hpos : ∀ i, 0 < h i) (hw : ∀ i j, w i j = w j i) (hw0 : ∀ i j, 0 ≤ w i j) :
    ∑ i, f i ^ 2 * (∑ j, (h i - h j) * w i j) / h i
      ≤ (1 / 2) * ∑ i, ∑ j, (f i - f j) ^ 2 * w i j := by
  have hex := exchange h (fun i => f i ^ 2 / h i) w hw
  have hle : ∑ i, ∑ j, (h i - h j) * (f i ^ 2 / h i - f j ^ 2 / h j) * w i j
      ≤ ∑ i, ∑ j, (f i - f j) ^ 2 * w i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (ground_state_lower (f i) (f j) (h i) (h j) (hpos i) (hpos j)) (hw0 i j)
  have hrw : ∑ i, f i ^ 2 * (∑ j, (h i - h j) * w i j) / h i
      = ∑ i, f i ^ 2 / h i * ∑ j, (h i - h j) * w i j := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hrw]
  linarith

/-- Corollary 44.26 in its last step: a nonnegative weight gives a nonnegative form,
`∫_{-a}^{a} f² W ≥ 0`. -/
theorem form_nonneg_of_weight (f W : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hW : ∀ x ∈ Set.Icc (-a) a, 0 ≤ W x) :
    0 ≤ ∫ x in (-a)..a, f x ^ 2 * W x := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  exact mul_nonneg (sq_nonneg _) (hW x hx)

end GaloisGRH.GroundState
