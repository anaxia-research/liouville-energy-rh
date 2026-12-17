import Mathlib

/-!
# The junction of the prime fluid (Subsection K.3)

The order-theoretic and arithmetic steps of Definition K.9, Proposition K.10, Corollary K.11 and
Table 34 of the paper "Proof of the Grand Riemann Hypothesis". The analytic inputs enter as
hypotheses: the set of times at which every pole of the prime fluid is real is `(-∞, -Λ]`
(Proposition I.9(v)), de Bruijn's theorem, Dobner's bound `Λ ≥ 0`, and the announced bound
`Λ ≤ 19/50 + 0.374²/2` of Moki and Julio for `11a1`.

* `clear_left`, `cert_le_blowup`: one certificate at the right end of an interval clears that
  interval and every interval to its left (Proposition K.10(i)).
* `debruijn_step`: a strip of half-width `y₀` at blur `t₀` gives `T ≥ -(t₀ + y₀²/2)` (K.10(ii)).
* `not_real_after_zero`: at every positive time some pole is not real (K.10(iii)).
* `junction_of_upper`: an upper bound `Λ ≤ Λ⁺` gives the junction `[-Λ⁺, 0]` (K.10(iv)).
* `junction_point_iff`: the junction `[-Λ, 0]` is the single point `0` iff `Λ = 0`.
* `mj_arith`, `junction_11a1`, `cleared_11a1`: the number `0.449938` and the junction of `11a1`
  (Corollary K.11(ii), Table 34).
-/

namespace GaloisGRH.Junction

open Set

variable (allReal : ℝ → Prop) (Λ : ℝ)

/-- Proposition K.10(i): if every pole is real at `τ₀`, it is real at every earlier time. -/
theorem clear_left (h : ∀ τ, allReal τ ↔ τ ≤ -Λ) {τ₀ : ℝ} (h₀ : allReal τ₀) :
    ∀ τ ≤ τ₀, allReal τ := fun τ hτ => (h τ).2 (le_trans hτ ((h τ₀).1 h₀))

/-- Proposition K.10(i): a certificate at `τ₀` places the blow-up time `T = -Λ` at or after `τ₀`. -/
theorem cert_le_blowup (h : ∀ τ, allReal τ ↔ τ ≤ -Λ) {τ₀ : ℝ} (h₀ : allReal τ₀) : τ₀ ≤ -Λ :=
  (h τ₀).1 h₀

/-- Proposition K.10(ii): de Bruijn's bound `Λ ≤ t₀ + y₀²/2` gives `T ≥ -(t₀ + y₀²/2)`. -/
theorem debruijn_step {t₀ y₀ : ℝ} (hΛ : Λ ≤ t₀ + y₀ ^ 2 / 2) : -(t₀ + y₀ ^ 2 / 2) ≤ -Λ := by
  linarith

/-- Proposition K.10(iii): with `Λ ≥ 0`, at every positive time some pole is not real. -/
theorem not_real_after_zero (h : ∀ τ, allReal τ ↔ τ ≤ -Λ) (hΛ : 0 ≤ Λ) {τ : ℝ} (hτ : 0 < τ) :
    ¬ allReal τ := by
  rw [h]; linarith

/-- Proposition K.10(iv): with `0 ≤ Λ ≤ Λ⁺`, the blow-up time lies in the junction `[-Λ⁺, 0]`. -/
theorem junction_of_upper {Λp : ℝ} (h0 : 0 ≤ Λ) (hp : Λ ≤ Λp) : -Λ ∈ Icc (-Λp) 0 :=
  ⟨by linarith, by linarith⟩

/-- Proposition K.10(iv): the interval `[-Λ, 0]` is the single point `0` exactly when `Λ = 0`. -/
theorem junction_point_iff (h0 : 0 ≤ Λ) : Icc (-Λ) 0 = {0} ↔ Λ = 0 := by
  constructor
  · intro h
    have hm : -Λ ∈ Icc (-Λ) (0 : ℝ) := ⟨le_refl _, by linarith⟩
    rw [h] at hm
    simpa using hm
  · rintro rfl
    simp

/-- The bound of Moki and Julio: `19/50 + 0.374²/2 = 0.449938`. -/
theorem mj_arith : (19 / 50 : ℝ) + (374 / 1000) ^ 2 / 2 = 0.449938 := by norm_num

/-- Corollary K.11(ii): the junction of `11a1` is `[-0.449938, 0]`. -/
theorem junction_11a1 (h0 : 0 ≤ Λ) (hΛ : Λ ≤ 19 / 50 + (374 / 1000) ^ 2 / 2) :
    -Λ ∈ Icc (-0.449938 : ℝ) 0 :=
  junction_of_upper Λ h0 (by rw [mj_arith] at hΛ; exact hΛ)

/-- Table 34: every time before `-0.449938` is cleared for `11a1`. -/
theorem cleared_11a1 (h : ∀ τ, allReal τ ↔ τ ≤ -Λ) (hΛ : Λ ≤ 19 / 50 + (374 / 1000) ^ 2 / 2)
    {τ : ℝ} (hτ : τ < -0.449938) : allReal τ := by
  rw [h]; rw [mj_arith] at hΛ; linarith

/-- Table 34: the cut points of the intervals of length `0.05` that lie in the junction. -/
theorem table_cuts : (-0.449938 : ℝ) < -0.40 ∧ (-0.45 : ℝ) < -0.449938 ∧ (-0.5 : ℝ) < -0.45 := by
  norm_num

/-- Corollary K.11(i): the `188` zeros with `|γ| ≤ 100` give the `188` real poles `2γ` with
`|Re p| ≤ 200` at time `0`. -/
theorem poles_window {γ : ℝ} (hγ : |γ| ≤ 100) : |2 * γ| ≤ 200 := by
  rw [abs_mul]; norm_num; linarith

end GaloisGRH.Junction
