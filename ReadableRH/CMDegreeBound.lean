/-
CM fields of relative class number one: the degree bound.

Let `K` be a CM field of degree `2n` with maximal totally real subfield `k`.
With the Riemann hypothesis for `ζ_K` and `ζ_k`, the bound
`h⁻(K) ≥ 2` for `2n ≥ 100` rests on three kinds of steps.

* Inequalities between single terms of zero sums.  For a zero `ρ = 1/2 + iγ`
  put `y = γ²`, so that `|ρ|² = 1/4 + y` and `|ρ - s|² = 1/4 + y + s(s-1)` for
  real `s`.  The lower bound for `κ_k` uses
  `log (1 + x/(1/4+y)) ≥ x (y - a²)/(a² + y)²` (`a = σ̃ - 1/2`), and the
  lower bound for `κ_K` uses `log (1 + x/(1/4+y)) ≤ x/(1/4+y)` together with
  `Re(1/ρ) ≤ (2σ₁ - 1) Re(1/(σ₁ - ρ))`.
* The combination of the bounds for `κ_K`, `κ_k` and `D_K ≥ D_k²` with the
  discriminant bound for `k`.
* The final arithmetic: from enclosures of the transcendental constants
  (computed in ball arithmetic by `julia/cm/cm_degree_bound.jl` in
  github.com/anaxia-research/Openproblemsforfieldsmedal1), the bound
  `V(n) = S n + K₀` has positive slope and `V(50) > 0`.
-/
import Mathlib

namespace ReadableRH.CMDegreeBound

open Real

/-! ### Single terms of zero sums -/

/-- `|ρ - s|² = |ρ|² + s(s-1)` for `ρ = 1/2 + iγ`, written with `y = γ²`. -/
theorem dist_sq_identity (s y : ℝ) : (s - 1 / 2) ^ 2 + y = (1 / 4 + y) + s * (s - 1) := by
  ring

/-- `log (1 + z) ≥ z/(1+z)` for `z ≥ 0`. -/
theorem log_one_add_ge (z : ℝ) (hz : 0 ≤ z) : z / (1 + z) ≤ Real.log (1 + z) := by
  have h1 : (0 : ℝ) < 1 + z := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  have : z / (1 + z) = 1 - (1 + z)⁻¹ := by field_simp; ring
  linarith [this]

/-- The term inequality behind the second-derivative bound for `κ_k`:
for `0 ≤ x ≤ 1/2`, `a² ≥ 1/4` and `y ≥ 0`,
`x (y - a²)/(a² + y)² ≤ log (1 + x/(1/4 + y))`. -/
theorem term_lower (x a y : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (ha : 1 / 4 ≤ a ^ 2)
    (hy : 0 ≤ y) : x * (y - a ^ 2) / (a ^ 2 + y) ^ 2 ≤ Real.log (1 + x / (1 / 4 + y)) := by
  have hq : (0 : ℝ) < 1 / 4 + y := by linarith
  have hz : 0 ≤ x / (1 / 4 + y) := div_nonneg hx hq.le
  have hlog := log_one_add_ge _ hz
  have hsimp : x / (1 / 4 + y) / (1 + x / (1 / 4 + y)) = x / (1 / 4 + y + x) := by
    field_simp
  rw [hsimp] at hlog
  have hd1 : (0 : ℝ) < (a ^ 2 + y) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 / 4 + y + x := by linarith
  have key : x * (y - a ^ 2) * (1 / 4 + y + x) ≤ x * (a ^ 2 + y) ^ 2 := by
    have h3 : 0 ≤ 3 * a ^ 2 - 1 / 4 - x := by linarith
    have : (a ^ 2 + y) ^ 2 - (y - a ^ 2) * (1 / 4 + y + x)
        = (3 * a ^ 2 - 1 / 4 - x) * y + a ^ 4 + a ^ 2 / 4 + a ^ 2 * x := by ring
    have h4 : 0 ≤ (3 * a ^ 2 - 1 / 4 - x) * y + a ^ 4 + a ^ 2 / 4 + a ^ 2 * x := by
      have : 0 ≤ a ^ 2 := sq_nonneg a
      have : 0 ≤ a ^ 4 := by positivity
      have : 0 ≤ (3 * a ^ 2 - 1 / 4 - x) * y := mul_nonneg h3 hy
      have : 0 ≤ a ^ 2 * x := mul_nonneg (sq_nonneg a) hx
      linarith
    have h5 : 0 ≤ x * ((a ^ 2 + y) ^ 2 - (y - a ^ 2) * (1 / 4 + y + x)) := by
      rw [this]; exact mul_nonneg hx h4
    nlinarith [h5]
  have : x * (y - a ^ 2) / (a ^ 2 + y) ^ 2 ≤ x / (1 / 4 + y + x) := by
    rw [div_le_div_iff₀ hd1 hd2]
    linarith [key]
  linarith

/-- The term inequality behind the bound for `κ_K`: `log (1 + z) ≤ z`. -/
theorem term_upper (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + x / (1 / 4 + y)) ≤ x / (1 / 4 + y) := by
  have hq : (0 : ℝ) < 1 / 4 + y := by linarith
  have hz : 0 ≤ x / (1 / 4 + y) := div_nonneg hx hq.le
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x / (1 / 4 + y))
  linarith

/-- `Re(1/ρ) ≤ (2σ₁ - 1) Re(1/(σ₁ - ρ))` for `ρ = 1/2 + iγ` and `σ₁ ≥ 1`. -/
theorem recip_bound (s1 y : ℝ) (hs : 1 ≤ s1) (hy : 0 ≤ y) :
    (1 / 2) / (1 / 4 + y) ≤ (2 * s1 - 1) * ((s1 - 1 / 2) / ((s1 - 1 / 2) ^ 2 + y)) := by
  have hq : (0 : ℝ) < 1 / 4 + y := by linarith
  have hq2 : (0 : ℝ) < (s1 - 1 / 2) ^ 2 + y := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hq hq2]
  have h1 : (1 : ℝ) / 4 ≤ (s1 - 1 / 2) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ (s1 - 1 / 2) ^ 2 - 1 / 4)]

/-! ### Combining the bounds -/

/-- If `α L - β L_k + R ≤ Q` with `α ≥ 0`, `L ≥ 2 L_k`, `L_k ≥ P` and
`2α - β ≥ 0`, then `(2α - β) P + R ≤ Q`.  Here `L = log D_K`, `L_k = log D_k`,
`P` is the discriminant bound for `k` and `Q = log h⁻`. -/
theorem combine (L Lk P Q R α β : ℝ) (hα : 0 ≤ α) (hL : 2 * Lk ≤ L) (hLk : P ≤ Lk)
    (hab : 0 ≤ 2 * α - β) (h : α * L - β * Lk + R ≤ Q) : (2 * α - β) * P + R ≤ Q := by
  have h1 : α * (2 * Lk) ≤ α * L := mul_le_mul_of_nonneg_left hL hα
  have h2 : (2 * α - β) * P ≤ (2 * α - β) * Lk := mul_le_mul_of_nonneg_left hLk hab
  linarith [h1, h2]

/-! ### The final arithmetic

Parameters: `b = 10.4`, `σ' = 1.0195`, `σ̃ = 1.3636`, `σ = 1 + d` with
`d = 0.0285`, `σ₁ = 1 + d₁` with `d₁ = 0.0667`, `c₁ = 0.0457`.  The variables
below stand for `log 2π`, `log Γ_ℝ(σ')`, `A_b`, `ψ'(σ̃/2)`, `log Γ(σ)`,
`ψ(σ₁)`, `A_O`, `B_O`, `log σ'(σ'-1)` and `log σd`; their enclosures are those
printed by the ball-arithmetic check. -/

/-- The slope `S` of `V(n)`. -/
noncomputable def slope (lg2pi lGR Ab tg lgs dgs1 AO : ℝ) : ℝ :=
  let c1 : ℝ := 4570 / 100000
  let sp : ℝ := 10195 / 10000
  let d : ℝ := 285 / 10000
  let d1 : ℝ := 667 / 10000
  let xs := sp * (sp - 1)
  let w := (1 + d) * d * (2 * (1 + d1) - 1)
  let a := 1 / 4 - (c1 + (sp - 1) / 2) / 2 + d / 2 - w / 2
  c1 * Ab - lg2pi - lGR + xs * tg / 8 + (lgs - d * lg2pi) - w * (dgs1 - lg2pi) + 2 * a * AO

/-- The constant term `K₀` of `V(n)`. -/
noncomputable def const0 (BO lxs lsd : ℝ) : ℝ :=
  let c1 : ℝ := 4570 / 100000
  let b : ℝ := 104 / 10
  let sp : ℝ := 10195 / 10000
  let st : ℝ := 13636 / 10000
  let d : ℝ := 285 / 10000
  let d1 : ℝ := 667 / 10000
  let xs := sp * (sp - 1)
  let w := (1 + d) * d * (2 * (1 + d1) - 1)
  let a := 1 / 4 - (c1 + (sp - 1) / 2) / 2 + d / 2 - w / 2
  Real.log 2 - lxs - c1 * 2 * Real.pi * b - xs * (1 / st ^ 2 + 1 / (st - 1) ^ 2) / 2
    + lsd - w * (1 / (1 + d1) + 1 / d1) - 2 * a * BO

/-- The coefficient `a` of `log D_k` is positive. -/
theorem a_pos :
    let c1 : ℝ := 4570 / 100000
    let sp : ℝ := 10195 / 10000
    let d : ℝ := 285 / 10000
    let d1 : ℝ := 667 / 10000
    0 < 1 / 4 - (c1 + (sp - 1) / 2) / 2 + d / 2 - (1 + d) * d * (2 * (1 + d1) - 1) / 2 := by
  norm_num

set_option linter.unusedVariables false in
/-- `V(n) > 0` for every `n ≥ 50`. -/
theorem V_pos (lg2pi lGR Ab tg lgs dgs1 AO BO lxs lsd : ℝ)
    (h1 : 1837877 / 10 ^ 6 ≤ lg2pi) (h1' : lg2pi ≤ 1837878 / 10 ^ 6)
    (h2 : -30074 / 10 ^ 6 ≤ lGR) (h2' : lGR ≤ -30073 / 10 ^ 6)
    (h3 : 4044927 / 10 ^ 6 ≤ Ab) (h3' : Ab ≤ 4045801 / 10 ^ 6)
    (h4 : 2955602 / 10 ^ 6 ≤ tg) (h4' : tg ≤ 2955603 / 10 ^ 6)
    (h5 : -15792 / 10 ^ 6 ≤ lgs) (h5' : lgs ≤ -15791 / 10 ^ 6)
    (h6 : -472545 / 10 ^ 6 ≤ dgs1) (h6' : dgs1 ≤ -472544 / 10 ^ 6)
    (h7 : 4282638 / 10 ^ 6 ≤ AO) (h7' : AO ≤ 4282717 / 10 ^ 6)
    (h8 : 25627553 / 10 ^ 6 ≤ BO) (h8' : BO ≤ 25628787 / 10 ^ 6)
    (h9 : -3918029 / 10 ^ 6 ≤ lxs) (h9' : lxs ≤ -3918028 / 10 ^ 6)
    (h10 : -3529750 / 10 ^ 6 ≤ lsd) (h10' : lsd ≤ -3529749 / 10 ^ 6)
    (n : ℝ) (hn : 50 ≤ n) :
    0 < slope lg2pi lGR Ab tg lgs dgs1 AO ∧
      0 < slope lg2pi lGR Ab tg lgs dgs1 AO * n + const0 BO lxs lsd := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hS : 2766 / 10000 < slope lg2pi lGR Ab tg lgs dgs1 AO := by
    unfold slope; norm_num; linarith
  have hK : -13787 / 1000 - 1 / 100 < const0 BO lxs lsd := by
    unfold const0; norm_num; linarith
  refine ⟨by linarith, ?_⟩
  have : slope lg2pi lGR Ab tg lgs dgs1 AO * 50 ≤ slope lg2pi lGR Ab tg lgs dgs1 AO * n :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  have h50 : 0 < slope lg2pi lGR Ab tg lgs dgs1 AO * 50 + const0 BO lxs lsd := by
    unfold slope const0; norm_num; linarith
  linarith

end ReadableRH.CMDegreeBound
