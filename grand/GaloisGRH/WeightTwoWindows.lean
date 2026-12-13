import Mathlib

/-!
# The first three windows of weight two

Proposition 44.23 of the paper "Proof of the Grand Riemann Hypothesis": Weil's inequality
for the L-function of every elliptic curve over ℚ holds for test functions supported in an
interval of length `log 2`, `log 3` or `log 4`. The analytic estimates use the
following elementary facts.

* In a window of length `log 3` the only prime power is `2` (`window_log_three`); in a window
  of length `log 4` the prime powers are `2` and `3` (`window_log_four`).
* Hasse's bounds `a₂² ≤ 8`, `a₃² ≤ 12` and integrality give `|a₂| ≤ 2`, `|a₃| ≤ 3`
  (`abs_le_two_of_sq_le_eight`, `abs_le_three_of_sq_le_twelve`).
* The wall potential at the edge of the overlap region is `log 6`
  (`wall_potential_at_shift`), and `log 6 - log 2 = log 3` (`log_six_sub_log_two`).
* The overlap term is bounded by the two edge masses (`two_mul_abs_le_sq_add_sq`).
* Proposition 44.25: the constant of the first window increases with the weight, because
  `1 - e^{-u} - u e^{-u} > 0` for `u > 0` (`one_sub_exp_neg_sub_mul_pos`).
-/

namespace GaloisGRH

open Real

/-- In a window of length `log 3` the only integer `n ≥ 2` with `log n` inside is `n = 2`. -/
theorem window_log_three (n : ℕ) (h2 : 2 ≤ n) (h : Real.log n < Real.log 3) : n = 2 := by
  have hn : (n : ℝ) < 3 := by
    by_contra hc
    push Not at hc
    have := Real.log_le_log (by norm_num) hc
    linarith
  have : n < 3 := by exact_mod_cast hn
  omega

/-- In a window of length `log 4` the integers `n ≥ 2` with `log n` inside are `2` and `3`. -/
theorem window_log_four (n : ℕ) (h2 : 2 ≤ n) (h : Real.log n < Real.log 4) : n = 2 ∨ n = 3 := by
  have hn : (n : ℝ) < 4 := by
    by_contra hc
    push Not at hc
    have := Real.log_le_log (by norm_num) hc
    linarith
  have : n < 4 := by exact_mod_cast hn
  omega

/-- Hasse's bound `a₃² ≤ 12` for an integer trace gives `|a₃| ≤ 3`. -/
theorem abs_le_three_of_sq_le_twelve (a : ℤ) (h : a ^ 2 ≤ 12) : |a| ≤ 3 := by
  by_contra hc
  push Not at hc
  have h4 : (4 : ℤ) ≤ |a| := by omega
  have h16 : (4 : ℤ) ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
  rw [sq_abs] at h16
  linarith

/-- Hasse's bound `a₂² ≤ 8` for an integer trace gives `|a₂| ≤ 2`. -/
theorem abs_le_two_of_sq_le_eight (a : ℤ) (h : a ^ 2 ≤ 8) : |a| ≤ 2 := by
  by_contra hc
  push Not at hc
  have h3 : (3 : ℤ) ≤ |a| := by omega
  have h9 : (3 : ℤ) ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
  rw [sq_abs] at h9
  linarith

/-- The wall potential `V(x) = -log(1 - e^{-(a-x)}) - log(1 - e^{-(a+x)})` at
`a = (log 3)/2`, `x = log 2 - a`, where `a - x = log 3 - log 2` and `a + x = log 2`. -/
theorem wall_potential_at_shift :
    -Real.log (1 - Real.exp (-(Real.log 3 - Real.log 2)))
      - Real.log (1 - Real.exp (-Real.log 2)) = Real.log 6 := by
  have e1 : Real.exp (-(Real.log 3 - Real.log 2)) = 2 / 3 := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [e1, e2]
  have h1 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, one_div, one_div, Real.log_inv, Real.log_inv]
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- `log 6 - log 2 = log 3`: the edge coefficient after the prime `2` is removed. -/
theorem log_six_sub_log_two : Real.log 6 - Real.log 2 = Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- `2|xy| ≤ x² + y²`, used for the overlap term `|F(log 2)|`. -/
theorem two_mul_abs_le_sq_add_sq (x y : ℝ) : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

/-- `1 - e^{-u} - u e^{-u} > 0` for `u > 0`, equivalently `e^u > 1 + u`: the derivative in
the weight of the first-window constant of Proposition 44.25 is a sum of such terms. -/
theorem one_sub_exp_neg_sub_mul_pos (u : ℝ) (hu : 0 < u) :
    0 < 1 - Real.exp (-u) - u * Real.exp (-u) := by
  have h := Real.add_one_lt_exp (ne_of_gt hu)
  have he : 0 < Real.exp (-u) := Real.exp_pos _
  have h2 : (u + 1) * Real.exp (-u) < Real.exp u * Real.exp (-u) := mul_lt_mul_of_pos_right h he
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

end GaloisGRH
