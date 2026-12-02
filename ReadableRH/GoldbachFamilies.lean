/-
Goldbach numbers in short intervals, and families of number fields.

This file checks the finite steps of three statements of the paper:

* Corollary "Goldbach numbers in short intervals" (Subsection "Additive
  problems"): every interval (x, x + 197 (log x)^2], x ≥ 2, contains an even
  integer that is the sum of two odd primes. The analytic input (Selberg's
  integral in the explicit form of Chirre and Hagen) is not formalised; the
  pairing of the grid intervals, the two properties of
  g(u) = u^2 (1 - u/x), its integral over [0, x/2], the bound δ < 10^(-13)
  and the final numerical contradiction are checked here.
* Theorem "The generalized Brauer–Siegel theorem": Minkowski's inequality
  g(K) ≥ n/5 in the form of its arithmetic step.
* Theorem "Families of totally real and CM fields", part (ii): the two
  linear-programming bounds and the comparison log 2 · B < log 2π · A.
-/
import Mathlib

namespace ReadableRH.GoldbachFamilies

open Real

/-! ### Goldbach numbers in short intervals -/

/-- If `p` lies in `G_k = (x/2 + k h/2, x/2 + (k+1) h/2]` and `q` in `G_{-k}`,
then `x < p + q ≤ x + h`. -/
theorem pair_sum {x h k p q : ℝ}
    (hp : x / 2 + k * h / 2 < p ∧ p ≤ x / 2 + (k + 1) * h / 2)
    (hq : x / 2 + (-k) * h / 2 < q ∧ q ≤ x / 2 + (-k + 1) * h / 2) :
    x < p + q ∧ p + q ≤ x + h := by
  have e1 : (-k) * h = -(k * h) := by ring
  have e2 : (k + 1) * h = k * h + h := by ring
  have e3 : (-k + 1) * h = -(k * h) + h := by ring
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- The grid intervals with index `0 ≤ k < K`, `K = ⌊(1-2a)x/h⌋`, lie in
`[ax + h/2, (1-a)x]`, and `x/2 - K h/2 < ax + h/2`. -/
theorem grid_bounds {x h a K : ℝ} (hh : 0 < h)
    (hK1 : K ≤ (1 - 2 * a) * x / h) (hK2 : (1 - 2 * a) * x / h - 1 < K) :
    a * x + h / 2 ≤ x / 2 - (K - 1) * h / 2 ∧
      x / 2 + K * h / 2 ≤ (1 - a) * x ∧
      x / 2 - K * h / 2 < a * x + h / 2 := by
  have h1 : K * h ≤ (1 - 2 * a) * x := (le_div_iff₀ hh).mp hK1
  have h2 : (1 - 2 * a) * x - h < K * h := by
    have := (sub_lt_iff_lt_add).mp hK2
    have h3 : (1 - 2 * a) * x / h < K + 1 := by linarith
    have h4 := (div_lt_iff₀ hh).mp h3
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The weight `g(u) = u^2 (1 - u/x)`. -/
noncomputable def g (x u : ℝ) : ℝ := u ^ 2 * (1 - u / x)

/-- `g(x-u) - g(u) = u (x-u) (x-2u) / x`. -/
theorem g_mirror_identity {x u : ℝ} (hx : 0 < x) :
    g x (x - u) - g x u = u * (x - u) * (x - 2 * u) / x := by
  unfold g
  field_simp
  ring

/-- The mirror inequality `g(u) ≤ g(x-u)` for `0 ≤ u ≤ x/2`. -/
theorem g_mirror {x u : ℝ} (hx : 0 < x) (hu0 : 0 ≤ u) (hu : u ≤ x / 2) :
    g x u ≤ g x (x - u) := by
  have key := g_mirror_identity (u := u) hx
  have hnn : 0 ≤ u * (x - u) * (x - 2 * u) / x := by
    apply div_nonneg _ hx.le
    apply mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
  linarith

/-- `g` increases on `[0, x/2]`. -/
theorem g_mono {x u v : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ x / 2) :
    g x u ≤ g x v := by
  have hid : g x v - g x u = (v - u) * (x * (u + v) - (u ^ 2 + u * v + v ^ 2)) / x := by
    unfold g
    field_simp
    ring
  have hq : u ^ 2 + u * v + v ^ 2 ≤ x * (u + v) := by
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ x / 2 by linarith) hu,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ u by linarith),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ v by linarith)]
  have hnn : 0 ≤ (v - u) * (x * (u + v) - (u ^ 2 + u * v + v ^ 2)) / x := by
    apply div_nonneg _ hx.le
    exact mul_nonneg (by linarith) (by linarith)
  linarith

/-- `∫_0^{x/2} g(u) du = 5 x^3 / 192`. -/
theorem g_integral {x : ℝ} (hx : 0 < x) :
    ∫ u in (0 : ℝ)..(x / 2), g x u = 5 / 192 * x ^ 3 := by
  have hfun : (fun u => g x u) = fun u => u ^ 2 - x⁻¹ * u ^ 3 := by
    funext u
    unfold g
    field_simp
  rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  · field_simp
    push_cast
    ring
  · exact (continuous_pow 2).intervalIntegrable _ _
  · exact ((continuous_pow 3).const_smul x⁻¹).intervalIntegrable _ _

/-- `log (2 · 10^18) < 42.15`. -/
theorem log_two_e18_lt : log (2 * 10 ^ 18) < 42.15 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have hsplit : (42.15 : ℝ) = (42 : ℕ) * 1 + 0.15 := by norm_num
  rw [hsplit, exp_add, exp_nat_mul]
  have he : (2.7182818283 : ℝ) < exp 1 := exp_one_gt_d9
  have hq : (1 + 0.15 + 0.15 ^ 2 / 2 : ℝ) ≤ exp 0.15 :=
    quadratic_le_exp_of_nonneg (by norm_num)
  have hp : (2.7182818283 : ℝ) ^ 42 < exp 1 ^ 42 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < exp 1 ^ 42 := by positivity
  calc (2 * 10 ^ 18 : ℝ) < 2.7182818283 ^ 42 * (1 + 0.15 + 0.15 ^ 2 / 2) := by norm_num
    _ ≤ exp 1 ^ 42 * (1 + 0.15 + 0.15 ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_right hp.le (by norm_num)
    _ ≤ exp 1 ^ 42 * exp 0.15 := mul_le_mul_of_nonneg_left hq hpos.le

/-- For `x ≥ 2 · 10^18`, `197 (log x)^2 < 2 · 10^(-13) x`; that is,
`δ = h/(2x) < 10^(-13)` for `h = 197 (log x)^2`. -/
theorem h_lt {x : ℝ} (hx : 2 * 10 ^ 18 ≤ x) :
    197 * (log x) ^ 2 < 2 / 10 ^ 13 * x := by
  have hc0 : (0 : ℝ) < 2 * 10 ^ 18 := by norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (x / (2 * 10 ^ 18)) := ⟨_, rfl⟩
  have hxc : 1 ≤ x / (2 * 10 ^ 18) := (one_le_div hc0).mpr hx
  have hs2 : s ^ 2 = x / (2 * 10 ^ 18) := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hxc
  have hspos : 0 < s := by linarith
  have hxeq : x = 2 * 10 ^ 18 * s ^ 2 := by rw [hs2]; field_simp
  have hlogx : log x = log (2 * 10 ^ 18) + 2 * log s := by
    rw [hxeq, log_mul hc0.ne' (by positivity), log_pow]
    push_cast; ring
  have hls : log s ≤ s - 1 := log_le_sub_one_of_pos hspos
  have hlc : log (2 * 10 ^ 18) < 4215 / 100 := by
    have h := log_two_e18_lt
    have e : (42.15 : ℝ) = 4215 / 100 := by norm_num
    rw [e] at h; exact h
  have hlx0 : 0 ≤ log x := log_nonneg (by linarith)
  have hlx : log x ≤ 4215 / 100 * s := by
    have h1 : log x ≤ 4215 / 100 + 2 * (s - 1) := by
      rw [hlogx]; linarith
    have h2 : 4215 / 100 + 2 * (s - 1) ≤ 4215 / 100 * s := by linarith
    exact h1.trans h2
  have hsq : (log x) ^ 2 ≤ (4215 / 100 * s) ^ 2 := pow_le_pow_left₀ hlx0 hlx 2
  have hfin : 197 * (4215 / 100 * s) ^ 2 < 2 / 10 ^ 13 * x := by
    rw [hxeq]
    nlinarith [sq_nonneg s, hs1]
  linarith

/-- For small `x`, `h = 197 (log x)^2 ≥ 197 (log 2)^2 > 94`. -/
theorem small_h : (94 : ℝ) < 197 * (log 2) ^ 2 := by
  have := log_two_gt_d9
  nlinarith

/-- The final numerical contradiction, with `a = 10^(-13)` and `δ < a`. -/
theorem final_ineq {δ : ℝ} (hδ : δ < 1 / 10 ^ 13) :
    2.5571 * (1 + δ) < 98.5 * (5 / 192 - 8 * (1 / 10 ^ 13) ^ 3 / 3) := by
  have : (2.5571 : ℝ) * (1 + 1 / 10 ^ 13) < 98.5 * (5 / 192 - 8 * (1 / 10 ^ 13) ^ 3 / 3) := by
    norm_num
  nlinarith

/-! ### Families of number fields -/

/-- The arithmetic step of Minkowski's inequality `g(K) ≥ n/5`:
`n (1 + ½ log(π/4)) - 1 - ½ log n ≥ n/5` for every integer `n ≥ 2`. -/
theorem minkowski_step (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / 5 ≤ n * (1 + log (π / 4) / 2) - 1 - log n / 2 := by
  -- `log (π/4) ≥ -1/4`
  have hpi : (3.14 : ℝ) < π := pi_gt_d2
  have hq : (1 + 1 / 4 + (1 / 4) ^ 2 / 2 : ℝ) ≤ exp (1 / 4) :=
    quadratic_le_exp_of_nonneg (by norm_num)
  have hlog : -(1 / 4 : ℝ) ≤ log (π / 4) := by
    rw [le_log_iff_exp_le (by positivity), exp_neg]
    have hpos : 0 < exp (1 / 4 : ℝ) := exp_pos _
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have hn2 : n = 2 := by omega
    subst hn2
    have := log_two_lt_d9
    push_cast
    nlinarith
  · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hl : log (n : ℝ) ≤ n - 1 := log_le_sub_one_of_pos (by linarith)
    nlinarith

/-- The linear-programming bound of part (ii): if `A φ_R + B φ_C ≤ 1` with
`φ_R ≥ 0`, `l₂π ≥ 0` and `l₂ B ≤ l₂π A`, then `φ_R l₂ + φ_C l₂π ≤ l₂π / B`. -/
theorem lp_bound {A B l2 l2pi φR φC : ℝ} (hB : 0 < B) (hR : 0 ≤ φR)
    (hl : 0 ≤ l2pi) (h : A * φR + B * φC ≤ 1) (hcmp : l2 * B ≤ l2pi * A) :
    φR * l2 + φC * l2pi ≤ l2pi / B := by
  rw [le_div_iff₀ hB]
  nlinarith [mul_le_mul_of_nonneg_left hcmp hR, mul_le_mul_of_nonneg_left h hl]

/-- The totally real case `φ_C = 0`: `A φ_R ≤ 1` gives `φ_R l₂ ≤ l₂ / A`. -/
theorem lp_bound_real {A l2 φR : ℝ} (hA : 0 < A) (hl : 0 ≤ l2)
    (h : A * φR ≤ 1) : φR * l2 ≤ l2 / A := by
  rw [le_div_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_left h hl]

/-- `log 2 · B < log 2π · A` for `A = log √(8π) + π/4 + γ/2` and
`B = log 8π + γ`, where `γ` is Euler's constant. -/
theorem constants_cmp :
    log 2 * (log (8 * π) + eulerMascheroniConstant) <
      log (2 * π) * (log (Real.sqrt (8 * π)) + π / 4 + eulerMascheroniConstant / 2) := by
  have hpi1 : (3.14 : ℝ) < π := pi_gt_d2
  have hpi2 : π < (3.15 : ℝ) := pi_lt_d2
  have hg1 : (1 / 2 : ℝ) < eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant
  have hg2 : eulerMascheroniConstant < (2 / 3 : ℝ) := eulerMascheroniConstant_lt_two_thirds
  have hl1 := log_two_gt_d9
  have hl2 := log_two_lt_d9
  have hpipos : 0 < π := pi_pos
  -- `1 < log π < 1.2`
  have hlp1 : (1 : ℝ) < log π := by
    rw [lt_log_iff_exp_lt hpipos]
    have := exp_one_lt_d9
    linarith
  have hlp2 : log π < (1.2 : ℝ) := by
    rw [log_lt_iff_lt_exp hpipos]
    have hs : (1.2 : ℝ) = 1 + 0.2 := by norm_num
    rw [hs, exp_add]
    have he := exp_one_gt_d9
    have h02 : (0.2 : ℝ) + 1 ≤ exp 0.2 := add_one_le_exp 0.2
    have hpos : (0 : ℝ) < exp 1 := exp_pos 1
    nlinarith
  have h8 : log (8 * π) = 3 * log 2 + log π := by
    rw [log_mul (by norm_num) hpipos.ne']
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, log_pow]
    push_cast; ring
  have h2 : log (2 * π) = log 2 + log π := log_mul (by norm_num) hpipos.ne'
  have hsq : log (Real.sqrt (8 * π)) = log (8 * π) / 2 := log_sqrt (by positivity)
  rw [hsq, h8, h2]
  nlinarith [mul_pos (show (0 : ℝ) < log 2 by linarith) (show (0 : ℝ) < log π by linarith)]

end ReadableRH.GoldbachFamilies
