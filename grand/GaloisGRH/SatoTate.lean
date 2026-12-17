import Mathlib

/-!
# The Sato--Tate measure and the explicit bound for `11a1` (Corollary 24.18, Remark 24.19)

* `st_cdf`: `μ_ST([0, θ]) = (2/π) ∫₀^θ sin² = (θ - sin θ cos θ)/π`, the distribution function used
  for the deviation of Remark 24.19 and Figure 26(c).
* `st_total`: `μ_ST([0, π]) = 1`.
* `ratio_antitone`: `log(cL)/√L` decreases on `L ≥ L₀` once `log(c L₀) ≥ 2`.
* `hijts_11a1_e7`, `hijts_11a1_e8`: for `11a1` (`(k - 1)N = 11`) the bound
  `58.1 log(11 log x)/√(log x)` of Corollary 24.18 is below `0.35` once `log x ≥ 10⁷` and below
  `0.13` once `log x ≥ 10⁸` (Remark 24.19).
-/

namespace GaloisGRH.SatoTate

open Real intervalIntegral

/-- The Sato--Tate distribution function. -/
theorem st_cdf (θ : ℝ) :
    ∫ x in (0 : ℝ)..θ, (2 / π) * sin x ^ 2 = (θ - sin θ * cos θ) / π := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp
  field_simp
  ring

/-- The Sato--Tate measure is a probability measure on `[0, π]`. -/
theorem st_total : ∫ x in (0 : ℝ)..π, (2 / π) * sin x ^ 2 = 1 := by
  rw [st_cdf]; simp [Real.pi_ne_zero]

/-- `log(c L)/√L` is non-increasing on `L ≥ L₀` once `log(c L₀) ≥ 2`. -/
theorem ratio_antitone {c L₀ L : ℝ} (hc : 0 < c) (hL₀ : 0 < L₀) (hL : L₀ ≤ L)
    (h2 : 2 ≤ Real.log (c * L₀)) :
    Real.log (c * L) / Real.sqrt L ≤ Real.log (c * L₀) / Real.sqrt L₀ := by
  obtain ⟨u, hu1, rfl⟩ : ∃ u, 1 ≤ u ∧ L = L₀ * u :=
    ⟨L / L₀, by rw [le_div_iff₀ hL₀]; linarith, by field_simp [hL₀.ne']⟩
  have hu0 : 0 < u := by linarith
  have hsu : 1 ≤ Real.sqrt u := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu1
  have hlogu : Real.log u ≤ 2 * (Real.sqrt u - 1) := by
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have h2' : Real.log u = 2 * Real.log (Real.sqrt u) := by
      conv_lhs => rw [← Real.sq_sqrt hu0.le]
      rw [Real.log_pow]; norm_num
    linarith
  have hlog : Real.log (c * (L₀ * u)) = Real.log (c * L₀) + Real.log u := by
    rw [← mul_assoc, Real.log_mul (by positivity) hu0.ne']
  have hsL : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have key : Real.log (c * L₀) + Real.log u ≤ Real.log (c * L₀) * Real.sqrt u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hsu)]
  rw [hlog, Real.sqrt_mul hL₀.le, div_le_div_iff₀ (by positivity) hsL]
  nlinarith [mul_le_mul_of_nonneg_right key hsL.le]

private lemma log_le_of_le_two_pow {y : ℝ} {k : ℕ} (hy : 0 < y) (h : y ≤ 2 ^ k) :
    Real.log y ≤ k * Real.log 2 := by
  calc Real.log y ≤ Real.log (2 ^ k) := Real.log_le_log hy h
    _ = k * Real.log 2 := by rw [Real.log_pow]

private lemma two_le_log {y : ℝ} (hy : 8 ≤ y) : 2 ≤ Real.log y := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_le_log (by norm_num) hy
  linarith [Real.log_two_gt_d9]

/-- Remark 24.19: for `11a1` the bound of Corollary 24.18 is below `0.35` once `log x ≥ 10⁷`. -/
theorem hijts_11a1_e7 {L : ℝ} (hL : 10 ^ 7 ≤ L) :
    58.1 * Real.log (11 * L) / Real.sqrt L < 0.35 := by
  have hr := ratio_antitone (c := 11) (L₀ := 10 ^ 7) (by norm_num) (by norm_num) hL
    (two_le_log (by norm_num))
  have hA : Real.log (11 * 10 ^ 7) ≤ 27 * Real.log 2 := by
    have := log_le_of_le_two_pow (y := 11 * 10 ^ 7) (k := 27) (by norm_num) (by norm_num)
    exact_mod_cast this
  have hs : (3162 : ℝ) ≤ Real.sqrt (10 ^ 7) := by
    calc (3162 : ℝ) = Real.sqrt (3162 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (10 ^ 7) := Real.sqrt_le_sqrt (by norm_num)
  have hl0 : 0 ≤ Real.log (11 * 10 ^ 7) := Real.log_nonneg (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : Real.log (11 * 10 ^ 7) / Real.sqrt (10 ^ 7) ≤ 27 * Real.log 2 / 3162 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hA hs (by norm_num) (by positivity)]
  have hlt := Real.log_two_lt_d9
  calc 58.1 * Real.log (11 * L) / Real.sqrt L = 58.1 * (Real.log (11 * L) / Real.sqrt L) := by ring
    _ ≤ 58.1 * (27 * Real.log 2 / 3162) := mul_le_mul_of_nonneg_left (hr.trans hq) (by norm_num)
    _ < 0.35 := by linarith

/-- Remark 24.19: for `11a1` the bound of Corollary 24.18 is below `0.13` once `log x ≥ 10⁸`. -/
theorem hijts_11a1_e8 {L : ℝ} (hL : 10 ^ 8 ≤ L) :
    58.1 * Real.log (11 * L) / Real.sqrt L < 0.13 := by
  have hr := ratio_antitone (c := 11) (L₀ := 10 ^ 8) (by norm_num) (by norm_num) hL
    (two_le_log (by norm_num))
  have hA : Real.log (11 * 10 ^ 8) ≤ 31 * Real.log 2 := by
    have := log_le_of_le_two_pow (y := 11 * 10 ^ 8) (k := 31) (by norm_num) (by norm_num)
    exact_mod_cast this
  have hs : Real.sqrt (10 ^ 8) = 10 ^ 4 := by
    rw [show (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt := Real.log_two_lt_d9
  calc 58.1 * Real.log (11 * L) / Real.sqrt L = 58.1 * (Real.log (11 * L) / Real.sqrt L) := by ring
    _ ≤ 58.1 * (31 * Real.log 2 / 10 ^ 4) := by
        refine mul_le_mul_of_nonneg_left (hr.trans ?_) (by norm_num)
        rw [hs]
        exact div_le_div_of_nonneg_right hA (by norm_num)
    _ < 0.13 := by linarith

end GaloisGRH.SatoTate
