import Mathlib

/-!
# The windows of length `log 5` and `log 7` in weight two

The elementary facts behind Lemma Y.13 and Proposition Y.14 of the paper "Proof of the Grand
Riemann Hypothesis" (Weil's inequality for every elliptic curve over ℚ in the longer windows):

* the integers `n ≥ 2` with `log n < log 5` are `2, 3, 4`; those with `log n < log 7` are
  `2, …, 6`, and `6` is not a prime power, so it carries no prime term;
* the Frobenius power sums `s_ν = α^ν + β^ν` satisfy `s_{ν+2} = a s_{ν+1} - p s_ν`, so
  `α² + β² = a² - 2p`: the coefficient at `n = p²` is fixed by `a_p` and the reduction type;
* Hasse's bound and integrality give `|a₅| ≤ 4`;
* the window data at `log 5` take at most `56` values;
* the certificate principle: if `F̂ ≥ 0`, `∫ F̂ q = 0` and `H + q ≥ t`, then `∫ F̂ H ≥ t ∫ F̂`;
* a certificate at one conductor serves every larger conductor with the same window data.
-/

namespace GaloisGRH.WindowFive

open Real MeasureTheory

/-- In a window of length `log 5` the integers `n ≥ 2` with `log n` inside are `2`, `3`, `4`. -/
theorem window_log_five (n : ℕ) (h2 : 2 ≤ n) (h : Real.log n < Real.log 5) :
    n = 2 ∨ n = 3 ∨ n = 4 := by
  have hn : (n : ℝ) < 5 := by
    by_contra hc
    push Not at hc
    have := Real.log_le_log (by norm_num) hc
    linarith
  have : n < 5 := by exact_mod_cast hn
  omega

/-- In a window of length `log 7` the integers `n ≥ 2` with `log n` inside are `2, …, 6`. -/
theorem window_log_seven (n : ℕ) (h2 : 2 ≤ n) (h : Real.log n < Real.log 7) :
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
  have hn : (n : ℝ) < 7 := by
    by_contra hc
    push Not at hc
    have := Real.log_le_log (by norm_num) hc
    linarith
  have : n < 7 := by exact_mod_cast hn
  omega

/-- `6` is not a prime power, so the von Mangoldt function vanishes there and the window of
length `log 7` has the prime powers `2, 3, 4, 5` only. -/
theorem vonMangoldt_six : ArithmeticFunction.vonMangoldt 6 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro h
  obtain ⟨p, k, hp, hk, hpk⟩ := h
  rw [← Nat.prime_iff] at hp
  have hp6 : p ≤ 6 := hpk ▸ Nat.le_self_pow hk.ne' p
  have hk2 : k ≤ 2 := by
    by_contra hc
    push Not at hc
    have h1 : 2 ^ 3 ≤ p ^ k :=
      (Nat.pow_le_pow_right (by norm_num) hc).trans (Nat.pow_le_pow_left hp.two_le k)
    rw [hpk] at h1
    norm_num at h1
  interval_cases p <;> interval_cases k <;> revert hp hpk <;> norm_num

/-- The Frobenius power sums satisfy `s_{ν+2} = a s_{ν+1} - p s_ν`. -/
theorem power_sum_recurrence (α β a p : ℂ) (hs : α + β = a) (hp : α * β = p) (ν : ℕ) :
    α ^ (ν + 2) + β ^ (ν + 2) = a * (α ^ (ν + 1) + β ^ (ν + 1)) - p * (α ^ ν + β ^ ν) := by
  rw [← hs, ← hp]
  ring

/-- The coefficient at `n = p²` for good reduction: `α² + β² = a² - 2p`. -/
theorem frobenius_square (α β a p : ℂ) (hs : α + β = a) (hp : α * β = p) :
    α ^ 2 + β ^ 2 = a ^ 2 - 2 * p := by
  have := power_sum_recurrence α β a p hs hp 0
  simp only [zero_add, pow_one, pow_zero] at this
  rw [this, hs]
  ring

/-- Hasse's bound `a₅² ≤ 20` for an integer trace gives `|a₅| ≤ 4`. -/
theorem abs_le_four_of_sq_le_twenty (a : ℤ) (h : a ^ 2 ≤ 20) : |a| ≤ 4 := by
  by_contra hc
  push Not at hc
  have h5 : (5 : ℤ) ≤ |a| := by omega
  have h25 : (5 : ℤ) ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
  rw [sq_abs] at h25
  linarith

/-- The window data at `log 5`: the trace and type at `2` (good with `|a₂| ≤ 2`, multiplicative
with `a₂ = ±1`, or additive with `a₂ = 0`) and the trace `|a₃| ≤ 3`: at most `56` values. -/
theorem window_five_data_card :
    ((Finset.Icc (-2 : ℤ) 2).card + 2 + 1) * (Finset.Icc (-3 : ℤ) 3).card = 56 := by
  decide

/-- The window data at `log 7`: those at `log 5` and the trace `|a₅| ≤ 4` at `5` (the datum
records `s₅ = a₅` in every reduction type): at most `504` values. -/
theorem window_seven_data_card :
    ((Finset.Icc (-2 : ℤ) 2).card + 2 + 1) * (Finset.Icc (-3 : ℤ) 3).card *
      (Finset.Icc (-4 : ℤ) 4).card = 504 := by
  decide

/-- The certificate principle: if `F̂ ≥ 0`, `∫ F̂ q = 0` (the frequencies of `q` lie outside the
support of `F`) and `H + q ≥ t` everywhere, then `∫ F̂ H ≥ t ∫ F̂`. -/
theorem certificate (Fh H q : ℝ → ℝ) (t : ℝ) (hF : ∀ r, 0 ≤ Fh r)
    (hF1 : Integrable Fh) (hFH : Integrable (fun r => Fh r * H r))
    (hFq : Integrable (fun r => Fh r * q r)) (hq0 : ∫ r, Fh r * q r = 0)
    (hHq : ∀ r, t ≤ H r + q r) :
    t * ∫ r, Fh r ≤ ∫ r, Fh r * H r := by
  have hsum : Integrable (fun r => Fh r * (H r + q r)) := by
    simp only [mul_add]
    exact hFH.add hFq
  have h1 : ∫ r, Fh r * t ≤ ∫ r, Fh r * (H r + q r) :=
    integral_mono (hF1.mul_const t) hsum (fun r => mul_le_mul_of_nonneg_left (hHq r) (hF r))
  have h2 : ∫ r, Fh r * (H r + q r) = ∫ r, Fh r * H r := by
    simp only [mul_add]
    rw [integral_add hFH hFq, hq0, add_zero]
  rw [integral_mul_const, h2] at h1
  linarith

/-- A certificate at one conductor serves every larger conductor with the same window data: the
conductor enters the weight only through the constant `log N`. -/
theorem certificate_mono (H₀ q : ℝ → ℝ) (t : ℝ) (N N' : ℝ) (hN : 0 < N) (hNN : N ≤ N')
    (h : ∀ r, t ≤ Real.log N + H₀ r + q r) : ∀ r, t ≤ Real.log N' + H₀ r + q r := by
  intro r
  have := Real.log_le_log hN hNN
  linarith [h r]

end GaloisGRH.WindowFive
