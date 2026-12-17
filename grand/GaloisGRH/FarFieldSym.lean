import Mathlib

/-!
# The window in every degree (Subsection K.5)

The algebraic steps of Lemmas K.17, K.18 and Theorem K.19 of the paper
"Proof of the Grand Riemann Hypothesis": the window of the prime fluid for the symmetric
powers `L(s, Sym^n E)`, which have degree `d = n + 1`. The analytic inputs (Binet's formula,
the Phragmén–Lindelöf theorem, the theorem of Newton and Thorne, Dobner's theorems) enter only
through the identities and inequalities proved here.

* `degree_split`: `2 k + e = n + 1` with `k = ⌊(n+1)/2⌋` factors `Γ_ℂ` and `e = (n+1) mod 2`
  factors `Γ_ℝ`.
* `multichoose_eq_choose`: the number of monomials of degree `k` in `n + 1` variables is
  `C(n + k, n) = d_{n+1}(p^k)` (Lemma K.17(i)).
* `gamma_one_step_norm`, `gamma_two_step_norm`: `|Γ(w+1)| = |w||Γ(w)|` and
  `|Γ(w+2)| = |w+1||w||Γ(w)|`, which give the exact Gamma ratios on `Re s = 0` (Step 2).
* `shift_norm_le`: `|c + iT| ≤ |Q + iT|` for `|c| ≤ Q` (Step 2).
* `kappa_norm`: `|exp(t ℓ₀²/4)| = exp(t (L² - a²)/4)` for `ℓ₀ = L + i a`, the source of
  `κ_{n,t} = e^{t d² π²/64}` with `a = dπ/4` (Step 3).
* `kappa_exponent`: `t (dπ/4)²/4 = t d² π²/64`.
* `stirling_quadratic`: `d σ²/4 + c σ + σ²/8 ≤ B σ²` for `σ ≥ 2`, `B = d/4 + c/2 + 1/8` (Step 1).
* `stirling_unit_interval`: the bound `(3/2) r(2) ≤ 6 B / T` on `[1, 2]` (Step 1).
* `S_lower`: `T ≥ 10⁴ B (Q + μ)²` gives `√(T/(8B)) ≥ 35 (Q + μ)` (proof of Theorem K.19).
* `sq_le_two`: `(S + Q)² ≤ 2 S²` when `Q ≤ (2/5) S`.
* `tail_gauss`: `-σ²/(4t) + σ²/10⁴ ≤ -σ²/(8t)` for `0 < t < 1/2` (Step 3(d)).
-/

namespace GaloisGRH.FarFieldSym

open Complex

/-- `γ_n` has `⌊(n+1)/2⌋` factors `Γ_ℂ` and `(n+1) mod 2` factors `Γ_ℝ`: degree `n + 1`. -/
theorem degree_split (n : ℕ) : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 :=
  Nat.div_add_mod (n + 1) 2

/-- Lemma K.17(i): monomials of degree `k` in `n + 1` variables, `d_{n+1}(p^k) = C(n+k, n)`. -/
theorem multichoose_eq_choose (n k : ℕ) : Nat.multichoose (n + 1) k = (n + k).choose n := by
  rw [Nat.multichoose_eq, show n + 1 + k - 1 = n + k by omega, Nat.choose_symm_add]

/-- Step 2: `|Γ(w+1)| = |w| |Γ(w)|`. -/
theorem gamma_one_step_norm (w : ℂ) (hw : w ≠ 0) :
    ‖Complex.Gamma (w + 1)‖ = ‖w‖ * ‖Complex.Gamma w‖ := by
  rw [Complex.Gamma_add_one _ hw, norm_mul]

/-- Step 2: `|Γ(w+2)| = |w+1| |w| |Γ(w)|`. -/
theorem gamma_two_step_norm (w : ℂ) (hw : w ≠ 0) (hw1 : w + 1 ≠ 0) :
    ‖Complex.Gamma (w + 2)‖ = ‖w + 1‖ * ‖w‖ * ‖Complex.Gamma w‖ := by
  have e : w + 2 = (w + 1) + 1 := by ring
  rw [e, Complex.Gamma_add_one _ hw1, Complex.Gamma_add_one _ hw, norm_mul, norm_mul]
  ring

/-- Step 2: `|c + iT| ≤ |Q + iT|` whenever `|c| ≤ Q`. -/
theorem shift_norm_le (c Q T : ℝ) (h : |c| ≤ Q) :
    ‖(c : ℂ) + T * I‖ ≤ ‖(Q : ℂ) + T * I‖ := by
  have hc : ‖(c : ℂ) + T * I‖ = Real.sqrt (c ^ 2 + T ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  have hQ : ‖(Q : ℂ) + T * I‖ = Real.sqrt (Q ^ 2 + T ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [hc, hQ]
  apply Real.sqrt_le_sqrt
  have h0 : 0 ≤ Q := le_trans (abs_nonneg c) h
  have : c ^ 2 ≤ Q ^ 2 := by
    rw [← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) h 2
  linarith

/-- Step 3: `|exp(t ℓ₀² / 4)| = exp(t (L² - a²)/4)` for `ℓ₀ = L + i a`. -/
theorem kappa_norm (t L a : ℝ) :
    ‖Complex.exp (t * ((L : ℂ) + a * I) ^ 2 / 4)‖ = Real.exp (t * (L ^ 2 - a ^ 2) / 4) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re, Complex.mul_im]

/-- Step 3: with `a = dπ/4`, the loss `κ = e^{t a²/4}` is `e^{t d² π²/64}`. -/
theorem kappa_exponent (t d : ℝ) : t * (d * Real.pi / 4) ^ 2 / 4 = t * d ^ 2 * Real.pi ^ 2 / 64 := by
  ring

/-- Step 1: on `[2, S]`, `d σ²/4 + c σ + σ²/8 ≤ (d/4 + c/2 + 1/8) σ²`. -/
theorem stirling_quadratic (d c σ : ℝ) (hc : 0 ≤ c) (hσ : 2 ≤ σ) :
    d / 4 * σ ^ 2 + c * σ + σ ^ 2 / 8 ≤ (d / 4 + c / 2 + 1 / 8) * σ ^ 2 := by
  have h := mul_nonneg (mul_nonneg hc (by linarith : (0 : ℝ) ≤ σ)) (by linarith : (0 : ℝ) ≤ σ - 2)
  have : c * σ ≤ c / 2 * σ ^ 2 := by nlinarith
  nlinarith

/-- Step 1: on `[1, 2]`, `(3/2) r(2) ≤ 6 B / T` once `T ≥ 10⁴ (d/4) (Q+2)²`. -/
theorem stirling_unit_interval (d c Q T : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (hT : 0 < T)
    (hTb : 10 ^ 4 * (d / 4) * (Q + 2) ^ 2 ≤ T) :
    3 / 2 * ((d + c) / T + d * (2 + Q) ^ 2 / (4 * T ^ 2)) ≤ 6 * (d / 4 + c / 2 + 1 / 8) / T := by
  have key : d * (2 + Q) ^ 2 / (4 * T ^ 2) ≤ 1 / (10 ^ 4 * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : d * (2 + Q) ^ 2 ≤ T / 2500 := by nlinarith [sq_nonneg (Q + 2)]
    nlinarith
  have h1 : 3 / 2 * ((d + c) / T + d * (2 + Q) ^ 2 / (4 * T ^ 2))
      ≤ 3 / 2 * ((d + c) / T + 1 / (10 ^ 4 * T)) := by linarith
  have h2 : 3 / 2 * ((d + c) / T + 1 / (10 ^ 4 * T)) ≤ 6 * (d / 4 + c / 2 + 1 / 8) / T := by
    rw [show 3 / 2 * ((d + c) / T + 1 / (10 ^ 4 * T)) = (3 / 2 * (d + c) + 3 / 2 / 10 ^ 4) / T by
      field_simp]
    apply div_le_div_of_nonneg_right _ hT.le
    nlinarith
  linarith

/-- Proof of Theorem K.19: `T ≥ 10⁴ B (Q + μ)²` gives `S = √(T/(8B)) ≥ 35 (Q + μ)`. -/
theorem S_lower (B T Q μ : ℝ) (hB : 0 < B)
    (hT : 10 ^ 4 * B * (Q + μ) ^ 2 ≤ T) : 35 * (Q + μ) ≤ Real.sqrt (T / (8 * B)) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Q + μ)]

/-- Proof of Theorem K.19: `(S + Q)² ≤ 2 S²` when `0 ≤ Q ≤ (2/5) S`. -/
theorem sq_le_two (S Q : ℝ) (hQ : 0 ≤ Q) (h : Q ≤ 2 / 5 * S) : (S + Q) ^ 2 ≤ 2 * S ^ 2 := by
  nlinarith

/-- Step 3(d): the Gaussian beats the Gamma factor beyond `S`. -/
theorem tail_gauss (t σ : ℝ) (ht : 0 < t) (ht2 : t < 1 / 2) :
    -σ ^ 2 / (4 * t) + σ ^ 2 / 10 ^ 4 ≤ -σ ^ 2 / (8 * t) := by
  have h8 : 1 / 10 ^ 4 ≤ 1 / (8 * t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have e : -σ ^ 2 / (4 * t) + σ ^ 2 / 10 ^ 4 - -σ ^ 2 / (8 * t)
      = σ ^ 2 * (1 / 10 ^ 4 - 1 / (8 * t)) := by
    field_simp
    ring
  have : σ ^ 2 * (1 / 10 ^ 4 - 1 / (8 * t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) (by linarith)
  linarith

end GaloisGRH.FarFieldSym
