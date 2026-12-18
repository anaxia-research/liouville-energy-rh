import Mathlib

/-!
# The Hodge matrix and `GL(n+1)*` (Subsection K.8)

The algebraic steps of Definition K.35, Theorem K.37, Propositions K.38 and K.40 and
Corollaries K.39 and K.41 of the paper. A Hodge matrix fixes the Gamma factor, the Gamma
factor fixes the constants, and the constants fix both the window of the prime fluid and the
sealed length of the cancellation matrix. The analytic inputs (the explicit formula, the
bound `ψ(u) < 1.03883 u` of Rosser and Schoenfeld, Deligne's bound) enter only through the
identities and inequalities proved here.

* `gammaC_split`: `Γ_ℝ(s) Γ_ℝ(s+1) = Γ_ℂ(s)` (proof of Theorem K.37(i)).
* `gamma_add`: the Gamma factor of a sum of Hodge matrices is the product (Definition K.35).
* `stirling_degree`: `(k + e/2)x²/(2T²) = d x²/(4T²)` when `d = 2k + e` (Theorem K.37(ii)).
* `euler_factor_unit`: `(1 - αX)(1 - ᾱX) = 1 - 2 Re(α) X + X²` for `|α| = 1` (Proposition K.38(b)).
* `box_from_L`: `L = log(√q (T/2π)^(d/2))` gives `2T = 4π (e^L/√q)^(2/d)` (Corollary K.39).
* `half_integral`: `½ ∫₁^Y u^(-1/2) du = √Y - 1` (Proposition K.40(iii)).
* `partial_summation`: `a√Y + a(√Y - 1) < 2a√Y` for `a > 0` (Proposition K.40(iii)).
* `prime_constant`: `2 · (2 · 1.03883) < 4.16` (Proposition K.40(iii)).
* `sealed_iff`: `0 < a - b e^(ℓ/2)` exactly when `ℓ < 2 log(a/b)` (Proposition K.40(iv)).
* `cinf_weight_two`: `3.1083 + 1.7220 < 4.831` (Corollary K.41).
* `ec_sealed_pos`: `log N > 4.831 + 8.32` gives `2 log((log N - 4.831)/8.32) > 0` (Corollary K.41).
* `exp_13_151`: `e^13.151 < 520000`.
* `ec_threshold`: `N ≥ 520000` gives `log N > 4.831 + 8.32` (Corollary K.41).
-/

namespace GaloisGRH.HodgeWindow

open Real

/-- Proof of Theorem K.37(i): `Γ_ℂ(s) = Γ_ℝ(s) Γ_ℝ(s+1)`, so every factor `Γ_ℂ(s+κ)` is a pair
of factors `Γ_ℝ`. -/
theorem gammaC_split (s : ℂ) : Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) = Complex.Gammaℂ s :=
  Complex.Gammaℝ_mul_Gammaℝ_add_one s

/-- Definition K.35: Hodge matrices add, and the Gamma factor of the sum is the product. -/
theorem gamma_add {M : Type*} [CommMonoid M] (f : ℝ → M) (K K' : Multiset ℝ) :
    ((K + K').map f).prod = (K.map f).prod * (K'.map f).prod := by
  rw [Multiset.map_add, Multiset.prod_add]

/-- Proof of Theorem K.37(ii): with `d = 2k + e`, `(k + e/2)x²/(2T²) = d x²/(4T²)`. -/
theorem stirling_degree (k e d x T : ℝ) (hd : d = 2 * k + e) (hT : T ≠ 0) :
    (k + e / 2) * x ^ 2 / (2 * T ^ 2) = d * x ^ 2 / (4 * T ^ 2) := by
  subst hd; field_simp; ring

/-- Proposition K.38(b): for `|α| = 1` the Euler factor `(1 - αX)(1 - ᾱX)` has real
coefficients, `1 - 2 Re(α) X + X²`. -/
theorem euler_factor_unit (α : ℂ) (hα : ‖α‖ = 1) (X : ℝ) :
    (1 - α * X) * (1 - (starRingEnd ℂ) α * X) = 1 - 2 * (α.re : ℂ) * X + (X : ℂ) ^ 2 := by
  have h1 : α * (starRingEnd ℂ) α = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; norm_num
  have h2 : α + (starRingEnd ℂ) α = 2 * (α.re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have e : (1 - α * X) * (1 - (starRingEnd ℂ) α * X)
      = 1 - (α + (starRingEnd ℂ) α) * X + (α * (starRingEnd ℂ) α) * (X : ℂ) ^ 2 := by ring
  rw [e, h1, h2]; ring

/-- Corollary K.39: `L = log(√q (T/2π)^(d/2))` gives `2T = 4π (e^L/√q)^(2/d)`. -/
theorem box_from_L (q T d : ℝ) (hq : 0 < q) (hT : 0 < T) (hd : 0 < d) :
    2 * T = 4 * π * (exp (log (√q * (T / (2 * π)) ^ (d / 2))) / √q) ^ (2 / d) := by
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  have hb : 0 < T / (2 * π) := by positivity
  rw [exp_log (by positivity), mul_div_cancel_left₀ _ hsq.ne', ← rpow_mul hb.le,
    show d / 2 * (2 / d) = 1 by field_simp, rpow_one]
  field_simp; ring

/-- Proposition K.40(iii): `½ ∫₁^Y u^(-1/2) du = √Y - 1`. -/
theorem half_integral (Y : ℝ) :
    (1 / 2) * ∫ u in (1 : ℝ)..Y, u ^ (-(1 / 2 : ℝ)) = √Y - 1 := by
  rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num
  ring

/-- Proposition K.40(iii): the two terms of the partial summation, `a√Y` and `a(√Y - 1)`, add to
less than `2a√Y`. -/
theorem partial_summation (a Y : ℝ) (ha : 0 < a) : a * √Y + a * (√Y - 1) < 2 * a * √Y := by
  nlinarith

/-- Proposition K.40(iii): the prime term is at most `2d · 2.07766 < 4.16 d`. -/
theorem prime_constant : 2 * (2 * (1.03883 : ℝ)) < 4.16 := by norm_num

/-- Proposition K.40(iv): `0 < a - b e^(ℓ/2)` exactly when `ℓ < 2 log(a/b)`. -/
theorem sealed_iff (a b ℓ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < a - b * exp (ℓ / 2) ↔ ℓ < 2 * log (a / b) := by
  have hab : 0 < a / b := div_pos ha hb
  rw [sub_pos, ← lt_div_iff₀' hb, ← lt_log_iff_exp_lt hab]
  constructor <;> intro h <;> linarith

/-- Corollary K.41: for weight two, `c^∞ = (log π - ψ(1/2)) + (log π - ψ(1)) < 3.1083 + 1.7220 < 4.831`. -/
theorem cinf_weight_two : (3.1083 : ℝ) + 1.7220 < 4.831 := by norm_num

/-- Corollary K.41: the sealed length `2 log((log N - 4.831)/8.32)` is positive once
`log N > 4.831 + 8.32`. -/
theorem ec_sealed_pos (N : ℝ) (h : 4.831 + 8.32 < log N) :
    0 < 2 * log ((log N - 4.831) / 8.32) := by
  have h1 : 1 < (log N - 4.831) / 8.32 := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have := Real.log_pos h1
  linarith

/-- `e^13.151 < 520000`. -/
theorem exp_13_151 : exp 13.151 < 520000 := by
  have h1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : exp 0.0755 < 1 / (1 - 0.0755) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have e : exp 13.151 = exp 1 ^ 13 * exp 0.0755 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have p1 : exp 1 ^ 13 < (2.7182818286 : ℝ) ^ 13 :=
    pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
  have p2 : exp 0.0755 ^ 2 < (1 / (1 - 0.0755) : ℝ) ^ 2 :=
    pow_lt_pow_left₀ h2 (exp_pos _).le (by norm_num)
  calc exp 1 ^ 13 * exp 0.0755 ^ 2 < (2.7182818286 : ℝ) ^ 13 * (1 / (1 - 0.0755)) ^ 2 :=
        mul_lt_mul'' p1 p2 (by positivity) (by positivity)
    _ < 520000 := by norm_num

/-- Corollary K.41: for an elliptic curve of conductor `N ≥ 520000`, `log N > 4.831 + 8.32`, so
the sealed length is positive. -/
theorem ec_threshold (N : ℝ) (hN : 520000 ≤ N) : 4.831 + 8.32 < log N := by
  have h1 : (13.151 : ℝ) < log 520000 := (lt_log_iff_exp_lt (by norm_num)).mpr exp_13_151
  have h2 : log 520000 ≤ log N := log_le_log (by norm_num) hN
  norm_num at h1 ⊢
  linarith

end GaloisGRH.HodgeWindow
