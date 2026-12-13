import GaloisGRH.Consequences
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Weight two: the finite statements

Finite and elementary statements behind the section on weight two and the
prime transport appendix: the parity step that rules out an Artin product
for an elliptic curve, the uniqueness of the Frobenius map of a curve with
complex multiplication by `ℤ[i]`, the means of the transport curves, the
dimension count for the powers of `y² = x³ - x`, and the absence of Siegel
zeros.
-/

namespace GaloisGRH

open Real intervalIntegral

/-- **Parity step.** If `a ≠ 0` is an integer, `p` a prime, `k` odd and `c` a
rational number with `p`-adic valuation `0`, then `a² ≠ c · p^k`. -/
theorem sq_ne_mul_prime_pow_odd {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (ha : a ≠ 0)
    {k : ℕ} (hk : Odd k) {c : ℚ} (hc0 : c ≠ 0) (hc : padicValRat p c = 0) :
    (a : ℚ) ^ 2 ≠ c * (p : ℚ) ^ k := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have h1 := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat.mul hc0 (pow_ne_zero _ hp0), padicValRat.pow, hc,
    padicValRat.self hp.out.one_lt] at h1
  obtain ⟨m, rfl⟩ := hk
  have : (2 : ℤ) * padicValRat p (a : ℚ) = 2 * m + 1 := by push_cast at h1; linarith
  omega

/-- **Each Frobenius map serves one prime** (Gaussian case): two elements of `ℤ[i]`
whose difference has norm `0` are equal. -/
theorem gaussian_eq_of_norm_sub_eq_zero {x y : GaussianInt}
    (h : (x - y).norm = 0) : x = y :=
  sub_eq_zero.mp (GaussianInt.norm_eq_zero.mp h)

/-- **Speed of the transport curve without complex multiplication.** The
Sato–Tate mean of `sin θ` is `8 / (3π)`. -/
theorem sato_tate_mean_sin :
    (2 / π) * ∫ x in (0 : ℝ)..π, sin x * sin x ^ 2 = 8 / (3 * π) := by
  have h : (∫ x in (0 : ℝ)..π, sin x * sin x ^ 2) = ∫ x in (0 : ℝ)..π, sin x ^ 3 := by
    congr 1; ext x; ring
  rw [h, integral_sin_pow_three]
  simp only [cos_zero, cos_pi]
  field_simp
  ring

/-- **The transport curve stays on its line without complex multiplication.**
The Sato–Tate mean of `cos θ` is `0`. -/
theorem sato_tate_mean_cos :
    ∫ x in (0 : ℝ)..π, sin x ^ 2 * cos x ^ (2 * 0 + 1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]
  simp [sin_zero, sin_pi]

/-- **Speed with complex multiplication**: half of the primes are inert, with angle
`π/2`; the split angles are uniform on `[0, π]`, where `sin` has mean `2/π`. -/
theorem cm_mean_sin : (1 / π) * ∫ x in (0 : ℝ)..π, sin x = 2 / π := by
  rw [integral_sin, cos_zero, cos_pi]
  ring

/-- **Dimension count on the powers of `y² = x³ - x`.** The pieces
`ψ^a ψ̄^b`, `a + b = 2p`, of `H^{2p}(E₀ⁿ)`, with multiplicities
`C(n,a) C(n,b)`, add up to `dim H^{2p} = C(2n, 2p)`. -/
theorem hodge_pieces_sum (n p : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (2 * p), n.choose ij.1 * n.choose ij.2 =
      (2 * n).choose (2 * p) := by
  rw [two_mul n, Nat.add_choose_eq]

/-- **No Siegel zero.** No Dirichlet `L`-function vanishes at a real point of
`(1/2, 1)`; so theorems that assume a Siegel zero have a false hypothesis. -/
theorem no_siegel_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (h1 : 1 / 2 < σ) (h2 : σ < 1) : χ.LFunction (σ : ℂ) ≠ 0 := by
  apply LFunction_ne_zero_of_half_lt_re χ (by simpa using h1)
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

end GaloisGRH
