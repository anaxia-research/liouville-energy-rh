import Mathlib

/-!
# Values of the zeta function and full-period primes (Remark 48.2)

Small checks for the section on values at the integers and for the remark on
decimal expansions after Artin's primitive root conjecture.
-/

namespace GaloisGRH.ZetaValues

open Complex

/-- Euler's value `ζ(2) = π²/6`. -/
theorem zeta_two : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

/-- `ζ(0) = -1/2`. -/
theorem zeta_zero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-- The trivial zeros `ζ(-2(n+1)) = 0`. -/
theorem zeta_trivial_zero (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

/-- The decimal period predicate: `10` has order exactly `p - 1` modulo `p`,
stated with natural-number arithmetic. -/
def FullPeriod (p : ℕ) : Prop :=
  10 ^ (p - 1) % p = 1 ∧ ∀ k ∈ Finset.range (p - 1), 0 < k → 10 ^ k % p ≠ 1

instance (p : ℕ) : Decidable (FullPeriod p) := by
  unfold FullPeriod; infer_instance

/-- From the arithmetic predicate to the multiplicative order in `ZMod p`. -/
theorem orderOf_ten {p : ℕ} (hp : 2 < p) (h : FullPeriod p) :
    orderOf (10 : ZMod p) = p - 1 := by
  have hp1 : 1 < p := by omega
  have key : ∀ k : ℕ, (10 : ZMod p) ^ k = 1 ↔ 10 ^ k % p = 1 := by
    intro k
    have : ((10 : ZMod p)) ^ k = ((10 ^ k : ℕ) : ZMod p) := by push_cast; rfl
    rw [this, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp,
      ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]
  rw [orderOf_eq_iff (by omega)]
  refine ⟨(key _).2 h.1, fun m hm hm0 => ?_⟩
  rw [Ne, key]
  exact h.2 m (Finset.mem_range.2 hm) hm0

/-- The primes below `100` whose reciprocal has the full decimal period
`p - 1`: `7, 17, 19, 23, 29, 47, 59, 61, 97`. -/
theorem fullPeriod_primes :
    FullPeriod 7 ∧ FullPeriod 17 ∧ FullPeriod 19 ∧ FullPeriod 23 ∧ FullPeriod 29 ∧
      FullPeriod 47 ∧ FullPeriod 59 ∧ FullPeriod 61 ∧ FullPeriod 97 := by
  decide

/-- The other odd primes below `100` other than `5` do not have full period. -/
theorem not_fullPeriod_primes :
    ¬ FullPeriod 3 ∧ ¬ FullPeriod 11 ∧ ¬ FullPeriod 13 ∧ ¬ FullPeriod 31 ∧
      ¬ FullPeriod 37 ∧ ¬ FullPeriod 41 ∧ ¬ FullPeriod 43 ∧ ¬ FullPeriod 53 ∧
      ¬ FullPeriod 67 ∧ ¬ FullPeriod 71 ∧ ¬ FullPeriod 73 ∧ ¬ FullPeriod 79 ∧
      ¬ FullPeriod 83 ∧ ¬ FullPeriod 89 := by
  decide

end GaloisGRH.ZetaValues
