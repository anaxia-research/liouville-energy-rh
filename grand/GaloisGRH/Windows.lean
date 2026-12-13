import Mathlib

/-!
# Windows of the bridge matrix, and abelian Galois groups

Remark 44.22 and Corollary 48.17 of the paper "Proof of the Grand Riemann Hypothesis over Finite Galois Groups".

* The cancellation matrix `2 c² cosh((x_i - x_j)/2)` is the difference of two rank-one
  Gram matrices (`cosh_half_sub`), so it has one positive and one negative direction.
* A window of length `1.6` admits exactly the prime powers `2`, `3` and `4`
  (`window_prime_powers`), because `log 4 < 1.6 < log 5`.
* A commutative group acting faithfully and transitively on a finite set has as many
  elements as the set (`card_eq_of_comm_of_transitive`); hence an irreducible rational
  polynomial with abelian Galois group has a Galois group of order equal to its degree
  (`card_gal_eq_natDegree_of_comm`), the case `m = deg F` of Corollary 48.17 (i).
-/

namespace GaloisGRH

open Real Polynomial

/-- The entries of the cancellation matrix split as a difference of two rank-one
Gram matrices: `cosh((x - y)/2) = cosh(x/2) cosh(y/2) - sinh(x/2) sinh(y/2)`. -/
theorem cosh_half_sub (x y : ℝ) :
    Real.cosh ((x - y) / 2) =
      Real.cosh (x / 2) * Real.cosh (y / 2) - Real.sinh (x / 2) * Real.sinh (y / 2) := by
  rw [sub_div, Real.cosh_sub]

/-- `log 4 < 1.6`. -/
theorem log_four_lt : Real.log 4 < 1.6 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  have := Real.log_two_lt_d9
  linarith

/-- `1.6 < log 5`. -/
theorem lt_log_five : (1.6 : ℝ) < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1.6 ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he := Real.exp_one_lt_d9
  have hpos := Real.exp_pos 1
  have h8 : Real.exp 1 ^ 8 < 3125 := by
    calc Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
      _ < 3125 := by norm_num
  have h5 : Real.exp 1.6 ^ 5 < (5 : ℝ) ^ 5 := by
    rw [h1]
    have : (5 : ℝ) ^ 5 = 3125 := by norm_num
    rw [this]
    exact h8
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5

/-- The prime powers `n` with `log n < 1.6` are exactly `2`, `3` and `4`: a window of
length `1.6` admits exactly these blocks. -/
theorem window_prime_powers (n : ℕ) (hn : IsPrimePow n) :
    Real.log n < 1.6 ↔ n = 2 ∨ n = 3 ∨ n = 4 := by
  constructor
  · intro h
    have h5 : (n : ℝ) < 5 := by
      by_contra hc
      have := Real.log_le_log (by norm_num) (not_lt.mp hc)
      linarith [lt_log_five]
    have hn5 : n < 5 := by exact_mod_cast h5
    have h2 : 2 ≤ n := hn.two_le
    interval_cases n <;> simp_all
  · have h4 := log_four_lt
    rintro (rfl | rfl | rfl)
    · have := Real.log_lt_log (by norm_num) (show (2 : ℝ) < 4 by norm_num)
      push_cast
      linarith
    · have := Real.log_lt_log (by norm_num) (show (3 : ℝ) < 4 by norm_num)
      push_cast
      linarith
    · push_cast
      exact h4

/-- A group whose elements commute, acting faithfully and transitively on a finite
nonempty set, has as many elements as the set: every stabilizer is trivial. -/
theorem card_eq_of_comm_of_transitive {G X : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] [MulAction.IsPretransitive G X] (x : X)
    (hcomm : ∀ g h : G, g * h = h * g) :
    Nat.card G = Nat.card X := by
  have hstab : MulAction.stabilizer G x = ⊥ := by
    ext g
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro hg
      apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
      intro y
      obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
      rw [one_smul, smul_smul, hcomm, ← smul_smul, hg]
    · rintro rfl
      exact one_smul G x
  have := MulAction.index_stabilizer_of_transitive G x
  rwa [hstab, Subgroup.index_bot] at this

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An irreducible rational polynomial whose Galois group is abelian has a Galois group
of order equal to its degree. -/
theorem card_gal_eq_natDegree_of_comm {p : ℚ[X]} (hp : Irreducible p)
    (hcomm : ∀ g h : p.Gal, g * h = h * g) :
    Nat.card p.Gal = p.natDegree := by
  have := Gal.galAction_isPretransitive p ℂ hp
  have : FaithfulSMul p.Gal (p.rootSet ℂ) :=
    ⟨fun {g h} hgh => Gal.galActionHom_injective p ℂ (Equiv.ext hgh)⟩
  have hsep : p.Separable := hp.separable
  have hcard : Nat.card (p.rootSet ℂ) = p.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hdeg : 0 < p.natDegree := Irreducible.natDegree_pos hp
  have hne : (p.rootSet ℂ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : Nat.card (p.rootSet ℂ) = 0 := by rw [h]; simp
    omega
  obtain ⟨x, hx⟩ := hne
  rw [← hcard]
  exact card_eq_of_comm_of_transitive (⟨x, hx⟩ : p.rootSet ℂ) hcomm

end GaloisGRH
