import Mathlib

/-
Coset identity (Part V of the paper, Proposition "Coset identity").

A complex function on a finite group that is orthogonal to every one-dimensional
character sums to zero over every coset of the commutator subgroup. This is the
reason the Dirichlet characters carry no information about the non-abelian part
of a Dedekind zeta function.
-/

open Finset Classical

namespace ReadableRH

/-- Fourier inversion on a finite abelian quotient: if a function on a finite type
is orthogonal to every character pulled back along `π`, then its sum over every
fibre of `π` vanishes. -/
theorem fibre_sum_eq_zero {G α : Type*} [Fintype G] [AddCommGroup α] [Finite α]
    (π : G → α) (f : G → ℂ)
    (h : ∀ ψ : AddChar α ℂ, ∑ x, f x * ψ (π x) = 0) (a : α) :
    ∑ x ∈ univ.filter (fun x => π x = a), f x = 0 := by
  classical
  have := Fintype.ofFinite α
  have hcard : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (Fintype.card α : ℂ) * ∑ x ∈ univ.filter (fun x => π x = a), f x
      = ∑ ψ : AddChar α ℂ, ψ (-a) * ∑ x, f x * ψ (π x) := by
    rw [sum_filter, mul_sum]
    have : ∀ x, (Fintype.card α : ℂ) * (if π x = a then f x else 0)
        = f x * ∑ ψ : AddChar α ℂ, ψ (π x + -a) := by
      intro x
      rw [AddChar.sum_apply_eq_ite]
      by_cases hx : π x = a
      · simp [hx]; ring
      · have : π x + -a ≠ 0 := by
          intro h0; apply hx; rw [← sub_eq_add_neg] at h0; exact sub_eq_zero.mp h0
        simp [hx, this]
    simp_rw [this, mul_sum, AddChar.map_add_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    refine sum_congr rfl fun x _ => ?_
    ring
  have : (Fintype.card α : ℂ) * ∑ x ∈ univ.filter (fun x => π x = a), f x = 0 := by
    rw [key]; simp [h]
  exact (mul_eq_zero.mp this).resolve_left hcard

/-- The coset lemma. Let `G` be a finite group and `f` a complex function on `G`
orthogonal to every one-dimensional character of `G` (every character of the
abelianization). Then the sum of `f` over every coset of the commutator subgroup,
that is, over every fibre of `G → Gᵃᵇ`, is zero. -/
theorem coset_sum_eq_zero {G : Type*} [Group G] [Fintype G] (f : G → ℂ)
    (h : ∀ ψ : AddChar (Additive (Abelianization G)) ℂ,
      ∑ x, f x * ψ (Additive.ofMul (Abelianization.of x)) = 0)
    (g : G) :
    ∑ x ∈ univ.filter (fun x => Abelianization.of x = Abelianization.of g), f x = 0 := by
  classical
  have := fibre_sum_eq_zero (fun x => Additive.ofMul (Abelianization.of x)) f h
    (Additive.ofMul (Abelianization.of g))
  simpa using this

/-- Fibres of `G → Gᵃᵇ` are exactly the cosets of the commutator subgroup. -/
theorem abelianization_of_eq_iff {G : Type*} [Group G] (x g : G) :
    Abelianization.of x = Abelianization.of g ↔ g⁻¹ * x ∈ commutator G := by
  show (QuotientGroup.mk x : G ⧸ commutator G) = QuotientGroup.mk g ↔ _
  rw [eq_comm, QuotientGroup.eq]

end ReadableRH

