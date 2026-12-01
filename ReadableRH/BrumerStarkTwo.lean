/-
The Brumer–Stark input at the prime 2: the finite algebraic steps of the proof
that inclusion of Fitting ideals implies equality (step (2) of the proof of the
theorem of Dasgupta, Kakde, Silliman and Wang, as written out in the paper).

* Products: if `0 < a i ≤ b i` for every `i` and the two products agree, then
  `a i = b i` for every `i`.  This is the step "every inequality is an equality"
  after the class number formula.
* Cyclotomic values: `Φ_m(1)` divides `m`, so it is odd for odd `m > 1`; hence
  `1 - ζ` is a `2`-adic unit for every root of unity `ζ ≠ 1` of odd order.
* Ideals of finite index: an inclusion `I ≤ J` of ideals with `R ⧸ I` finite and
  `#(R ⧸ I) = #(R ⧸ J)` is an equality.
* Local rings: an element of a local ring whose image in a nonzero quotient is a
  unit is a unit.
* Cyclic groups: a finite cyclic group has at most one element of order two, and
  every subgroup of even order contains it.

The class number formula, the Ritter–Weiss modules and the `L`-values at `s = 0`
are not formalized: Mathlib does not have them.
-/
import Mathlib

namespace ReadableRH.BrumerStarkTwo

open Finset Polynomial

/-! ### Every inequality is an equality -/

/-- If `0 < a i ≤ b i` for every `i ∈ s` and `∏ a = ∏ b`, then `a i = b i` for
every `i ∈ s`. -/
theorem eq_of_le_of_prod_eq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hprod : ∏ i ∈ s, a i = ∏ i ∈ s, b i) : ∀ i ∈ s, a i = b i := by
  intro i hi
  by_contra hne
  have hlt : ∏ j ∈ s, a j < ∏ j ∈ s, b j :=
    Finset.prod_lt_prod ha hab ⟨i, hi, lt_of_le_of_ne (hab i hi) hne⟩
  exact (ne_of_lt hlt) hprod

/-- The same statement for natural numbers, as used for orders of finite
modules: if `0 < a i ≤ b i` and the products agree, then `a = b` on `s`. -/
theorem eq_of_le_of_prod_eq_nat {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hprod : ∏ i ∈ s, a i = ∏ i ∈ s, b i) : ∀ i ∈ s, a i = b i := by
  have key := eq_of_le_of_prod_eq s (fun i => (a i : ℝ)) (fun i => (b i : ℝ))
    (fun i hi => by exact_mod_cast ha i hi) (fun i hi => by exact_mod_cast hab i hi)
    (by exact_mod_cast hprod)
  intro i hi
  exact_mod_cast key i hi

/-! ### Cyclotomic values at `1` -/

/-- `Φ_m(1)` divides `m` for `m > 1`. -/
theorem cyclotomic_eval_one_dvd {m : ℕ} (h1 : 1 < m) :
    (cyclotomic m ℤ).eval 1 ∣ (m : ℤ) := by
  have h := prod_cyclotomic_eq_geom_sum (R := ℤ) (n := m) (by omega)
  have hmem : m ∈ m.divisors.erase 1 := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨by omega, dvd_refl m, by omega⟩
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at hev
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hev
  rw [← hev]
  exact Finset.dvd_prod_of_mem _ hmem

/-- For odd `m > 1`, `Φ_m(1)` is odd, so it is a unit in `ℤ₂`. -/
theorem cyclotomic_eval_one_odd {m : ℕ} (hm : Odd m) (h1 : 1 < m) :
    Odd ((cyclotomic m ℤ).eval 1) := by
  obtain ⟨k, hk⟩ := cyclotomic_eval_one_dvd h1
  have hmo : Odd (m : ℤ) := by exact_mod_cast hm
  rw [hk] at hmo
  exact (Int.odd_mul.mp hmo).1

/-! ### Ideals of the same finite index -/

/-- If `I ≤ J`, `R ⧸ I` is finite and `#(R ⧸ I) = #(R ⧸ J)`, then `I = J`. -/
theorem ideal_eq_of_le_of_card_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ≤ J) [Finite (R ⧸ I)] (hcard : Nat.card (R ⧸ I) = Nat.card (R ⧸ J)) :
    I = J := by
  have hbij : Function.Bijective (Ideal.Quotient.factor hIJ) :=
    (Ideal.Quotient.factor_surjective hIJ).bijective_of_nat_card_le hcard.le
  refine le_antisymm hIJ fun x hx => ?_
  have h0 : Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I x) =
      Ideal.Quotient.factor hIJ 0 := by
    rw [Ideal.Quotient.factor_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have := hbij.1 h0
  rwa [Ideal.Quotient.eq_zero_iff_mem] at this

/-! ### Units of local rings -/

/-- In a local ring, an element whose image under a surjection onto a nonzero
ring is a unit is itself a unit. -/
theorem isUnit_of_isUnit_surj {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f) (a : A)
    (h : IsUnit (f a)) : IsUnit a := by
  by_contra ha
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc⟩ := hf (↑u⁻¹ : B)
  have hker : a * c - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hc, ← hu, Units.mul_inv, sub_self]
  have hkerle : RingHom.ker f ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)
  have h1 : a * c - 1 ∈ IsLocalRing.maximalIdeal A := hkerle hker
  have h2 : a * c ∈ IsLocalRing.maximalIdeal A :=
    Ideal.mul_mem_right c _ ((IsLocalRing.mem_maximalIdeal a).2 ha)
  have h3 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have := Ideal.sub_mem _ h2 h1
    rwa [sub_sub_cancel] at this
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    ((Ideal.eq_top_iff_one _).2 h3)

/-! ### Cyclic groups -/

/-- A finite cyclic group has at most one element of order two. -/
theorem cyclic_unique_order_two {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {c c' : G} (hc : orderOf c = 2) (hc' : orderOf c' = 2) : c = c' := by
  classical
  have h2 : 2 ∣ Fintype.card G := by
    rw [← hc]; exact orderOf_dvd_card
  have hcard := IsCyclic.card_orderOf_eq_totient (α := G) h2
  rw [Nat.totient_two] at hcard
  have hmem : c ∈ (Finset.univ.filter fun a : G => orderOf a = 2) := by simp [hc]
  have hmem' : c' ∈ (Finset.univ.filter fun a : G => orderOf a = 2) := by simp [hc']
  exact Finset.card_le_one.mp hcard.le c hmem c' hmem'

/-- In a finite cyclic group, every subgroup of even order contains the element
of order two. -/
theorem cyclic_subgroup_even_mem {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {c : G} (hc : orderOf c = 2) (H : Subgroup G) (hH : 2 ∣ Nat.card H) : c ∈ H := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 hH
  have hx' : orderOf (x : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hx
  have := cyclic_unique_order_two hx' hc
  rw [← this]
  exact x.2

end ReadableRH.BrumerStarkTwo
