/-
The cocycle criterion (1)(d) in the proof of the Brumer–Stark theorem at the
prime 2: its finite group-theoretic steps.

Let a group `X` act on an abelian group `A`, and let `κ : X → A` be a
`1`-cocycle, `κ (g * h) = κ g + g • κ h`.

* Basic rules: `κ 1 = 0` and `κ g⁻¹ = -(g⁻¹ • κ g)`.
* Cocycles and the augmentation ideal: the additive map
  `φ (∑ n_g [g]) = ∑ n_g κ g` on `ℤ[X]` satisfies `φ ([g] - [1]) = κ g` and
  `φ ([h] z) = ε(z) κ h + h • φ z`, where `ε` is the augmentation; so on the
  augmentation ideal it is `X`-linear. For a coboundary `κ g = g • x - x` it is
  `z ↦ z x` on the augmentation ideal.
* A subgroup `Γ` acting trivially: `κ` is a homomorphism on `Γ`,
  `κ (g γ g⁻¹) = g • κ γ`, `κ` takes the same value at `γ γ'` and `γ' γ`, and
  `φ ((γ - 1) z) = 0` for `z` in the augmentation ideal.
* The finite level: for normal `Γ` acting trivially, the elements of `Γ` killed
  by `κ` form a normal subgroup `K₀`, and `κ` is constant on the cosets of `K₀`,
  so it is inflated from `X ⧸ K₀`.
* Coinflation: for a finite normal subgroup `Γ`, the norm element
  `a ↦ ∑_{γ ∈ Γ} γ • a` commutes with the action of `X`, and on elements fixed
  by `Γ` it is multiplication by `|Γ|`.

The Tate sequences, the reciprocity map and the local symbols used in the rest
of the proof are not formalized: Mathlib does not have them.
-/
import Mathlib

namespace ReadableRH.Cocycle

open Finsupp

variable {X A : Type*} [AddCommGroup A] {κ : X → A}

/-! ### The augmentation and the map `φ` on `ℤ[X]` -/

/-- The augmentation `ε (∑ n_g [g]) = ∑ n_g`. -/
def aug (z : X →₀ ℤ) : ℤ := z.sum fun _ n => n

/-- The additive map `φ (∑ n_g [g]) = ∑ n_g κ g` on `ℤ[X]`. -/
def phi (κ : X → A) (z : X →₀ ℤ) : A := z.sum fun g n => n • κ g

/-- Left multiplication by `[h]` on `ℤ[X]`. -/
noncomputable def lmul [Mul X] (h : X) (z : X →₀ ℤ) : X →₀ ℤ := z.mapDomain (h * ·)

theorem aug_add (z w : X →₀ ℤ) : aug (z + w) = aug z + aug w := by
  unfold aug; exact sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem phi_add (z w : X →₀ ℤ) : phi κ (z + w) = phi κ z + phi κ w := by
  unfold phi; exact sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

theorem aug_single (g : X) (n : ℤ) : aug (single g n) = n := by
  unfold aug; exact sum_single_index rfl

theorem phi_single (g : X) (n : ℤ) : phi κ (single g n) = n • κ g := by
  unfold phi; exact sum_single_index (zero_smul ℤ _)

theorem lmul_add [Mul X] (h : X) (z w : X →₀ ℤ) : lmul h (z + w) = lmul h z + lmul h w := by
  unfold lmul; exact mapDomain_add

theorem lmul_single [Mul X] (h g : X) (n : ℤ) : lmul h (single g n) = single (h * g) n := by
  unfold lmul; exact mapDomain_single

theorem phi_sub (z w : X →₀ ℤ) : phi κ (z - w) = phi κ z - phi κ w := by
  have h := phi_add (κ := κ) (z - w) w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem aug_sub (z w : X →₀ ℤ) : aug (z - w) = aug z - aug w := by
  have h := aug_add (z - w) w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

variable [Group X] [DistribMulAction X A]

/-- `κ` is a `1`-cocycle of `X` with values in `A`. -/
def IsCocycle (κ : X → A) : Prop := ∀ g h : X, κ (g * h) = κ g + g • κ h

theorem map_one (hκ : IsCocycle κ) : κ 1 = 0 := by
  have h := hκ 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

theorem map_inv (hκ : IsCocycle κ) (g : X) : κ g⁻¹ = -(g⁻¹ • κ g) := by
  have h := hκ g⁻¹ g
  rw [inv_mul_cancel, map_one hκ] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem add_smul_inv (hκ : IsCocycle κ) (g : X) : κ g + g • κ g⁻¹ = 0 := by
  rw [← hκ, mul_inv_cancel, map_one hκ]

/-- `φ ([g] - [1]) = κ g`. -/
theorem phi_basis (hκ : IsCocycle κ) (g : X) :
    phi κ (single g 1 - single 1 1) = κ g := by
  rw [phi_sub, phi_single, phi_single, map_one hκ, one_smul, smul_zero, sub_zero]

/-- The basic identity `φ ([h] z) = ε(z) κ h + h • φ z`. -/
theorem phi_lmul (hκ : IsCocycle κ) (h : X) (z : X →₀ ℤ) :
    phi κ (lmul h z) = aug z • κ h + h • phi κ z := by
  induction z using Finsupp.induction_linear with
  | zero =>
    simp [lmul, phi, aug]
  | add z w hz hw =>
    rw [lmul_add, phi_add, phi_add, aug_add, hz, hw, add_smul, smul_add]
    abel
  | single g n =>
    rw [lmul_single, phi_single, phi_single, aug_single, hκ, smul_add, smul_comm h n]

/-- On the augmentation ideal, `φ` is `X`-linear. -/
theorem phi_lmul_of_aug (hκ : IsCocycle κ) (h : X) {z : X →₀ ℤ} (hz : aug z = 0) :
    phi κ (lmul h z) = h • phi κ z := by
  rw [phi_lmul hκ, hz, zero_smul, zero_add]

/-- The action of `ℤ[X]` on `A`: `(∑ n_g [g]) x = ∑ n_g (g • x)`. -/
def act (z : X →₀ ℤ) (x : A) : A := z.sum fun g n => n • (g • x)

/-- For a coboundary `κ g = g • x - x`, `φ z = z x - ε(z) x`; so `φ z = z x` on the
augmentation ideal. -/
theorem phi_coboundary (x : A) (hκ : ∀ g, κ g = g • x - x) (z : X →₀ ℤ) :
    phi κ z = act z x - aug z • x := by
  induction z using Finsupp.induction_linear with
  | zero => simp [phi, act, aug]
  | add z w hz hw =>
    have hact : act (z + w) x = act z x + act w x := by
      unfold act; exact sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)
    rw [phi_add, hz, hw, hact, aug_add, add_smul]
    abel
  | single g n =>
    have hact : act (single g n) x = n • (g • x) := by
      unfold act; exact sum_single_index (zero_smul ℤ _)
    rw [phi_single, aug_single, hact, hκ, smul_sub]

theorem phi_coboundary_of_aug (x : A) (hκ : ∀ g, κ g = g • x - x) {z : X →₀ ℤ}
    (hz : aug z = 0) : phi κ z = act z x := by
  rw [phi_coboundary x hκ, hz, zero_smul, sub_zero]

/-! ### A subgroup acting trivially -/

section Trivial

variable (Γ : Subgroup X) (hΓ : ∀ γ ∈ Γ, ∀ a : A, γ • a = a)
include hΓ

/-- On a subgroup acting trivially, `κ` is a homomorphism. -/
theorem map_mul_of_mem (hκ : IsCocycle κ) {γ γ' : X} (hγ : γ ∈ Γ) :
    κ (γ * γ') = κ γ + κ γ' := by
  rw [hκ, hΓ γ hγ]

/-- `κ` takes the same value at `γ γ'` and at `γ' γ`; so commutators of `Γ` lie in
the kernel, and `Γ` modulo the kernel is abelian. -/
theorem map_mul_comm (hκ : IsCocycle κ) {γ γ' : X} (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ) :
    κ (γ * γ') = κ (γ' * γ) := by
  rw [map_mul_of_mem Γ hΓ hκ hγ, map_mul_of_mem Γ hΓ hκ hγ', add_comm]

/-- `κ (g γ g⁻¹) = g • κ γ` for `γ ∈ Γ`. -/
theorem map_conj (hκ : IsCocycle κ) (g : X) {γ : X} (hγ : γ ∈ Γ) :
    κ (g * γ * g⁻¹) = g • κ γ := by
  rw [hκ, hκ, mul_smul, hΓ γ hγ]
  have h0 := add_smul_inv hκ g
  calc κ g + g • κ γ + g • κ g⁻¹ = (κ g + g • κ g⁻¹) + g • κ γ := by abel
    _ = g • κ γ := by rw [h0, zero_add]

/-- `φ ((γ - 1) z) = ε(z) κ γ`; in particular `φ` vanishes on `I_Γ I_X`. -/
theorem phi_lmul_sub (hκ : IsCocycle κ) {γ : X} (hγ : γ ∈ Γ) (z : X →₀ ℤ) :
    phi κ (lmul γ z - z) = aug z • κ γ := by
  rw [phi_sub, phi_lmul hκ, hΓ γ hγ, add_sub_cancel_right]

theorem phi_lmul_sub_of_aug (hκ : IsCocycle κ) {γ : X} (hγ : γ ∈ Γ) {z : X →₀ ℤ}
    (hz : aug z = 0) : phi κ (lmul γ z - z) = 0 := by
  rw [phi_lmul_sub Γ hΓ hκ hγ, hz, zero_smul]

/-- The elements of `Γ` killed by `κ`. -/
def kerOn (hκ : IsCocycle κ) : Subgroup X where
  carrier := {γ | γ ∈ Γ ∧ κ γ = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨Γ.mul_mem ha hb, ?_⟩
    rw [map_mul_of_mem Γ hΓ hκ ha, ha0, hb0, add_zero]
  one_mem' := ⟨Γ.one_mem, map_one hκ⟩
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨Γ.inv_mem ha, ?_⟩
    rw [map_inv hκ, ha0, smul_zero, neg_zero]

/-- For normal `Γ`, the kernel `K₀` of `κ` on `Γ` is normal in `X`. -/
theorem kerOn_normal (hκ : IsCocycle κ) (hN : Γ.Normal) : (kerOn Γ hΓ hκ).Normal where
  conj_mem := by
    rintro a ⟨ha, ha0⟩ g
    refine ⟨hN.conj_mem a ha g, ?_⟩
    rw [map_conj Γ hΓ hκ g ha, ha0, smul_zero]

/-- `κ` is constant on the cosets of `K₀`: it is inflated from `X ⧸ K₀`. -/
theorem map_mul_kerOn (hκ : IsCocycle κ) (σ : X) {k : X} (hk : k ∈ kerOn Γ hΓ hκ) :
    κ (σ * k) = κ σ := by
  rw [hκ, hk.2, smul_zero, add_zero]

theorem map_kerOn_mul (hκ : IsCocycle κ) (σ : X) {k : X} (hk : k ∈ kerOn Γ hΓ hκ) :
    κ (k * σ) = κ σ := by
  rw [hκ, hk.2, zero_add, hΓ k hk.1]

end Trivial

/-! ### Coinflation: the norm element of a normal subgroup -/

section Norm

variable (Γ : Subgroup X) [Fintype Γ]

/-- The norm element `a ↦ ∑_{γ ∈ Γ} γ • a`. -/
def normElt (a : A) : A := ∑ γ : Γ, (γ : X) • a

/-- For normal `Γ`, the norm element commutes with the action of `X`. -/
theorem smul_normElt (hN : Γ.Normal) (h : X) (a : A) :
    h • normElt Γ a = normElt Γ (h • a) := by
  unfold normElt
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAut.conjNormal (H := Γ) h).toEquiv _ _ (fun γ => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conjNormal_apply]
  rw [← mul_smul, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

/-- On elements fixed by `Γ`, the norm element is multiplication by `|Γ|`. -/
theorem normElt_of_fixed (a : A) (ha : ∀ γ ∈ Γ, γ • a = a) :
    normElt Γ a = Fintype.card Γ • a := by
  unfold normElt
  rw [Finset.sum_congr rfl (fun (γ : Γ) _ => ha (γ : X) γ.2), Finset.sum_const, Finset.card_univ]

end Norm

end ReadableRH.Cocycle
