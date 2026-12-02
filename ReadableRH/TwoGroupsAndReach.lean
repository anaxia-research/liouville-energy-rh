/-
Finite steps of four results of the paper: Lemma S.22 and Corollary S.23 (step (2) of the
Brumer–Stark argument for `2`-groups, Appendix S), and Theorem 45.9 and Proposition 45.10
(the reach of the method over an arbitrary number field, Section 45).

* Cyclic `2`-groups (Lemma S.22): a cyclic group of order `2^n`, `n ≥ 1`, has exactly one
  element `c` of order `2`, namely `g^(2^(n-1))` for a generator `g`, and every nontrivial
  subgroup contains it; so every decomposition group on which a character is nontrivial
  contains `c`.
* Odd characters (Lemma S.22): a homomorphism `α` of such a group is injective exactly when
  `α c ≠ 1`; with values in a domain of characteristic `≠ 2` this is `α c = -1`. Any two odd
  characters differ by an odd power, `β = α^k`, so the odd characters form one orbit under the
  automorphisms `g ↦ g^k`, `k` odd; and there are exactly `2^(n-1)` of them.
* Corollary S.23 (Step 2 of Theorem S.17): from `|∏ α(Θ y)| = |∏ α(Θ)| ≠ 0` and `|α(y)| ≤ 1`
  follows `|α(y)| = 1` for every `α`; and `#(R/yR) = 1` makes `y` a unit.
* Proposition 45.10 (i): a function `f` on `G` with `f = f κ`, for a homomorphism
  `κ : G → {±1}` with kernel `A`, vanishes off `A`, so it is orthogonal to every function
  supported off `A`.
* Proposition 45.10 (ii): the induced character `Ind_A^G ψ` from a normal subgroup vanishes off
  `A`, so `Ind ψ · κ = Ind ψ`; for `A` of index `2` its restriction to `A` is `ψ + ψ^c`, and if
  `ψ^c ≠ ψ` it has norm `⟨Ind ψ, Ind ψ⟩ = 1`. When `c` acts on `A` by inversion and `ψ` has
  order at least `3`, `ψ^c = ψ⁻¹ ≠ ψ`. The matrix `[[0, 1], [1, 0]]` is not scalar.
* Theorem 45.9: Frobenius' formula for `Ind_H^G 1` gives the number of cosets `x H` fixed by
  `g`; this permutation character takes the value `[G : H]` at `g` exactly when `g` lies in the
  normal core of `H`; so if `a · Ind_H^G 1` is an integral combination of one-dimensional
  characters with `a ≠ 0`, then `[G, G]` lies in the core of `H`, and in `H`.

Artin `L`-functions, the Chebotarev density theorem, the class number formula, the passage from
`⟨χ, χ⟩ = 1` to irreducibility and from equal characters to isomorphic representations, and
the transitivity of the Galois action on primitive `2^n`-th roots of unity over `ℚ₂` are not
formalized here.
-/
import Mathlib
import ReadableRH.BrumerStarkTwo

namespace ReadableRH.TwoGroupsAndReach

open Finset

/-! ### Cyclic `2`-groups (Lemma S.22) -/

section CyclicTwo

variable {G : Type*} [Group G] [Fintype G] [IsCyclic G]

/-- A finite cyclic group of order `2^n` with `n ≥ 1` has exactly one element of order `2`. -/
theorem existsUnique_orderOf_eq_two {n : ℕ} (hn : 1 ≤ n) (hG : Fintype.card G = 2 ^ n) :
    ∃! c : G, orderOf c = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card (G := G) 2
    (by rw [hG]; exact dvd_pow_self 2 (by omega))
  exact ⟨c, hc, fun c' hc' => BrumerStarkTwo.cyclic_unique_order_two hc' hc⟩

/-- If `g` has order `2^n` with `n ≥ 1`, then `g^(2^(n-1))` has order `2`: in a cyclic group of
order `2^n` the element of order `2` is `c = g^(2^(n-1))` for any generator `g`. -/
theorem orderOf_pow_two_pow_pred {H : Type*} [Monoid H] {g : H} {n : ℕ} (hn : 1 ≤ n)
    (hg : orderOf g = 2 ^ n) : orderOf (g ^ 2 ^ (n - 1)) = 2 := by
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [orderOf_pow_of_dvd (by positivity) (by rw [hg, hpow]; exact dvd_mul_right _ _), hg, hpow,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- In a cyclic group of order `2^n`, every nontrivial subgroup contains the element of
order `2`. -/
theorem mem_of_ne_bot {n : ℕ} (hG : Fintype.card G = 2 ^ n) {c : G} (hc : orderOf c = 2)
    {H : Subgroup G} (hH : H ≠ ⊥) : c ∈ H := by
  apply BrumerStarkTwo.cyclic_subgroup_even_mem hc H
  have hdvd : Nat.card H ∣ 2 ^ n := by
    rw [← hG, ← Nat.card_eq_fintype_card]; exact H.card_subgroup_dvd_card
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have h1 : Nat.card H ≠ 1 := fun h => hH ((Subgroup.eq_bot_iff_card H).2 h)
  rcases k with _ | k
  · exact absurd (by simpa using hk) h1
  · rw [hk, pow_succ]; exact dvd_mul_left 2 _

/-- Decomposition groups: if a homomorphism `α` is nontrivial on a subgroup `D` of a cyclic
group of order `2^n` (that is, `α(D) ≠ 1`), then `D` contains the element of order `2`. -/
theorem mem_of_exists_apply_ne_one {n : ℕ} (hG : Fintype.card G = 2 ^ n) {c : G}
    (hc : orderOf c = 2) {M : Type*} [Monoid M] (α : G →* M) {D : Subgroup G}
    (h : ∃ g ∈ D, α g ≠ 1) : c ∈ D := by
  apply mem_of_ne_bot hG hc
  rintro rfl
  obtain ⟨g, hg, hne⟩ := h
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact hne (map_one α)

/-- Odd characters are faithful: a homomorphism `α` of a cyclic group of order `2^n` is
injective if and only if `α c ≠ 1`, where `c` is the element of order `2`. -/
theorem injective_iff_apply_ne_one {n : ℕ} (hG : Fintype.card G = 2 ^ n) {c : G}
    (hc : orderOf c = 2) {M : Type*} [Monoid M] (α : G →* M) :
    Function.Injective α ↔ α c ≠ 1 := by
  constructor
  · intro hinj h
    have h1 : c = 1 := hinj (by rw [h, map_one])
    rw [h1, orderOf_one] at hc
    norm_num at hc
  · intro h
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hne
    exact h (mem_of_ne_bot hG hc hne)

/-- With values in a domain in which `2 ≠ 0`, a character `α` of a cyclic group of order `2^n`
is odd (`α c = -1`) if and only if it is injective. -/
theorem apply_eq_neg_one_iff_injective {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {n : ℕ} (hG : Fintype.card G = 2 ^ n) {c : G} (hc : orderOf c = 2)
    (α : G →* Kˣ) : α c = -1 ↔ Function.Injective α := by
  rw [injective_iff_apply_ne_one hG hc]
  have hsq : ((α c : Kˣ) : K) * (α c : K) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← pow_two, ← hc, pow_orderOf_eq_one, map_one,
      Units.val_one]
  constructor
  · intro h h1
    rw [h1] at h
    have h' := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at h'
    apply h2
    linear_combination h'
  · intro h
    rcases mul_self_eq_one_iff.1 hsq with h' | h'
    · exact absurd (Units.ext h') h
    · exact Units.ext (by simpa using h')

/-- The odd characters form one orbit: if `α, β : G →* Kˣ` are injective homomorphisms of a
cyclic group of order `2^n`, `n ≥ 1`, into the units of a domain, then `β = α^k` for an odd
`k`. Here `α ↦ α^k` is composition with the automorphism `g ↦ g^k` of `G`, and it is also the
action of a Galois automorphism with `ζ ↦ ζ^k` on the values of `α`. -/
theorem exists_odd_pow_eq {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} (hn : 1 ≤ n)
    (hG : Fintype.card G = 2 ^ n) (α β : G →* Kˣ) (hα : Function.Injective α)
    (hβ : Function.Injective β) : ∃ k : ℕ, Odd k ∧ ∀ g, β g = α g ^ k := by
  classical
  have hN : NeZero (2 ^ n) := ⟨by positivity⟩
  -- every value lies in the group of `2^n`-th roots of unity
  have hroot : ∀ (γ : G →* Kˣ) (g : G), γ g ∈ rootsOfUnity (2 ^ n) K := fun γ g => by
    rw [mem_rootsOfUnity, ← map_pow, ← hG, pow_card_eq_one, map_one]
  let α' : G →* rootsOfUnity (2 ^ n) K := α.codRestrict _ (hroot α)
  have hα' : Function.Injective α' := fun x y hxy => hα (congrArg Subtype.val hxy)
  have hbij : Function.Bijective α' := hα'.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card (α := G), hG]; exact card_rootsOfUnity K (2 ^ n))
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨y, hy⟩ := hbij.2 ⟨β g₀, hroot β g₀⟩
  have hy' : α y = β g₀ := congrArg Subtype.val hy
  obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hg₀ y) : y ∈ Submonoid.powers g₀)
  have hpow : ∀ g, β g = α g ^ k := by
    intro g
    obtain ⟨m, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hg₀ g) : g ∈ Submonoid.powers g₀)
    rw [map_pow, map_pow, ← hy', map_pow, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨k, ?_, hpow⟩
  -- the order of `g₀` is `2^n`, and `β g₀ = (α g₀)^k` has the same order
  have hord : orderOf g₀ = 2 ^ n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card, hG]
  have hβo : orderOf (β g₀) = 2 ^ n := by rw [orderOf_injective β hβ, hord]
  have hαo : orderOf (α g₀) = 2 ^ n := by rw [orderOf_injective α hα, hord]
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hpow, pow_zero, orderOf_one] at hβo
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [hpow, orderOf_pow' _ hk0, hαo] at hβo
  have hgcd : (2 ^ n).gcd k = 1 := by
    rcases Nat.div_eq_self.1 hβo with h0 | h1
    · exact absurd h0 (by positivity)
    · exact h1
  have hcop : Nat.Coprime k 2 :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) (Nat.Coprime.symm hgcd)
  exact Nat.coprime_two_right.1 hcop

/-- `x ^ k = x ^ (k % m)` when `x ^ m = 1`. -/
theorem pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {m : ℕ} (hx : x ^ m = 1) (k : ℕ) :
    x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hx, one_pow, mul_one]

/-- Counting form of the single orbit: if a cyclic group of order `2^n`, `n ≥ 1`, has one
injective character `α` into the units of a domain, then it has exactly `2^(n-1)` injective
(that is, odd) characters, namely the `α^k` with `k` odd modulo `2^n`. -/
theorem card_injective_characters {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} (hn : 1 ≤ n)
    (hG : Fintype.card G = 2 ^ n) (α : G →* Kˣ) (hα : Function.Injective α) :
    Nat.card {β : G →* Kˣ // Function.Injective β} = 2 ^ (n - 1) := by
  classical
  have hN : NeZero (2 ^ n) := ⟨by positivity⟩
  have hpowN : ∀ g : G, α g ^ 2 ^ n = 1 := fun g => by
    rw [← map_pow, ← hG, pow_card_eq_one, map_one]
  -- the power maps `α ↦ α^k` with `k` prime to `2^n` give injective characters
  have hinj : ∀ u : (ZMod (2 ^ n))ˣ,
      Function.Injective ((powMonoidHom (u : ZMod (2 ^ n)).val).comp α) := by
    intro u
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply] at hg
    have h1 : orderOf g ∣ (u : ZMod (2 ^ n)).val := by
      rw [← orderOf_injective α hα]; exact orderOf_dvd_of_pow_eq_one hg
    have h2 : orderOf g ∣ 2 ^ n := by rw [← hG]; exact orderOf_dvd_card
    have h3 : orderOf g ∣ 1 := by
      rw [← (ZMod.val_coe_unit_coprime u).gcd_eq_one]; exact Nat.dvd_gcd h1 h2
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff]
    exact Nat.dvd_one.1 h3
  let F : (ZMod (2 ^ n))ˣ → {β : G →* Kˣ // Function.Injective β} :=
    fun u => ⟨(powMonoidHom (u : ZMod (2 ^ n)).val).comp α, hinj u⟩
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf (α g₀) = 2 ^ n := by
    rw [orderOf_injective α hα, orderOf_eq_card_of_forall_mem_zpowers hg₀,
      Nat.card_eq_fintype_card, hG]
  have hFinj : Function.Injective F := by
    intro u v huv
    have h := congrArg (fun β : {β : G →* Kˣ // Function.Injective β} => β.1 g₀) huv
    simp only [F, MonoidHom.comp_apply, powMonoidHom_apply] at h
    have hmod := (pow_eq_pow_iff_modEq.1 h)
    rw [hord] at hmod
    have hval : (u : ZMod (2 ^ n)).val = (v : ZMod (2 ^ n)).val :=
      Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt _) (ZMod.val_lt _)
    exact Units.ext (ZMod.val_injective _ hval)
  have hFsurj : Function.Surjective F := by
    rintro ⟨β, hβ⟩
    obtain ⟨k, hk, hkβ⟩ := exists_odd_pow_eq hn hG α β hα hβ
    have hcop : Nat.Coprime k (2 ^ n) := Nat.Coprime.pow_right n (Nat.coprime_two_right.2 hk)
    refine ⟨ZMod.unitOfCoprime k hcop, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
    simp only [F, MonoidHom.comp_apply, powMonoidHom_apply, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast]
    rw [pow_mod_of_pow_eq_one (hpowN g), hkβ]
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hFinj, hFsurj⟩), Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

end CyclicTwo

/-! ### Corollary S.23: Step 2 of Theorem S.17 -/

/-- If `0 ≤ b i ≤ 1` for every `i ∈ s` and `∏ b = 1`, then `b i = 1` for every `i ∈ s`. -/
theorem eq_one_of_prod_eq_one {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ b i) (h1 : ∀ i ∈ s, b i ≤ 1) (hprod : ∏ i ∈ s, b i = 1) :
    ∀ i ∈ s, b i = 1 := by
  classical
  intro i hi
  by_contra hne
  have hlt : b i < 1 := lt_of_le_of_ne (h1 i hi) hne
  have hrest : ∏ j ∈ s.erase i, b j ≤ 1 :=
    Finset.prod_le_one (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))
  rw [← Finset.mul_prod_erase s b hi] at hprod
  have : b i * ∏ j ∈ s.erase i, b j ≤ b i := mul_le_of_le_one_right (h0 i hi) hrest
  linarith

/-- Step 2 of Theorem S.17, which Corollary S.23 uses: if `x = Θ y`, `|∏ α(x)| = |∏ α(Θ)| ≠ 0`
over the characters `α` of an orbit, and `|α(y)| ≤ 1` for each of them, then `|α(y)| = 1` for
each of them. Here `t i = α_i(Θ)` and `y i = α_i(y)`. -/
theorem norm_eq_one_of_norm_prod_eq {K : Type*} [NormedField K] {ι : Type*} (s : Finset ι)
    (t y : ι → K) (ht : ∏ i ∈ s, t i ≠ 0) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1)
    (h : ‖∏ i ∈ s, (t i * y i)‖ = ‖∏ i ∈ s, t i‖) : ∀ i ∈ s, ‖y i‖ = 1 := by
  rw [Finset.prod_mul_distrib, norm_mul] at h
  have h1 : ‖∏ i ∈ s, y i‖ = 1 := (mul_eq_left₀ (norm_ne_zero_iff.2 ht)).1 h
  rw [norm_prod] at h1
  exact eq_one_of_prod_eq_one s (fun i => ‖y i‖) (fun i _ => norm_nonneg _) hy h1

/-- Step 2 of Theorem S.17: if `#(R/yR) = 1`, then `y` is a unit. -/
theorem isUnit_of_card_quotient_eq_one {R : Type*} [CommRing R] (y : R)
    (h : Nat.card (R ⧸ Ideal.span {y}) = 1) : IsUnit y := by
  have hs : Subsingleton (R ⧸ Ideal.span {y}) := (Nat.card_eq_one_iff_unique.1 h).1
  rw [← Ideal.span_singleton_eq_top, Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Subsingleton.elim _ _

/-! ### Proposition 45.10: characters fixed by the twist with `κ` -/

section Twist

variable {G : Type*} [Group G]

/-- Proposition 45.10 (i): if `f = f κ` for a homomorphism `κ : G → {±1}`, then `f` vanishes
off the kernel `A` of `κ`. Applied to the character of `ρ ≅ ρ ⊗ κ`. -/
theorem eq_zero_of_mul_sign_eq {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    (κ : G →* ℤˣ) (f : G → R) (hf : ∀ g, f g * ((κ g : ℤ) : R) = f g) :
    ∀ g ∉ κ.ker, f g = 0 := by
  intro g hg
  have hκ : κ g = -1 :=
    (Int.units_eq_one_or (κ g)).resolve_left (by simpa [MonoidHom.mem_ker] using hg)
  have h := hf g
  rw [hκ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg_one] at h
  have h2 : (2 : R) * f g = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Proposition 45.10 (i), second assertion: if `χ = χ κ`, then `⟨f, χ⟩ = 0` for every
function `f` supported on `G ∖ A`, `A = ker κ`. -/
theorem sum_mul_star_eq_zero [Fintype G] {R : Type*} [CommRing R] [StarRing R]
    [NoZeroDivisors R] [CharZero R] (κ : G →* ℤˣ) (χ f : G → R)
    (hχ : ∀ g, χ g * ((κ g : ℤ) : R) = χ g) (hf : ∀ g ∈ κ.ker, f g = 0) :
    ∑ g, f g * star (χ g) = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  by_cases hg : g ∈ κ.ker
  · rw [hf g hg, zero_mul]
  · rw [eq_zero_of_mul_sign_eq κ χ hχ g hg, star_zero, mul_zero]

open Classical in
/-- The extension by zero to `G` of a function on a subgroup `A`. -/
noncomputable def extendByZero {R : Type*} [Zero R] (A : Subgroup G) (ψ : A → R) (g : G) : R :=
  if h : g ∈ A then ψ ⟨g, h⟩ else 0

theorem extendByZero_of_mem {R : Type*} [Zero R] (A : Subgroup G) (ψ : A → R) {g : G}
    (h : g ∈ A) : extendByZero A ψ g = ψ ⟨g, h⟩ := dif_pos h

theorem extendByZero_of_not_mem {R : Type*} [Zero R] (A : Subgroup G) (ψ : A → R) {g : G}
    (h : g ∉ A) : extendByZero A ψ g = 0 := dif_neg h

/-- Frobenius' formula for the character of the induced representation `Ind_A^G ψ`:
`Ind ψ (g) = |A|⁻¹ ∑_{x ∈ G} ψ̇(x g x⁻¹)`, where `ψ̇` is `ψ` extended by zero. -/
noncomputable def ind [Fintype G] {R : Type*} [Field R] (A : Subgroup G) (ψ : A → R) (g : G) :
    R :=
  (Nat.card A : R)⁻¹ * ∑ x : G, extendByZero A ψ (x * g * x⁻¹)

/-- Proposition 45.10 (ii): the character of a representation induced from a normal subgroup
`A` vanishes off `A`. -/
theorem ind_eq_zero_of_not_mem [Fintype G] {R : Type*} [Field R] (A : Subgroup G) [A.Normal]
    (ψ : A → R) {g : G} (hg : g ∉ A) : ind A ψ g = 0 := by
  unfold ind
  rw [Finset.sum_eq_zero, mul_zero]
  intro x _
  apply extendByZero_of_not_mem
  intro hx
  apply hg
  have h := ‹A.Normal›.conj_mem _ hx x⁻¹
  simpa [mul_assoc] using h

/-- Proposition 45.10 (ii): `Ind ψ · κ = Ind ψ` for the homomorphism `κ : G → {±1}` with
kernel `A`, which on characters is `Ind ψ ⊗ κ ≅ Ind ψ`. -/
theorem ind_mul_sign [Fintype G] {R : Type*} [Field R] (κ : G →* ℤˣ) (ψ : κ.ker → R) (g : G) :
    ind κ.ker ψ g * ((κ g : ℤ) : R) = ind κ.ker ψ g := by
  by_cases hg : g ∈ κ.ker
  · rw [MonoidHom.mem_ker.1 hg]; simp
  · rw [ind_eq_zero_of_not_mem _ _ hg, zero_mul]

/-- The conjugate `ψ^c(a) = ψ(c a c⁻¹)` of a homomorphism on a normal subgroup `A`. -/
def conjChar (A : Subgroup G) [A.Normal] (c : G) {M : Type*} [Monoid M] (ψ : A →* M) :
    A →* M where
  toFun a := ψ ⟨c * a * c⁻¹, ‹A.Normal›.conj_mem _ a.2 c⟩
  map_one' := by
    convert ψ.map_one using 2
    ext
    simp
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    ext
    simp only [Subgroup.coe_mul]
    group

theorem conjChar_apply (A : Subgroup G) [A.Normal] (c : G) {M : Type*} [Monoid M]
    (ψ : A →* M) (a : A) :
    conjChar A c ψ a = ψ ⟨c * a * c⁻¹, ‹A.Normal›.conj_mem _ a.2 c⟩ := rfl

/-- If `c` acts on `A` by inversion, then `ψ^c = ψ⁻¹`. -/
theorem conjChar_eq_inv (A : Subgroup G) [A.Normal] {c : G}
    (hinv : ∀ a ∈ A, c * a * c⁻¹ = a⁻¹) {M : Type*} [CommGroup M] (ψ : A →* M) :
    conjChar A c ψ = ψ⁻¹ := by
  ext a
  rw [conjChar_apply, MonoidHom.inv_apply, ← map_inv]
  congr 1
  ext
  simp [hinv a a.2]

/-- An element of order at least `3` is not its own inverse: a character `ψ` of order `m ≥ 3`
satisfies `ψ⁻¹ ≠ ψ`. -/
theorem inv_ne_self_of_three_le_orderOf {M : Type*} [Group M] {x : M} (h : 3 ≤ orderOf x) :
    x⁻¹ ≠ x := by
  intro hx
  have h2 : x ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← hx]; exact inv_mul_cancel x
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
  omega

/-- Proposition 45.10 (ii): for `A` of index `2` and `c ∉ A`, the restriction of `Ind_A^G ψ` to
`A` is `ψ + ψ^c`. -/
theorem ind_apply_of_mem [Fintype G] {R : Type*} [Field R] [CharZero R] (A : Subgroup G)
    [A.Normal] (hA : A.index = 2) {c : G} (hc : c ∉ A) (ψ : A →* Rˣ) (a : A) :
    ind A (fun b => (ψ b : R)) a = ψ a + conjChar A c ψ a := by
  classical
  unfold ind
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G => x ∈ A)]
  -- the terms with `x ∈ A` equal `ψ a`
  have hin : ∀ x ∈ Finset.univ.filter (fun x : G => x ∈ A),
      extendByZero A (fun b => (ψ b : R)) (x * a * x⁻¹) = ψ a := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hmem : x * a * x⁻¹ ∈ A := A.mul_mem (A.mul_mem hx.2 a.2) (A.inv_mem hx.2)
    rw [extendByZero_of_mem A _ hmem]
    have : (⟨x * a * x⁻¹, hmem⟩ : A) = ⟨x, hx.2⟩ * a * (⟨x, hx.2⟩ : A)⁻¹ := rfl
    rw [this, map_mul, map_mul, map_inv, mul_comm (ψ ⟨x, hx.2⟩), mul_assoc, mul_inv_cancel,
      mul_one]
  -- the terms with `x ∉ A` equal `ψ^c a`
  have hout : ∀ x ∈ Finset.univ.filter (fun x : G => ¬ x ∈ A),
      extendByZero A (fun b => (ψ b : R)) (x * a * x⁻¹) = conjChar A c ψ a := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hy : c⁻¹ * x ∈ A := by
      rw [Subgroup.mul_mem_iff_of_index_two hA]
      exact iff_of_false (fun h => hc (by simpa using A.inv_mem h)) hx.2
    set y : A := ⟨c⁻¹ * x, hy⟩
    have hmem : x * a * x⁻¹ ∈ A := ‹A.Normal›.conj_mem _ a.2 x
    rw [extendByZero_of_mem A _ hmem]
    have hya : (y * a * y⁻¹ : A) = ⟨c⁻¹ * (x * a * x⁻¹) * c, by
        simpa using ‹A.Normal›.conj_mem _ hmem c⁻¹⟩ := by
      ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, y]
      group
    have hconj : conjChar A c ψ (y * a * y⁻¹) = ψ ⟨x * a * x⁻¹, hmem⟩ := by
      rw [hya, conjChar_apply]
      congr 2
      simp only
      group
    rw [← hconj, map_mul, map_mul, map_inv, mul_comm (conjChar A c ψ y), mul_assoc,
      mul_inv_cancel, mul_one]
  rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const, Finset.sum_const]
  -- both pieces have `|A|` elements
  have hcardA : (Finset.univ.filter (fun x : G => x ∈ A)).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  have hcardG : Fintype.card G = 2 * Nat.card A := by
    rw [← Nat.card_eq_fintype_card, ← A.card_mul_index, hA, mul_comm]
  have hcardB : (Finset.univ.filter (fun x : G => ¬ x ∈ A)).card = Nat.card A := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : G => x ∈ A)
    rw [Finset.card_univ, hcardG, hcardA] at this
    omega
  rw [hcardA, hcardB, nsmul_eq_mul, nsmul_eq_mul, ← mul_add, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_mul]

/-- A complex value of a homomorphism on a finite group has absolute value `1`. -/
theorem normSq_hom_eq_one {A : Type*} [Group A] [Finite A] (ψ : A →* ℂˣ) (a : A) :
    Complex.normSq (ψ a : ℂ) = 1 := by
  have h : (ψ a : ℂ) ^ Nat.card A = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne', one_pow]

/-- Proposition 45.10 (ii), irreducibility: for `A` of index `2`, `c ∉ A` and a character
`ψ : A → ℂˣ` with `ψ^c ≠ ψ`, the induced character has norm one,
`⟨Ind ψ, Ind ψ⟩ = |G|⁻¹ ∑_g |Ind ψ (g)|² = 1`, which is the criterion for `Ind ψ` to be
irreducible. -/
theorem norm_ind_eq_one [Fintype G] (A : Subgroup G) [A.Normal] (hA : A.index = 2) {c : G}
    (hc : c ∉ A) (ψ : A →* ℂˣ) (hψ : conjChar A c ψ ≠ ψ) :
    (Nat.card G : ℝ)⁻¹ * ∑ g, Complex.normSq (ind A (fun b => (ψ b : ℂ)) g) = 1 := by
  classical
  set ψ' := conjChar A c ψ
  -- the sum runs over `A`
  have hsum : ∑ g, Complex.normSq (ind A (fun b => (ψ b : ℂ)) g)
      = ∑ a : A, Complex.normSq ((ψ a : ℂ) + ψ' a) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G => x ∈ A)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun x : G => ¬ x ∈ A)), add_zero]
    · rw [Finset.sum_subtype (Finset.univ.filter (fun x : G => x ∈ A)) (p := (· ∈ A))
        (by simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ind_apply_of_mem A hA hc ψ a]
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [ind_eq_zero_of_not_mem A _ hx.2, map_zero]
  -- orthogonality of the two different characters `ψ` and `ψ^c` of `A`
  have horth : ∑ a : A, (ψ a : ℂ) * (starRingEnd ℂ) (ψ' a) = 0 := by
    let φ : A →* ℂ := (Units.coeHom ℂ).comp (ψ * ψ'⁻¹)
    have hφ : φ ≠ 1 := by
      intro h
      apply hψ
      ext a
      have ha := congrArg (fun f : A →* ℂ => f a) h
      simp only [φ, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
        Units.coeHom_apply, MonoidHom.one_apply] at ha
      have := congrArg (fun z => z * (ψ' a : ℂ)) ha
      simp only [Units.val_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] at this
      exact this.symm
    have h0 := sum_hom_units_eq_zero φ hφ
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
    simp only [φ, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Units.coeHom_apply, Units.val_mul]
    congr 1
    rw [Units.val_inv_eq_inv_val, Complex.inv_def, normSq_hom_eq_one, inv_one,
      Complex.ofReal_one, mul_one]
  have hterm : ∀ a : A, Complex.normSq ((ψ a : ℂ) + ψ' a)
      = 2 + 2 * ((ψ a : ℂ) * (starRingEnd ℂ) (ψ' a)).re := by
    intro a
    rw [Complex.normSq_add, normSq_hom_eq_one, normSq_hom_eq_one]
    ring
  rw [hsum, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Complex.re_sum, horth, Complex.zero_re, mul_zero, add_zero,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hcardG : (Nat.card G : ℝ) = 2 * Nat.card A := by
    rw [← A.card_mul_index, hA]; push_cast; ring
  rw [hcardG]
  have : (Nat.card A : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  field_simp

/-- Proposition 45.10 (ii) for ring class characters: if `c ∉ A`, `A` has index `2`, `c` acts on
`A` by inversion, and `ψ : A → ℂˣ` has order `m ≥ 3`, then `ψ^c = ψ⁻¹ ≠ ψ`, so `Ind ψ` has norm
one, and `Ind ψ · κ = Ind ψ` by `ind_mul_sign`. -/
theorem norm_ind_eq_one_of_inversion [Fintype G] (A : Subgroup G) [A.Normal]
    (hA : A.index = 2) {c : G} (hc : c ∉ A) (hinv : ∀ a ∈ A, c * a * c⁻¹ = a⁻¹)
    (ψ : A →* ℂˣ) (hψ : 3 ≤ orderOf ψ) :
    (Nat.card G : ℝ)⁻¹ * ∑ g, Complex.normSq (ind A (fun b => (ψ b : ℂ)) g) = 1 := by
  apply norm_ind_eq_one A hA hc ψ
  rw [conjChar_eq_inv A hinv ψ]
  exact inv_ne_self_of_three_le_orderOf hψ

/-- Proposition 45.10 (ii): in the basis `v, ρ(c) v` the matrix of `ρ_ψ(c)` is
`[[0, 1], [1, 0]]`; it squares to `1`, has the eigenvectors `(1, 1)` and `(1, -1)` with
eigenvalues `1` and `-1`, and is not scalar. -/
theorem swap_matrix_props {R : Type*} [CommRing R] [Nontrivial R] :
    !![(0 : R), 1; 1, 0] * !![(0 : R), 1; 1, 0] = 1 ∧
    (!![(0 : R), 1; 1, 0]).mulVec ![1, 1] = ![1, 1] ∧
    (!![(0 : R), 1; 1, 0]).mulVec ![1, -1] = -![1, -1] ∧
    ∀ a : R, !![(0 : R), 1; 1, 0] ≠ a • (1 : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro a h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01

end Twist

/-! ### Theorem 45.9: the permutation character and the commutator subgroup -/

section Reach

variable {G : Type*} [Group G]

/-- The permutation character of `G` on `G ⧸ H`, the character of `Ind_H^G 1`: the number of
cosets `x H` fixed by `g`. -/
noncomputable def permChar (H : Subgroup G) (g : G) : ℕ :=
  Nat.card (MulAction.fixedBy (G ⧸ H) g)

theorem permChar_one (H : Subgroup G) : permChar H 1 = H.index := by
  unfold permChar
  rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  rfl

/-- Theorem 45.9: Frobenius' formula for `Ind_H^G 1` is the permutation character; the value of
`Ind_H^G 1` at `g` is the number of cosets `x H` fixed by `g`. -/
theorem ind_one_eq_permChar [Fintype G] {R : Type*} [Field R] [CharZero R] (H : Subgroup G)
    (g : G) : ind H (fun _ => (1 : R)) g = permChar H g := by
  classical
  have hset : (QuotientGroup.mk ⁻¹' MulAction.fixedBy (G ⧸ H) g : Set G)
      = {y | y⁻¹ * g * y ∈ H} := by
    ext y
    simp only [Set.mem_preimage, MulAction.mem_fixedBy, Set.mem_ofPred_eq]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← inv_mem_iff]
    simp [mul_assoc]
  have hcard : Nat.card {y : G | y⁻¹ * g * y ∈ H} = Nat.card H * permChar H g := by
    rw [← hset, QuotientGroup.card_preimage_mk]
    rfl
  have hterm : ∀ y : G, extendByZero H (fun _ => (1 : R)) (y⁻¹ * g * y)
      = if y⁻¹ * g * y ∈ H then 1 else 0 := by
    intro y
    by_cases h : y⁻¹ * g * y ∈ H
    · rw [extendByZero_of_mem _ _ h, if_pos h]
    · rw [extendByZero_of_not_mem _ _ h, if_neg h]
  have hsum : ∑ x : G, extendByZero H (fun _ => (1 : R)) (x * g * x⁻¹)
      = (Nat.card {y : G | y⁻¹ * g * y ∈ H} : R) := by
    rw [Fintype.sum_equiv (Equiv.inv G) _ (fun y => extendByZero H (fun _ => (1 : R))
      (y⁻¹ * g * y)) (fun x => by simp only [Equiv.inv_apply, inv_inv])]
    simp only [hterm]
    rw [Finset.sum_boole, Nat.card_eq_card_toFinset, Set.toFinset_ofPred]
  unfold ind
  rw [hsum, hcard, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_mul]

/-- `g` lies in the normal core `⋂ x H x⁻¹` exactly when it fixes every coset `x H`. -/
theorem mem_normalCore_iff_forall_smul (H : Subgroup G) (g : G) :
    g ∈ H.normalCore ↔ ∀ q : G ⧸ H, g • q = q := by
  rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  simp [MulAction.toPerm_apply]

/-- Theorem 45.9: the permutation character takes the value `[G : H]` at `g` exactly when `g`
fixes every coset, that is, when `g` lies in the normal core of `H`. -/
theorem permChar_eq_index_iff (H : Subgroup G) [H.FiniteIndex] (g : G) :
    permChar H g = H.index ↔ g ∈ H.normalCore := by
  rw [mem_normalCore_iff_forall_smul]
  unfold permChar
  constructor
  · intro h q
    have hbij : Function.Bijective
        (Subtype.val : MulAction.fixedBy (G ⧸ H) g → G ⧸ H) :=
      Subtype.val_injective.bijective_of_nat_card_le (by rw [h]; rfl)
    obtain ⟨⟨q', hq'⟩, rfl⟩ := hbij.2 q
    exact hq'
  · intro h
    have : MulAction.fixedBy (G ⧸ H) g = Set.univ :=
      Set.eq_univ_of_forall fun q => MulAction.mem_fixedBy.2 (h q)
    rw [this, Nat.card_univ]
    rfl

/-- If the permutation character is constant on a subgroup `N` of `G`, then `N` lies in the
normal core of `H`. -/
theorem le_normalCore_of_permChar_eq (H : Subgroup G) [H.FiniteIndex] (N : Subgroup G)
    (h : ∀ g ∈ N, permChar H g = permChar H 1) : N ≤ H.normalCore := by
  intro g hg
  rw [← permChar_eq_index_iff, ← permChar_one]
  exact h g hg

/-- Theorem 45.9, (i) ⇒ (ii): if `a · Ind_H^G 1 = ∑_j n_j χ_j` as class functions, with `a ≠ 0`,
integers `n_j` and one-dimensional characters `χ_j`, then the commutator subgroup `[G, G]` lies
in the normal core of `H`. -/
theorem commutator_le_normalCore {K : Type*} [Field K] [CharZero K] (H : Subgroup G)
    [H.FiniteIndex] {ι : Type*} (s : Finset ι) (a : ℕ) (ha : a ≠ 0) (n : ι → ℤ)
    (χ : ι → G →* Kˣ) (h : ∀ g, (a : K) * permChar H g = ∑ j ∈ s, (n j : K) * χ j g) :
    commutator G ≤ H.normalCore := by
  apply le_normalCore_of_permChar_eq
  intro g hg
  have hχ : ∀ j, χ j g = 1 := fun j => Abelianization.commutator_subset_ker (χ j) hg
  have h1 := h g
  have h2 := h 1
  simp only [hχ, map_one] at h1 h2
  rw [← h2] at h1
  have := mul_left_cancel₀ (Nat.cast_ne_zero.2 ha) h1
  exact_mod_cast this

/-- Theorem 45.9, (i) ⇒ (ii): under the same hypotheses `[G, G] ≤ H`, so the fixed field of `H`
lies in the abelian field fixed by `[G, G]`. -/
theorem commutator_le_of_eq_sum {K : Type*} [Field K] [CharZero K] (H : Subgroup G)
    [H.FiniteIndex] {ι : Type*} (s : Finset ι) (a : ℕ) (ha : a ≠ 0) (n : ι → ℤ)
    (χ : ι → G →* Kˣ) (h : ∀ g, (a : K) * permChar H g = ∑ j ∈ s, (n j : K) * χ j g) :
    commutator G ≤ H :=
  (commutator_le_normalCore H s a ha n χ h).trans H.normalCore_le

end Reach

end ReadableRH.TwoGroupsAndReach
