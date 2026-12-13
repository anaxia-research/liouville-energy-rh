import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-!
# First consequences of the extended Riemann hypothesis

Consequences derived from the theorems of the OpenAI formalization of the
extended Riemann hypothesis (release of 12 December 2026).
-/

namespace GaloisGRH

open Complex

/-- The Riemann zeta function has no zero in the half-plane `re s > 1/2`. -/
theorem riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · intro hz
    have h1 : s ≠ 1 := by
      rintro rfl
      simp at h
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at hs
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have := OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis s hz htriv h1
    linarith

/-- Every trivial zero of a Dirichlet `L`-function is a non-positive integer. -/
theorem trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ z ∈ OAI.NumberTheory.GRH.trivialZeros χ, z ≤ 0 := by
  intro z hz
  unfold OAI.NumberTheory.GRH.trivialZeros at hz
  split_ifs at hz <;> obtain ⟨n, rfl⟩ := hz <;> omega

theorem not_mem_trivialZeros_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : s ∉ (Int.cast : ℤ → ℂ) '' OAI.NumberTheory.GRH.trivialZeros χ := by
  rintro ⟨z, hz, rfl⟩
  have := trivialZeros_nonpos χ z hz
  have h' : ((z : ℂ)).re = (z : ℝ) := by simp
  rw [h'] at hs
  have : (z : ℝ) ≤ 0 := by exact_mod_cast this
  linarith

/-- For a primitive Dirichlet character, `L(χ, s)` has no zero in `re s > 1/2`
(apart from the pole of the trivial character at `s = 1`). -/
theorem LFunction_ne_zero_of_half_lt_re_of_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re)
    (hχs : χ ≠ 1 ∨ s ≠ 1) : χ.LFunction s ≠ 0 := by
  rcases le_or_gt 1 s.re with h | h
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h
  · intro hz
    have := OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hz
      (not_mem_trivialZeros_of_re_pos χ (by linarith))
    linarith

/-- A finite Euler factor `1 - a p^{-s}` with `‖a‖ ≤ 1` does not vanish on `re s > 0`. -/
theorem one_sub_ne_zero {p : ℕ} (hp : p.Prime) {a : ℂ} (ha : ‖a‖ ≤ 1) {s : ℂ}
    (hs : 0 < s.re) : 1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : a * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    norm_natCast_cpow_of_pos hp.pos (-s)
  have hlt : (p : ℝ) ^ (-s).re < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp.one_lt
    · simp; linarith
  have : ‖a * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hn]
    calc ‖a‖ * (p : ℝ) ^ (-s).re ≤ 1 * (p : ℝ) ^ (-s).re := by
          gcongr
      _ < 1 := by rw [one_mul]; exact hlt
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

/-- **GRH for every Dirichlet character**, primitive or not: `L(χ, s)` has no zero in
`re s > 1/2`, apart from the pole of a principal character at `s = 1`. -/
theorem LFunction_ne_zero_of_half_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : χ.LFunction s ≠ 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter
  have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ :=
    χ.changeLevel_primitiveCharacter
  rw [← hχ, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs1)]
  refine mul_ne_zero
    (LFunction_ne_zero_of_half_lt_re_of_primitive ψ hψ hs (Or.inr hs1)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact one_sub_ne_zero (Nat.prime_of_mem_primeFactors hp)
    (DirichletCharacter.norm_le_one ψ _) (by linarith)

/-- **GRH for every Dirichlet character**, in the critical-strip form. -/
theorem LFunction_zero_re_eq_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : χ.LFunction s = 0) : s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- below the line: the zero is a zero of the primitive `L`-function or of a finite
    -- Euler factor, and the latter vanish only on `re s = 0`
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set ψ := χ.primitiveCharacter
    have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ :=
      χ.changeLevel_primitiveCharacter
    rw [← hχ, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ
      (Or.inr hs1)] at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · exact hne (OAI.NumberTheory.GRH.generalized_riemann_hypothesis _ ψ hψ s hz
        (not_mem_trivialZeros_of_re_pos ψ h0))
    · rw [Finset.prod_eq_zero_iff] at hz
      obtain ⟨p, hp, hp0⟩ := hz
      exact one_sub_ne_zero (Nat.prime_of_mem_primeFactors hp)
        (DirichletCharacter.norm_le_one ψ _) h0 hp0
  · exact LFunction_ne_zero_of_half_lt_re χ hgt hs1 hz

/-- **ERH**, zero-free form: every holomorphic continuation of the Dedekind zeta function
of a number field has no zero with `1/2 < re s < 1`. -/
theorem dedekindZeta_ne_zero (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : OAI.NumberTheory.ERH.IsDedekindZeta K Z) {s : ℂ} (h0 : 1 / 2 < s.re)
    (h1 : s.re < 1) : Z s ≠ 0 := by
  intro hz
  have := OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z hZ s (by linarith) h1 hz
  linarith

/-- Finite-order Hecke `L`-functions over every number field have no zero with
`1/2 < re s < 1`, after omitting any finite set of Euler factors. -/
theorem heckeLFunction_zero_free (K : Type) [Field K] [NumberField K]
    (χ : OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCharacter K) :
    ∃ D, OAI.NumberTheory.ExtendedRiemannHypothesis.HasHeckeEulerFactors χ D ∧
      ∀ S, ∃ L, OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction D S L ∧
        ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → L s ≠ 0 := by
  obtain ⟨D, hD, h⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction K χ
  refine ⟨D, hD, fun S => ?_⟩
  obtain ⟨L, hL, -, hreg⟩ := h S
  refine ⟨L, hL, fun s h0 h1 => (hreg s (by linarith) h1 ?_).2⟩
  intro he; rw [he] at h0; linarith

/-- Artin `L`-functions over every number field have no zero and no pole with
`1/2 < re s < 1`, after omitting any finite set of Euler factors. -/
theorem artinLFunction_regular (K F : Type) [Field K] [Field F] [NumberField K]
    [NumberField F] [Algebra K F] [IsGalois K F] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V) :
    ∃ D, OAI.NumberTheory.ExtendedRiemannHypothesis.HasArtinEulerFactors ρ D ∧
      ∀ S, ∃ L, OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction D S L ∧
        ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → AnalyticAt ℂ L s ∧ L s ≠ 0 := by
  obtain ⟨D, hD, h⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction K F V ρ
  refine ⟨D, hD, fun S => ?_⟩
  obtain ⟨L, hL, hreg⟩ := h S
  refine ⟨L, hL, fun s h0 h1 => hreg s (by linarith) h1 ?_⟩
  intro he; rw [he] at h0; linarith

end GaloisGRH
