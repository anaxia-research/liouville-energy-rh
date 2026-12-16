import Mathlib

/-!
# The finite residual strip and the closure theorem (Appendix I)

The deduction in Theorem I.1(v), Corollary I.2 and Theorem I.3 of the paper
"Proof of the Grand Riemann Hypothesis", from the analytic inputs that the paper proves
by the explicit formula. Those inputs enter as hypotheses:

* the stamps `S i` are non-increasing on `(0, ∞)` (Section 24);
* the analytic bound `S i L ≥ log N_i - C - 8.32 e^{L/2}` (Theorem 26.10 and Corollary 26.11,
  with `C = 2 log 2π + 2γ₀`);
* every window of length at most `log 8` is sealed (Proposition 26.15), and every window of
  length at most `log 10` outside the isogeny classes 11a, 14a, 15a, 17a (Proposition 26.17);
* only finitely many curves have conductor at most `X` (Shafarevich's theorem);
* the Riemann hypothesis for a curve is the statement that its sealed set is the whole
  half-line (Theorem 26.8, through Weil's criterion).

From them we prove: the residual set is finite at every length and empty up to `log 8`
(`residual_finite`, `residual_empty_of_le`), and up to `log 10` it lies in the four
exceptional classes (`residual_subset_exceptional`); it grows with the length (`residual_mono`);
a curve lies in it only beyond `2 log ((log N - C) / 8.32)`, a bound that blows up with the
conductor (`sealed_below_blowup`, `blowup_tendsto`); and the Riemann hypothesis for every curve
is equivalent to the residual set being empty at every length (`closure_equivalence`).
`closure_theorem` collects these statements. The counts of the window data at `log 9` and
`log 10` (Lemma 26.14(iv)) are `window_nine_data_card` and `window_ten_data_card`.
-/

namespace GaloisGRH.ResidualStrip

open Real Set Filter Topology

/-- The sealed set of a stamp: the lengths `L > 0` with `S L ≥ 0`. -/
def sealedSet (S : ℝ → ℝ) : Set ℝ := {L | 0 < L ∧ 0 ≤ S L}

/-- The residual set at length `L`: the members whose window of length `L` is not sealed. -/
def residual {ι : Type*} (S : ι → ℝ → ℝ) (L : ℝ) : Set ι := {i | L ∉ sealedSet (S i)}

/-- The analytic bound seals every length at which the conductor exceeds it. -/
theorem sealed_of_conductor (S : ℝ → ℝ) (N C L : ℝ) (hL : 0 < L)
    (hS : Real.log N - C - 8.32 * Real.exp (L / 2) ≤ S L)
    (hN : C + 8.32 * Real.exp (L / 2) < Real.log N) :
    L ∈ sealedSet S :=
  ⟨hL, by linarith⟩

/-- Corollary I.2(i): every member of the residual set at length `L` has
`log N ≤ C + 8.32 e^{L/2}`. -/
theorem residual_subset {ι : Type*} (S : ι → ℝ → ℝ) (N : ι → ℝ) (C : ℝ)
    (hS : ∀ i L, 0 < L → Real.log (N i) - C - 8.32 * Real.exp (L / 2) ≤ S i L)
    (L : ℝ) (hL : 0 < L) :
    residual S L ⊆ {i | Real.log (N i) ≤ C + 8.32 * Real.exp (L / 2)} := by
  intro i hi
  by_contra h
  exact hi (sealed_of_conductor (S i) (N i) C L hL (hS i L hL) (not_le.mp h))

/-- Corollary I.2(i): with Shafarevich's theorem, the residual set is finite at every length. -/
theorem residual_finite {ι : Type*} (S : ι → ℝ → ℝ) (N : ι → ℝ) (C : ℝ)
    (hN : ∀ i, 0 < N i)
    (hS : ∀ i L, 0 < L → Real.log (N i) - C - 8.32 * Real.exp (L / 2) ≤ S i L)
    (hfin : ∀ X : ℝ, {i | N i ≤ X}.Finite)
    (L : ℝ) (hL : 0 < L) :
    (residual S L).Finite := by
  refine (hfin (Real.exp (C + 8.32 * Real.exp (L / 2)))).subset ?_
  intro i hi
  have h : Real.log (N i) ≤ C + 8.32 * Real.exp (L / 2) := residual_subset S N C hS L hL hi
  show N i ≤ Real.exp (C + 8.32 * Real.exp (L / 2))
  exact (Real.log_le_iff_le_exp (hN i)).mp h

/-- Corollary I.2(ii): the residual set is empty at every length up to `L₀` when every
window of length at most `L₀` is sealed (in the paper `L₀ = log 8`). -/
theorem residual_empty_of_le {ι : Type*} (S : ι → ℝ → ℝ) (L₀ : ℝ)
    (h₀ : ∀ i L, 0 < L → L ≤ L₀ → 0 ≤ S i L) (L : ℝ) (hL : 0 < L) (hL₀ : L ≤ L₀) :
    residual S L = ∅ := by
  refine Set.subset_empty_iff.mp fun i hi => ?_
  exact (hi ⟨hL, h₀ i L hL hL₀⟩).elim

/-- Corollary I.2(ii), second statement: if every member outside a set `E` has every window of
length at most `L₁` sealed, then for `0 < L ≤ L₁` the residual set lies in `E` (in the paper
`L₁ = log 10` and `E` is the set of curves in the isogeny classes 11a, 14a, 15a and 17a,
Proposition 26.17). -/
theorem residual_subset_exceptional {ι : Type*} (S : ι → ℝ → ℝ) (E : Set ι) (L₁ : ℝ)
    (h₁ : ∀ i, i ∉ E → ∀ L, 0 < L → L ≤ L₁ → 0 ≤ S i L) (L : ℝ) (hL : 0 < L) (hL₁ : L ≤ L₁) :
    residual S L ⊆ E := by
  intro i hi
  by_contra h
  exact hi ⟨hL, h₁ i h L hL hL₁⟩

/-- Corollary I.2(iii): the residual set grows with the length. -/
theorem residual_mono {ι : Type*} (S : ι → ℝ → ℝ) (hanti : ∀ i, AntitoneOn (S i) (Ioi 0))
    (L L' : ℝ) (hL : 0 < L) (hLL' : L ≤ L') :
    residual S L ⊆ residual S L' := by
  intro i hi hL'
  apply hi
  refine ⟨hL, ?_⟩
  have h2 : S i L' ≤ S i L := hanti i hL (lt_of_lt_of_le hL hLL') hLL'
  linarith [hL'.2]

/-- Corollary I.2(iii): a member of the residual set at `L` has every sealed length below `L`,
so `L` is at least its Cantor length. -/
theorem lt_of_mem_residual {ι : Type*} (S : ι → ℝ → ℝ) (hanti : ∀ i, AntitoneOn (S i) (Ioi 0))
    (i : ι) (L L' : ℝ) (hL : 0 < L) (hi : i ∈ residual S L) (hL' : L' ∈ sealedSet (S i)) :
    L' < L := by
  by_contra h
  apply hi
  refine ⟨hL, ?_⟩
  have := hanti i hL hL'.1 (not_lt.mp h)
  linarith [hL'.2]

/-- Theorem I.1(v): if `c = log N - C > 8.32`, every length `0 < L < 2 log (c / 8.32)` is sealed. -/
theorem sealed_below_blowup (S : ℝ → ℝ) (N C : ℝ)
    (hS : ∀ L, 0 < L → Real.log N - C - 8.32 * Real.exp (L / 2) ≤ S L)
    (hc : 8.32 < Real.log N - C) (L : ℝ) (hL : 0 < L)
    (hLc : L < 2 * Real.log ((Real.log N - C) / 8.32)) :
    L ∈ sealedSet S := by
  refine sealed_of_conductor S N C L hL (hS L hL) ?_
  have hpos : 0 < (Real.log N - C) / 8.32 := by
    apply div_pos <;> linarith
  have h1 : L / 2 < Real.log ((Real.log N - C) / 8.32) := by linarith
  have h2 : Real.exp (L / 2) < (Real.log N - C) / 8.32 := by
    calc Real.exp (L / 2) < Real.exp (Real.log ((Real.log N - C) / 8.32)) := Real.exp_lt_exp.mpr h1
      _ = (Real.log N - C) / 8.32 := Real.exp_log hpos
  have h3 : 8.32 * Real.exp (L / 2) < Real.log N - C := by
    have := mul_lt_mul_of_pos_left h2 (by norm_num : (0:ℝ) < 8.32)
    rwa [mul_div_cancel₀ _ (by norm_num : (8.32:ℝ) ≠ 0)] at this
  linarith

/-- Theorem I.1(v): the guaranteed length `2 log ((log N - C) / 8.32)` blows up with the
conductor. -/
theorem blowup_tendsto (C : ℝ) :
    Tendsto (fun N : ℝ => 2 * Real.log ((Real.log N - C) / 8.32)) atTop atTop := by
  have h1 : Tendsto (fun N : ℝ => (Real.log N - C) / 8.32) atTop atTop := by
    have := (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -C)))
    simp only [← sub_eq_add_neg] at this
    exact this.atTop_div_const (by norm_num)
  exact (Real.tendsto_log_atTop.comp h1).const_mul_atTop (by norm_num)

/-- Theorem I.3(iv): the residual set is empty at every length exactly when every sealed
set is the whole half-line. -/
theorem residual_empty_iff {ι : Type*} (S : ι → ℝ → ℝ) :
    (∀ L, 0 < L → residual S L = ∅) ↔ ∀ i, sealedSet (S i) = Ioi 0 := by
  constructor
  · intro h i
    ext L
    refine ⟨fun hL => hL.1, fun hL => ?_⟩
    have hL' : (0:ℝ) < L := hL
    by_contra hn
    have hmem : i ∈ residual S L := hn
    rw [h L hL'] at hmem
    exact hmem
  · intro h L hL
    refine Set.subset_empty_iff.mp fun i hi => ?_
    exact (hi (by rw [h i]; exact hL)).elim

/-- Theorem I.3(iv): given the tube equivalence of Theorem 26.8 for each member, the
Riemann hypothesis for every member is equivalent to the residual set being empty at every
length. -/
theorem closure_equivalence {ι : Type*} (S : ι → ℝ → ℝ) (RH : ι → Prop)
    (htube : ∀ i, RH i ↔ sealedSet (S i) = Ioi 0) :
    (∀ i, RH i) ↔ ∀ L, 0 < L → residual S L = ∅ := by
  rw [residual_empty_iff]
  exact forall_congr' htube

/-- The closure theorem of Appendix I, in the form of Theorem I.3(ii)–(iv): from the analytic
inputs listed in the module docstring, the residual set is finite at every length, empty up to
`L₀`, non-decreasing in the length; every length below `2 log ((log N - C) / 8.32)` is sealed for
a member of conductor `N`; and the Riemann hypothesis for every member is equivalent to the
residual set being empty at every length. -/
theorem closure_theorem {ι : Type*} (S : ι → ℝ → ℝ) (N : ι → ℝ) (C L₀ : ℝ) (RH : ι → Prop)
    (hN : ∀ i, 0 < N i)
    (hanti : ∀ i, AntitoneOn (S i) (Ioi 0))
    (hS : ∀ i L, 0 < L → Real.log (N i) - C - 8.32 * Real.exp (L / 2) ≤ S i L)
    (h₀ : ∀ i L, 0 < L → L ≤ L₀ → 0 ≤ S i L)
    (hfin : ∀ X : ℝ, {i | N i ≤ X}.Finite)
    (htube : ∀ i, RH i ↔ sealedSet (S i) = Ioi 0) :
    (∀ L, 0 < L → (residual S L).Finite) ∧
    (∀ L, 0 < L → L ≤ L₀ → residual S L = ∅) ∧
    (∀ L L', 0 < L → L ≤ L' → residual S L ⊆ residual S L') ∧
    (∀ i, 8.32 < Real.log (N i) - C → ∀ L, 0 < L →
      L < 2 * Real.log ((Real.log (N i) - C) / 8.32) → L ∈ sealedSet (S i)) ∧
    ((∀ i, RH i) ↔ ∀ L, 0 < L → residual S L = ∅) :=
  ⟨fun L hL => residual_finite S N C hN hS hfin L hL,
   fun L hL hL₀ => residual_empty_of_le S L₀ h₀ L hL hL₀,
   fun L L' hL hLL' => residual_mono S hanti L L' hL hLL',
   fun i hc L hL hLc => sealed_below_blowup (S i) (N i) C (hS i) hc L hL hLc,
   closure_equivalence S RH htube⟩

/-! ### The window data at `log 9` and `log 10` (Lemma 26.14) -/

/-- Lemma 26.14(i) at `p = 2`: at good reduction `s₈ = a₂ s₄ - 2 s₂ = a₂³ - 6 a₂`, where
`s₄ = a₂² - 2·2`. -/
theorem s_eight_good (a : ℤ) : a * (a ^ 2 - 2 * 2) - 2 * a = a ^ 3 - 6 * a := by ring

/-- Lemma 26.14(i) at `p = 3`: at good reduction `s₉ = a₃² - 2·3`. -/
theorem s_nine_good (a : ℤ) : a ^ 2 - 2 * 3 = a ^ 2 - 6 := by ring

/-- The entries `(s₂, s₄, s₈)` of the window datum: `(a, a² - 4, a³ - 6a)` with `|a| ≤ 2` at good
reduction, `(±1, 1, ±1)` at multiplicative and `(0, 0, 0)` at additive reduction. -/
def dataAtTwo : Finset (ℤ × ℤ × ℤ) :=
  ({-2, -1, 0, 1, 2} : Finset ℤ).image (fun a => (a, a ^ 2 - 4, a ^ 3 - 6 * a)) ∪
    {(1, 1, 1), (-1, 1, -1), (0, 0, 0)}

/-- The eight values of `(s₂, s₄, s₈)`: `s₈` adds no new values at `log 9`. -/
theorem dataAtTwo_card : dataAtTwo.card = 8 := by decide

/-- The entries `(s₃, s₉)`: `(a, a² - 6)` with `|a| ≤ 3` at good reduction, `(±1, 1)` at
multiplicative and `(0, 0)` at additive reduction. -/
def dataAtThree : Finset (ℤ × ℤ) :=
  ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).image (fun a => (a, a ^ 2 - 6)) ∪ {(1, 1), (-1, 1), (0, 0)}

/-- The ten values of `(s₃, s₉)`. -/
theorem dataAtThree_card : dataAtThree.card = 10 := by decide

/-- Lemma 26.14(iv) at `log 9`: with `|a₅| ≤ 4` and `|a₇| ≤ 5`, the datum
`(s₂, s₃, s₄, s₅, s₇, s₈)` takes at most `5544` values, as at `log 8`. -/
theorem window_nine_data_card :
    dataAtTwo.card * (Finset.Icc (-3 : ℤ) 3).card * (Finset.Icc (-4 : ℤ) 4).card *
      (Finset.Icc (-5 : ℤ) 5).card = 5544 := by
  rw [dataAtTwo_card]; decide

/-- Lemma 26.14(iv) at `log 10`: the datum `(s₂, s₃, s₄, s₅, s₇, s₈, s₉)` takes at most `7920`
values. -/
theorem window_ten_data_card :
    dataAtTwo.card * dataAtThree.card * (Finset.Icc (-4 : ℤ) 4).card *
      (Finset.Icc (-5 : ℤ) 5).card = 7920 := by
  rw [dataAtTwo_card, dataAtThree_card]; decide

end GaloisGRH.ResidualStrip
