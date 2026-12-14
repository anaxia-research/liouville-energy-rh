import GaloisGRH.TubeEquivalences

/-!
# Bhattacharjee's higher tube (Appendix G)

The steps of Theorem G.1, Corollaries G.2 and G.4 and Theorem G.5 of the paper
"Proof of the Grand Riemann Hypothesis" that do not use the explicit formula, for a
cuspidal automorphic representation `π` of `GL_n` with `δ_n = 1 / (n² + 1)`:

* the exponent: `1 / (1 - δ_n) = (n² + 1) / n²` (`one_div_one_sub_delta`), and the partial
  summation factor `1 + δ / (1 - δ) = 1 / (1 - δ)` (`partial_summation_factor`);
* the constant of the prime powers: `2 n · 1.03883 · (n² + 1) / n² < 2.08 (n + 1/n)`
  (`prime_constant`);
* the archimedean term: `Re 1/(k + σ + it) ≤ 1/(k + σ)` (`re_inv_le`), and a parameter
  with real part at least `δ_n / 2` costs at most `2 (n² + 1)` (`inv_le_of_half_delta`);
* the sealed length: below `ℓ_n(N) = (n² + 1)/n² · log ((log N - c_n) / D)` the bound
  `log N - c_n - D e^{(1 - δ_n) L}` is positive (`sealed_length`), and it is positive for
  every `L` once `log N > c_n + D e^{(1 - δ_n) L}` (`sealed_of_conductor`);
* the higher tube `T` of a family of stamps is the whole product exactly when every sealed set
  is the whole half-line (`higherTube_eq_iff`), and, given Weil's criterion for each member,
  exactly when the Riemann hypothesis holds for every member (`higherTube_eq_iff_forall`);
* Theorem G.5: for one `π`, the Riemann hypothesis, a full sealed set and a zero Cantor limit
  are equivalent (`gln_equivalences`), and if they fail the Cantor limit is negative
  (`cantor_limit_neg`).
-/

namespace GaloisGRH.HigherTube

open Set Filter Topology

/-- `δ_n = 1 / (n² + 1)`. -/
noncomputable def delta (n : ℝ) : ℝ := 1 / (n ^ 2 + 1)

/-- Theorem G.1: `1 / (1 - δ_n) = (n² + 1) / n²` for `n ≠ 0`. -/
theorem one_div_one_sub_delta {n : ℝ} (hn : n ≠ 0) :
    1 / (1 - delta n) = (n ^ 2 + 1) / n ^ 2 := by
  unfold delta
  have h1 : n ^ 2 + 1 ≠ 0 := by positivity
  have h2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  field_simp
  ring

/-- Theorem G.1: `1 - δ_n = n² / (n² + 1)`. -/
theorem one_sub_delta (n : ℝ) : 1 - delta n = n ^ 2 / (n ^ 2 + 1) := by
  unfold delta
  have h1 : n ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Theorem G.1: `0 < δ_n < 1` for `n ≠ 0`. -/
theorem delta_pos_lt_one {n : ℝ} (hn : n ≠ 0) : 0 < delta n ∧ delta n < 1 := by
  unfold delta
  have h2 : 0 < n ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- Theorem G.1 (partial summation): `1 + δ / (1 - δ) = 1 / (1 - δ)` for `δ ≠ 1`. -/
theorem partial_summation_factor {δ : ℝ} (hδ : δ ≠ 1) :
    1 + δ / (1 - δ) = 1 / (1 - δ) := by
  have h : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hδ)
  field_simp
  ring

/-- Theorem G.1 (the prime powers): `2 n · 1.03883 · (n² + 1)/n² < 2.08 (n + 1/n)` for
`n > 0`. -/
theorem prime_constant {n : ℝ} (hn : 0 < n) :
    2 * n * 1.03883 * ((n ^ 2 + 1) / n ^ 2) < 2.08 * (n + 1 / n) := by
  have h : n * ((n ^ 2 + 1) / n ^ 2) = n + 1 / n := by
    field_simp
  have hpos : 0 < n + 1 / n := by positivity
  calc 2 * n * 1.03883 * ((n ^ 2 + 1) / n ^ 2)
      = 2.07766 * (n * ((n ^ 2 + 1) / n ^ 2)) := by ring
    _ = 2.07766 * (n + 1 / n) := by rw [h]
    _ < 2.08 * (n + 1 / n) := by nlinarith

/-- Theorem G.1 (the archimedean term): `Re 1/(a + it) = a / (a² + t²) ≤ 1/a` for `a > 0`. -/
theorem re_inv_le {a : ℝ} (ha : 0 < a) (t : ℝ) : a / (a ^ 2 + t ^ 2) ≤ 1 / a := by
  rw [div_le_div_iff₀ (by positivity) ha]
  nlinarith [sq_nonneg t]

/-- Theorem G.1 (the archimedean term): a real part `σ ≥ δ_n / 2` gives
`1/σ ≤ 2 (n² + 1)`. -/
theorem inv_le_of_half_delta (n : ℝ) {σ : ℝ} (hσ : delta n / 2 ≤ σ) :
    1 / σ ≤ 2 * (n ^ 2 + 1) := by
  unfold delta at hσ
  have hpos : 0 < 1 / (n ^ 2 + 1) / 2 := by positivity
  have hσ0 : 0 < σ := lt_of_lt_of_le hpos hσ
  rw [div_le_iff₀ hσ0]
  have : 1 / (n ^ 2 + 1) / 2 * (2 * (n ^ 2 + 1)) = 1 := by
    field_simp
  nlinarith

/-- Theorem G.1 (the archimedean term): `n` terms, each at least `-(log π + γ₀ + 2(n² + 1))`,
sum to at least `-c_n` with `c_n = n (log π + γ₀ + 2n² + 2)`. -/
theorem archimedean_sum (n : ℕ) (a : Fin n → ℝ) (lp g : ℝ)
    (ha : ∀ j, -(lp + g + 2 * ((n : ℝ) ^ 2 + 1)) ≤ a j) :
    -((n : ℝ) * (lp + g + 2 * (n : ℝ) ^ 2 + 2)) ≤ ∑ j, a j := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- Corollary G.2(i): below the sealed length the bound of Theorem G.1 is positive.  With
`X = log N - c_n > 0`, `D > 0` and `L < (n² + 1)/n² · log (X / D)`, one has
`X - D e^{(1 - δ_n) L} > 0`. -/
theorem sealed_length {n X D L : ℝ} (hn : n ≠ 0) (hX : 0 < X) (hD : 0 < D)
    (hL : L < (n ^ 2 + 1) / n ^ 2 * Real.log (X / D)) :
    0 < X - D * Real.exp ((1 - delta n) * L) := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hq : 0 < n ^ 2 / (n ^ 2 + 1) := by positivity
  have hmul : (1 - delta n) * L < Real.log (X / D) := by
    rw [one_sub_delta]
    have := mul_lt_mul_of_pos_left hL hq
    have hc : n ^ 2 / (n ^ 2 + 1) * ((n ^ 2 + 1) / n ^ 2 * Real.log (X / D))
        = Real.log (X / D) := by
      field_simp
    linarith
  have hexp : Real.exp ((1 - delta n) * L) < X / D := by
    calc Real.exp ((1 - delta n) * L) < Real.exp (Real.log (X / D)) :=
          Real.exp_lt_exp.mpr hmul
      _ = X / D := Real.exp_log (by positivity)
  have : D * Real.exp ((1 - delta n) * L) < X := by
    have := mul_lt_mul_of_pos_left hexp hD
    rwa [mul_div_cancel₀ _ hD.ne'] at this
  linarith

/-- Corollary G.2(ii): the window of length `L` is sealed once
`log N > c_n + D e^{(1 - δ_n) L}`. -/
theorem sealed_of_conductor {logN c D e : ℝ} (h : c + D * e < logN) :
    0 < logN - c - D * e := by linarith

/-- Corollary G.2(iii): the sealed length `(n² + 1)/n² · log (X / D)` tends to infinity with
`X`. -/
theorem sealed_length_tendsto {n D : ℝ} (hn : n ≠ 0) (hD : 0 < D) :
    Tendsto (fun X => (n ^ 2 + 1) / n ^ 2 * Real.log (X / D)) atTop atTop := by
  have hk : 0 < (n ^ 2 + 1) / n ^ 2 := by positivity
  have h1 : Tendsto (fun X : ℝ => X / D) atTop atTop :=
    tendsto_id.atTop_div_const hD
  exact (Real.tendsto_log_atTop.comp h1).const_mul_atTop hk

/-- Definition G.3: Bhattacharjee's higher tube of a family of stamps `S π`, the pairs
`(π, L)` with `L` in the sealed set of `π`. -/
def higherTube {ι : Type*} (S : ι → ℝ → ℝ) : Set (ι × ℝ) := {p | p.2 ∈ sealedSet (S p.1)}

/-- The slice of the higher tube over `π` is the sealed set of `π`. -/
theorem higherTube_slice {ι : Type*} (S : ι → ℝ → ℝ) (i : ι) :
    {L | (i, L) ∈ higherTube S} = sealedSet (S i) := rfl

/-- The higher tube is the whole of `ι × (0, ∞)` exactly when every sealed set is the whole
half-line. -/
theorem higherTube_eq_iff {ι : Type*} (S : ι → ℝ → ℝ) :
    higherTube S = univ ×ˢ Ioi 0 ↔ ∀ i, sealedSet (S i) = Ioi 0 := by
  constructor
  · intro h i
    ext L
    have := congrArg (fun T : Set (ι × ℝ) => (i, L) ∈ T) h
    simpa [higherTube] using this
  · intro h
    ext ⟨i, L⟩
    simp [higherTube, h i]

/-- Corollary G.6: given Weil's criterion for each member, the higher tube is full exactly when
the Riemann hypothesis holds for every member. -/
theorem higherTube_eq_iff_forall {ι : Type*} {RH : ι → Prop} (S : ι → ℝ → ℝ)
    (hWeil : ∀ i, RH i ↔ ∀ L, 0 < L → 0 ≤ S i L) :
    higherTube S = univ ×ˢ Ioi 0 ↔ ∀ i, RH i := by
  rw [higherTube_eq_iff]
  simp only [sealedSet_eq_Ioi_iff, hWeil]

/-- Theorem G.5: for a stamp non-increasing on `(0, ∞)` with Cantor limit `l ≤ 0`, and Weil's
criterion `RH ↔ S ≥ 0`, the Riemann hypothesis, a full sealed set and a zero Cantor limit are
equivalent. -/
theorem gln_equivalences {RH : Prop} {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {l : ℝ}
    (hlim : Tendsto S atTop (𝓝 l)) (hl : l ≤ 0)
    (hWeil : RH ↔ ∀ L, 0 < L → 0 ≤ S L) :
    (RH ↔ sealedSet S = Ioi 0) ∧ (RH ↔ l = 0) :=
  ⟨(tube_equivalences hS hlim hl hWeil).1, (tube_equivalences hS hlim hl hWeil).2.2.1⟩

/-- Theorem G.5: if the stamp is negative at some length, the Cantor limit is negative. -/
theorem cantor_limit_neg {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {l : ℝ}
    (hlim : Tendsto S atTop (𝓝 l)) {L : ℝ} (hL0 : 0 < L) (hL : S L < 0) : l < 0 :=
  lt_of_le_of_lt (limit_le_stamp hS hlim hL0) hL

end GaloisGRH.HigherTube
