import Mathlib

/-!
# Bhattacharjee's global certificate: elementary facts

Elementary statements behind Appendix X of the paper: a pointwise margin of
a window certificate passes to every nonnegative average, the global
certificate places the mass `|f̂(γ)|²` at a real ordinate, the zeros have
summable inverse squares on the line once `|ρ|² ≤ 1 + γ²`, and the margins of
any family of window certificates below a stamp that falls to zero are
eventually below every positive number.
-/

namespace GaloisGRH

open Filter Topology

/-- A pointwise margin passes to nonnegative weighted sums: if `c ≤ v i` for
every `i` and the weights are nonnegative, then `c · Σ w ≤ Σ w · v`.
This is the discrete form of Lemma X.2(b). -/
theorem margin_of_pointwise {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, c ≤ v i) :
    c * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [hw i, hv i]

/-- At a real ordinate the global certificate carries the mass `|f̂(γ)|²`:
`w · conj w = |w|²`. -/
theorem mass_at_real_ordinate (w : ℂ) :
    w * (starRingEnd ℂ) w = (Complex.normSq w : ℂ) :=
  Complex.mul_conj w

/-- For a zero `ρ = 1/2 + iγ` on the line, `|ρ|² = 1/4 + γ² ≤ 1 + γ²`. -/
theorem norm_sq_le_one_add_sq (γ : ℝ) :
    Complex.normSq ((1 / 2 : ℂ) + γ * Complex.I) ≤ 1 + γ ^ 2 := by
  rw [Complex.normSq_apply]
  simp
  nlinarith [sq_nonneg γ]

/-- Margins below a non-increasing stamp whose values fall below every positive
number are eventually below every positive number (Theorem X.4(iv)). -/
theorem margins_eventually_small {c S : ℝ → ℝ} (hcS : ∀ L, c L ≤ S L)
    (hS : Antitone S) (hsmall : ∀ ε > 0, ∃ L₀, S L₀ < ε) :
    ∀ ε > 0, ∃ L₀, ∀ L, L₀ ≤ L → c L < ε := by
  intro ε hε
  obtain ⟨L₀, h₀⟩ := hsmall ε hε
  exact ⟨L₀, fun L hL => lt_of_le_of_lt (hcS L) (lt_of_le_of_lt (hS hL) h₀)⟩

/-- A stamp tending to zero has values below every positive number. -/
theorem small_of_tendsto_zero {S : ℝ → ℝ} (hlim : Tendsto S atTop (𝓝 0)) :
    ∀ ε > 0, ∃ L₀, S L₀ < ε := by
  intro ε hε
  exact (hlim.eventually (gt_mem_nhds hε)).exists

end GaloisGRH
