import Mathlib

/-!
# Bhattacharjee's stamp function: elementary facts

Elementary statements behind Appendix W of the paper: the largest stamp is
non-increasing in the window length, a function tending to zero admits no
positive constant below it, and the square inequality used for the test
functions of the limit theorem.
-/

namespace GaloisGRH

open Filter Topology

/-- The infimum over nested windows is non-increasing in the window length. -/
theorem stamp_antitone {A : ℝ → Set ℝ}
    (hmono : ∀ L L', L ≤ L' → A L ⊆ A L')
    (hne : ∀ L, (A L).Nonempty) (hbdd : ∀ L, BddBelow (A L)) :
    Antitone (fun L => sInf (A L)) :=
  fun L L' h => csInf_le_csInf (hbdd L') (hne L) (hmono L L' h)

/-- A function of the window length tending to zero has no positive constant below it. -/
theorem no_uniform_positive_stamp {S : ℝ → ℝ} (hlim : Tendsto S atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) : ¬ ∀ L, c ≤ S L := by
  intro h
  have hev : ∀ᶠ L in atTop, S L < c := hlim.eventually (gt_mem_nhds hc)
  obtain ⟨L, hL⟩ := hev.exists
  exact absurd (h L) (not_le.mpr hL)

/-- The inequality `(a + b)^2 ≤ 2 a^2 + 2 b^2`. -/
theorem add_sq_le_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- A non-increasing function that is negative at one length stays negative beyond it. -/
theorem antitone_neg_of_neg {S : ℝ → ℝ} (hS : Antitone S) {L₀ : ℝ} (h0 : S L₀ < 0) :
    ∀ L, L₀ ≤ L → S L < 0 :=
  fun L hL => lt_of_le_of_lt (hS hL) h0

end GaloisGRH
