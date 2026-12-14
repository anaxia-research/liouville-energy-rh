import GaloisGRH.BoundTube

/-!
# The tube equivalences (Appendix Y)

The order-theoretic part of Theorem Y.8 of the paper.  For a stamp `S`,
non-increasing on `(0, ∞)`, with sealed set `sealedSet S` (Definition X.9):

* the sealed set is the whole half-line exactly when `S ≥ 0`;
* Bhattacharjee's ceiling is infinite (the sealed set is unbounded) exactly when
  the sealed set is the whole half-line;
* if `S` tends to `l ≤ 0` (Theorem Y.6), Bhattacharjee's limit `l` is `0`
  exactly when `S ≥ 0`;
* a nonnegative stamp exists exactly when `S ≥ 0`;
* a fibre is the whole half-line exactly when every member's sealed set is;
* given Weil's criterion (Theorem Y.5) as an equivalence, each of these is
  equivalent to the Riemann hypothesis (`tube_equivalences`).
-/

namespace GaloisGRH

open Set Filter Topology

/-- The sealed set is the whole half-line exactly when the stamp is nonnegative. -/
theorem sealedSet_eq_Ioi_iff {S : ℝ → ℝ} :
    sealedSet S = Ioi 0 ↔ ∀ L, 0 < L → 0 ≤ S L := by
  constructor
  · intro h L hL
    have hmem : L ∈ sealedSet S := by rw [h]; exact hL
    exact hmem.2
  · intro h
    ext L
    exact ⟨fun hL => hL.1, fun hL => ⟨hL, h L hL⟩⟩

/-- Bhattacharjee's ceiling: the sealed set of a non-increasing stamp is the whole
half-line exactly when it is not bounded above. -/
theorem sealedSet_eq_Ioi_iff_not_bddAbove {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) :
    sealedSet S = Ioi 0 ↔ ¬ BddAbove (sealedSet S) := by
  constructor
  · intro h hb
    rw [h] at hb
    exact (not_bddAbove_Ioi (α := ℝ) (a := (0 : ℝ))) hb
  · intro h
    rw [sealedSet_eq_Ioi_iff]
    intro L hL
    by_contra hneg
    apply h
    refine ⟨L, fun L' hL' => ?_⟩
    by_contra hlt
    exact hneg (le_trans hL'.2 (hS hL hL'.1 (not_le.mp hlt).le))

/-- Past a length where the stamp is negative, it stays negative. -/
theorem stamp_neg_beyond {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {L L' : ℝ}
    (hL0 : 0 < L) (hL : S L < 0) (hle : L ≤ L') : S L' < 0 :=
  lt_of_le_of_lt (hS hL0 (lt_of_lt_of_le hL0 hle) hle) hL

/-- A non-increasing stamp lies above its limit. -/
theorem limit_le_stamp {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {l : ℝ}
    (hlim : Tendsto S atTop (𝓝 l)) {L : ℝ} (hL : 0 < L) : l ≤ S L :=
  le_of_tendsto hlim (eventually_atTop.2
    ⟨L, fun _ hL' => hS hL (lt_of_lt_of_le hL hL') hL'⟩)

/-- Bhattacharjee's limit: for a non-increasing stamp tending to `l ≤ 0`, the
stamp is nonnegative exactly when `l = 0`. -/
theorem stamp_nonneg_iff_limit_eq_zero {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {l : ℝ}
    (hlim : Tendsto S atTop (𝓝 l)) (hl : l ≤ 0) :
    (∀ L, 0 < L → 0 ≤ S L) ↔ l = 0 := by
  constructor
  · intro h
    have h0 : 0 ≤ l :=
      ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun L hL => h L (by linarith)⟩)
    linarith
  · intro h L hL
    have := limit_le_stamp hS hlim hL
    rw [h] at this
    exact this

/-- A stamp with nonnegative values exists exactly when `S` is nonnegative:
every stamp lies below `S`, and `S` is one. -/
theorem exists_nonneg_stamp_iff {S : ℝ → ℝ} :
    (∃ C : ℝ → ℝ, (∀ L, 0 < L → C L ≤ S L) ∧ ∀ L, 0 < L → 0 ≤ C L) ↔
      ∀ L, 0 < L → 0 ≤ S L := by
  constructor
  · rintro ⟨C, hC, hC0⟩ L hL
    exact le_trans (hC0 L hL) (hC L hL)
  · intro h
    exact ⟨S, fun L _ => le_rfl, h⟩

/-- A fibre is the whole half-line exactly when every member's sealed set is
(no member needed: an empty family has the whole half-line as fibre). -/
theorem fibre_eq_Ioi_iff {ι : Type*} (S : ι → ℝ → ℝ) :
    fibre S = Ioi 0 ↔ ∀ i, sealedSet (S i) = Ioi 0 := by
  simp only [sealedSet_eq_Ioi_iff]
  constructor
  · intro h i L hL
    have hmem : L ∈ fibre S := by rw [h]; exact hL
    exact hmem.2 i
  · intro h
    ext L
    exact ⟨fun hL => hL.1, fun hL => ⟨hL, fun i => h i L hL⟩⟩

/-- The tube equivalences, given Weil's criterion.  If `RH` is equivalent to the
nonnegativity of the stamp `S`, non-increasing on `(0, ∞)` with limit `l ≤ 0`,
then `RH` is equivalent to: the sealed set is the half-line; the ceiling is
infinite; the limit is `0`; a nonnegative stamp exists. -/
theorem tube_equivalences {RH : Prop} {S : ℝ → ℝ} (hS : AntitoneOn S (Ioi 0)) {l : ℝ}
    (hlim : Tendsto S atTop (𝓝 l)) (hl : l ≤ 0)
    (hWeil : RH ↔ ∀ L, 0 < L → 0 ≤ S L) :
    (RH ↔ sealedSet S = Ioi 0) ∧ (RH ↔ ¬ BddAbove (sealedSet S)) ∧ (RH ↔ l = 0) ∧
      (RH ↔ ∃ C : ℝ → ℝ, (∀ L, 0 < L → C L ≤ S L) ∧ ∀ L, 0 < L → 0 ≤ C L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sealedSet_eq_Ioi_iff]; exact hWeil
  · rw [← sealedSet_eq_Ioi_iff_not_bddAbove hS, sealedSet_eq_Ioi_iff]; exact hWeil
  · rw [← stamp_nonneg_iff_limit_eq_zero hS hlim hl]; exact hWeil
  · rw [exists_nonneg_stamp_iff]; exact hWeil

/-- The fibre of a weight: given Weil's criterion for every member, the fibre is
the whole half-line exactly when the Riemann hypothesis holds for every member. -/
theorem fibre_eq_Ioi_iff_forall {ι : Type*} {RH : ι → Prop} (S : ι → ℝ → ℝ)
    (hWeil : ∀ i, RH i ↔ ∀ L, 0 < L → 0 ≤ S i L) :
    fibre S = Ioi 0 ↔ ∀ i, RH i := by
  rw [fibre_eq_Ioi_iff]
  simp only [sealedSet_eq_Ioi_iff, hWeil]

/-- A term of the explicit formula at a real ordinate is a square:
`w(γ) · conj w(conj γ) = |w(γ)|²` when `γ` is real (Corollary Y.4). -/
theorem explicit_term_real (f : ℂ → ℂ) {z : ℂ} (hz : z.im = 0) :
    f z * (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) = (Complex.normSq (f z) : ℂ) := by
  have hc : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr hz
  rw [hc, Complex.mul_conj]

end GaloisGRH
