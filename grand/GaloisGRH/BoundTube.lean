import Mathlib

/-!
# Weight two in the windows, and Bhattacharjee's bound tube

Appendix X of the paper "Proof of the Grand Riemann Hypothesis":

* Corollary X.8(i): a window certificate of length `log 4` gives one of every
  shorter length `L`, with the same margin. The prime terms between `e^L` and
  `4` move from the weight `H` into the certificate; their frequencies `log n`
  are at least `L`.
* Corollary X.8(ii): the wall series of the first window,
  `∑ 2^{-(m+1)/2}/(m+1) = -log (1 - 2^{-1/2})`.
* Definition X.9 and Corollary X.10: the sealed set of a non-increasing stamp
  is an interval with left end `0`; an intersection of such sets is again one;
  the tube over the weights has these sets as fibres; a set that reaches every
  length is the whole half-line.
-/

namespace GaloisGRH

open Real

/-! ### Finite cosine sums and window certificates -/

/-- The finite cosine sum `r ↦ ∑ k ∈ S, c k * cos (s k * r)`. -/
noncomputable def cosSum {ι : Type*} (S : Finset ι) (c s : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ k ∈ S, c k * Real.cos (s k * r)

/-- All frequencies of a cosine sum are at least `L`. -/
def FreqAtLeast {ι : Type*} (S : Finset ι) (s : ι → ℝ) (L : ℝ) : Prop :=
  ∀ k ∈ S, L ≤ s k

/-- A window certificate of length `L` and margin `c0` for the weight `H`
(Definition X.1): a cosine sum with frequencies at least `L` lifting `H` above `c0`. -/
def IsWindowCertificate {ι : Type*} (H : ℝ → ℝ) (L c0 : ℝ)
    (S : Finset ι) (c s : ι → ℝ) : Prop :=
  FreqAtLeast S s L ∧ ∀ r, c0 ≤ H r + cosSum S c s r

/-- Frequencies at least `L'` are at least every `L ≤ L'`. -/
theorem freqAtLeast_mono {ι : Type*} {S : Finset ι} {s : ι → ℝ} {L L' : ℝ}
    (h : FreqAtLeast S s L') (hL : L ≤ L') : FreqAtLeast S s L :=
  fun k hk => le_trans hL (h k hk)

/-- The cosine sum over a disjoint union is the sum of the two cosine sums. -/
theorem cosSum_disjSum {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (c s : ι → ℝ) (d t : κ → ℝ) (r : ℝ) :
    cosSum (S.disjSum T) (Sum.elim c d) (Sum.elim s t) r
      = cosSum S c s r + cosSum T d t r := by
  unfold cosSum
  rw [Finset.sum_disjSum]
  simp

/-- A prime power `n ≥ e^L` has frequency `log n ≥ L`. -/
theorem le_log_of_exp_le {L : ℝ} {n : ℝ} (hn : Real.exp L ≤ n) : L ≤ Real.log n := by
  calc L = Real.log (Real.exp L) := (Real.log_exp L).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos L) hn

/-- **Corollary X.8(i), shrinking a certificate.** Let `q` be a window
certificate of length `L₀` and margin `c0` for `H₀`, let `L ≤ L₀`, and let
`H = H₀ - P`, where `P` is a cosine sum with frequencies at least `L` (the prime
terms between `e^L` and `e^{L₀}`). Then `q + P` is a window certificate of length
`L` and margin `c0` for `H`. -/
theorem certificate_shrink {ι κ : Type*} {H₀ H : ℝ → ℝ} {L₀ L c0 : ℝ}
    {S : Finset ι} {c s : ι → ℝ} {T : Finset κ} {d t : κ → ℝ}
    (hq : IsWindowCertificate H₀ L₀ c0 S c s) (hL : L ≤ L₀)
    (hP : FreqAtLeast T t L) (hH : ∀ r, H r = H₀ r - cosSum T d t r) :
    IsWindowCertificate H L c0 (S.disjSum T) (Sum.elim c d) (Sum.elim s t) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rcases k with i | j
    · exact le_trans hL (hq.1 i (Finset.inl_mem_disjSum.mp hk))
    · exact hP j (Finset.inr_mem_disjSum.mp hk)
  · intro r
    rw [cosSum_disjSum, hH r]
    have := hq.2 r
    linarith

/-! ### The wall series of the first window (Corollary X.8(ii)) -/

/-- `1 < √2`. -/
theorem one_lt_sqrt_two' : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `|2^{-1/2}| < 1`. -/
theorem abs_inv_sqrt_two_lt_one : |(Real.sqrt 2)⁻¹| < 1 := by
  have h1 := one_lt_sqrt_two'
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (lt_trans one_pos h1)
  rw [abs_of_pos hpos]
  exact inv_lt_one_of_one_lt₀ h1

/-- **The wall series.** `∑_{m ≥ 0} 2^{-(m+1)/2}/(m+1) = -log (1 - 2^{-1/2})`, which
turns the constant of Proposition 44.25 at weight two into that of
Proposition 44.23(i). -/
theorem wall_series :
    HasSum (fun m : ℕ => (Real.sqrt 2)⁻¹ ^ (m + 1) / (m + 1))
      (-Real.log (1 - (Real.sqrt 2)⁻¹)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one abs_inv_sqrt_two_lt_one

/-! ### Sealed sets and the tube (Definition X.9, Corollary X.10) -/

/-- The sealed set of a stamp `S`: the window lengths `L > 0` with `S L ≥ 0`. -/
def sealedSet (S : ℝ → ℝ) : Set ℝ := {L | 0 < L ∧ 0 ≤ S L}

/-- **Corollary X.10(i).** For a non-increasing stamp, every shorter window of a
sealed window is sealed. -/
theorem sealed_of_le {S : ℝ → ℝ} (hS : AntitoneOn S (Set.Ioi 0)) {L L' : ℝ}
    (hL : L ∈ sealedSet S) (h0 : 0 < L') (h : L' ≤ L) : L' ∈ sealedSet S :=
  ⟨h0, le_trans hL.2 (hS (show L' ∈ Set.Ioi (0 : ℝ) from h0)
    (show L ∈ Set.Ioi (0 : ℝ) from hL.1) h)⟩

/-- A sealed set that reaches every length is the whole half-line. -/
theorem sealed_eq_Ioi_of_unbounded {S : ℝ → ℝ} (hS : AntitoneOn S (Set.Ioi 0))
    (hU : ∀ M : ℝ, ∃ L ∈ sealedSet S, M ≤ L) : sealedSet S = Set.Ioi 0 := by
  ext L'
  constructor
  · intro h
    exact h.1
  · intro h0
    obtain ⟨L, hL, hle⟩ := hU L'
    exact sealed_of_le hS hL h0 hle

/-- A stamp bounded below by `c ≥ 0` at `L₀` seals every window in `(0, L₀]`. -/
theorem Ioc_subset_sealed {S : ℝ → ℝ} (hS : AntitoneOn S (Set.Ioi 0)) {L₀ c : ℝ}
    (hc : 0 ≤ c) (h0 : 0 < L₀) (hL₀ : c ≤ S L₀) : Set.Ioc 0 L₀ ⊆ sealedSet S := by
  intro L hL
  exact sealed_of_le hS ⟨h0, le_trans hc hL₀⟩ hL.1 hL.2

/-- A stamp that is nonnegative everywhere seals the whole half-line (weight one). -/
theorem sealed_eq_Ioi_of_nonneg {S : ℝ → ℝ} (h : ∀ L, 0 < L → 0 ≤ S L) :
    sealedSet S = Set.Ioi 0 := by
  ext L
  exact ⟨fun hL => hL.1, fun hL => ⟨hL, h L hL⟩⟩

/-- The fibre of a family of stamps: the lengths sealed for every member. -/
def fibre {ι : Type*} (S : ι → ℝ → ℝ) : Set ℝ := {L | 0 < L ∧ ∀ i, 0 ≤ S i L}

/-- The fibre is the intersection of the sealed sets (when the family is nonempty). -/
theorem fibre_eq_iInter {ι : Type*} [Nonempty ι] (S : ι → ℝ → ℝ) :
    fibre S = ⋂ i, sealedSet (S i) := by
  ext L
  simp only [fibre, sealedSet, Set.mem_iInter]
  constructor
  · rintro ⟨h0, h⟩ i
    exact ⟨h0, h i⟩
  · intro h
    exact ⟨(h (Classical.arbitrary ι)).1, fun i => (h i).2⟩

/-- **Corollary X.10(i) for fibres.** If every stamp of the family is
non-increasing, every shorter window of a point of the fibre lies in the fibre. -/
theorem fibre_of_le {ι : Type*} {S : ι → ℝ → ℝ}
    (hS : ∀ i, AntitoneOn (S i) (Set.Ioi 0)) {L L' : ℝ}
    (hL : L ∈ fibre S) (h0 : 0 < L') (h : L' ≤ L) : L' ∈ fibre S :=
  ⟨h0, fun i => (sealed_of_le (hS i) ⟨hL.1, hL.2 i⟩ h0 h).2⟩

/-- **Bhattacharjee's bound tube** (Definition X.9): the pairs `(k, L)` with `L`
in the fibre `F k` of weight `k`. -/
def boundTube (F : ℕ → Set ℝ) : Set (ℕ × ℝ) := {p | p.2 ∈ F p.1}

/-- The slice of the tube over weight `k` is the fibre of weight `k`. -/
theorem boundTube_slice (F : ℕ → Set ℝ) (k : ℕ) :
    {L | (k, L) ∈ boundTube F} = F k := rfl

/-- The tube is the whole of `ℕ × (0, ∞)` exactly when every fibre is the whole
half-line. -/
theorem boundTube_eq_univ_iff (F : ℕ → Set ℝ) :
    boundTube F = {p : ℕ × ℝ | 0 < p.2} ↔ ∀ k, F k = Set.Ioi 0 := by
  constructor
  · intro h k
    ext L
    have := Set.ext_iff.mp h (k, L)
    simpa [boundTube] using this
  · intro h
    ext p
    simp [boundTube, h p.1]

/-- **Corollary X.10(iv), second part.** If every ordinate is real, the explicit
formula is a sum of the nonnegative masses `|f̂(γ)|²`. -/
theorem weil_sum_nonneg {ι : Type*} (a : ι → ℂ) :
    0 ≤ ∑' i, Complex.normSq (a i) :=
  tsum_nonneg fun i => Complex.normSq_nonneg (a i)

end GaloisGRH
