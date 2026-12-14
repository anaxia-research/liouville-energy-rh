import Mathlib

/-!
# Bhattacharjee's sealed region (Subsection Y.5)

The steps of Theorem Y.10 and Corollary Y.11 of the paper "Proof of the Grand Riemann Hypothesis"
that do not use the explicit formula:

* the margin `m_k(a)` is at least `-A(a) - A(2a⁻)` when `A` is non-decreasing and the wall
  term is nonnegative (`margin_lower`);
* the length `L = 2 log (c / 8.32)` gives `8.32 e^{L/2} = c` (`ceiling_length`), so a stamp
  bounded below by `c - 8.32 e^{L/2}` is nonnegative on `(0, 2 log (c / 8.32)]` (`sealed_up_to`);
* only finitely many pairs `(k, N)` have `log N + g(k) ≤ X` when `g(k) → ∞`
  (`finite_conductor`): with `g(k) = 2ψ(k/2)` this is the finiteness of newforms of bounded
  analytic conductor, level by level;
* the guaranteed length `ℓ_k = 2 log ((u_k - C) / 8.32)` tends to infinity with `u_k`
  (`length_tendsto`);
* a stamp that is non-increasing and nonnegative at `L` is nonnegative on `(0, L]`
  (`sealed_interval`).
-/

namespace GaloisGRH.SealedRegion

open Filter Topology

/-- The margin bound: for `0 ≤ x`, a nonnegative wall term `V`, a non-decreasing prime sum `A`
and any bound `B ≥ A(a + x)`, the value `V(x) - A(a - x) - A(a + x)` is at least `-A(a) - B`. -/
theorem margin_lower (V A : ℝ → ℝ) (hV : ∀ x, 0 ≤ V x) (hA : Monotone A) (a x B : ℝ)
    (hx : 0 ≤ x) (hB : A (a + x) ≤ B) :
    -A a - B ≤ V x - A (a - x) - A (a + x) := by
  have h1 : A (a - x) ≤ A a := hA (by linarith)
  linarith [hV x]

/-- Corollary Y.11(ii): the length `L = 2 log (c / 8.32)` satisfies `8.32 e^{L/2} = c`. -/
theorem ceiling_length (c : ℝ) (hc : 0 < c) :
    8.32 * Real.exp (2 * Real.log (c / 8.32) / 2) = c := by
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]
  field_simp

/-- Corollary Y.11(ii): a stamp bounded below by `c - 8.32 e^{L/2}` is nonnegative for every
`0 < L ≤ 2 log (c / 8.32)`. -/
theorem sealed_up_to (S : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hS : ∀ L, 0 < L → c - 8.32 * Real.exp (L / 2) ≤ S L) (L : ℝ) (hL0 : 0 < L)
    (hL : L ≤ 2 * Real.log (c / 8.32)) : 0 ≤ S L := by
  have h1 := hS L hL0
  have h2 : Real.exp (L / 2) ≤ c / 8.32 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < c / 8.32)]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : 8.32 * Real.exp (L / 2) ≤ c := by
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8.32)
    rwa [mul_div_cancel₀ _ (by norm_num : (8.32 : ℝ) ≠ 0)] at this
  linarith

/-- Corollary GC (i) as used in Corollary Y.11: a non-increasing stamp that is nonnegative at
`L` is nonnegative on `(0, L]`. -/
theorem sealed_interval (S : ℝ → ℝ) (hS : Antitone S) (L : ℝ) (hL : 0 ≤ S L) (L' : ℝ)
    (hL' : L' ≤ L) : 0 ≤ S L' :=
  hL.trans (hS hL')

/-- Corollary Y.11(iii): if `g(k) → ∞`, only finitely many pairs `(k, N)` with `N ≥ 1` satisfy
`log N + g(k) ≤ X`. With `g(k) = 2ψ(k/2)` and `log 𝔮 = log N + 2ψ(k/2)`, the newforms of analytic
conductor at most `e^X` have finitely many weights and levels. -/
theorem finite_conductor (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) (X : ℝ) :
    {kN : ℕ × ℕ | 1 ≤ kN.2 ∧ Real.log kN.2 + g kN.1 ≤ X}.Finite := by
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hg.eventually_gt_atTop X)
  have hfin : ∀ k : ℕ, {N : ℕ | 1 ≤ N ∧ Real.log N + g k ≤ X}.Finite := by
    intro k
    apply (Set.finite_Iic ⌈Real.exp (X - g k)⌉₊).subset
    rintro N ⟨hN1, hN⟩
    simp only [Set.mem_Iic]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hle : (N : ℝ) ≤ Real.exp (X - g k) := by
      rw [← Real.exp_log hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast hle.trans (Nat.le_ceil _)
  apply (Set.Finite.biUnion (Set.finite_Iio k0)
    (fun k _ => (hfin k).image (fun N => (k, N)))).subset
  rintro ⟨k, N⟩ ⟨hN1, hN⟩
  have hk : k < k0 := by
    by_contra hc
    push Not at hc
    have h1 := hk0 k hc
    have h2 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    simp only at hN
    linarith
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
  exact ⟨k, hk, N, ⟨hN1, hN⟩, rfl⟩

/-- Corollary Y.11(iv): if `u_k → ∞`, the guaranteed length `2 log ((u_k - C) / 8.32)` tends to
infinity. -/
theorem length_tendsto (u : ℕ → ℝ) (C : ℝ) (hu : Tendsto u atTop atTop) :
    Tendsto (fun k => 2 * Real.log ((u k - C) / 8.32)) atTop atTop := by
  have h0 : Tendsto (fun k => u k + -C) atTop atTop := tendsto_atTop_add_const_right _ (-C) hu
  have h1 : Tendsto (fun k => (u k - C) / 8.32) atTop atTop := by
    have := h0.atTop_div_const (show (0 : ℝ) < 8.32 by norm_num)
    simpa [sub_eq_add_neg] using this
  exact (Real.tendsto_log_atTop.comp h1).const_mul_atTop (by norm_num)

end GaloisGRH.SealedRegion
