import Mathlib

/-!
# The model inequalities and the deduction (Appendix Z)

Proposition Z.1 of the paper "Proof of the Grand Riemann Hypothesis": for distinct integers
`y₀, …, y_M` the superfactorial `1! 2! ⋯ M!` divides the Vandermonde determinant
`∏_{i<j} (y_j - y_i)`, the prime power `p ^ ⌊j/p⌋` divides `j!`, and when the `yᵢ` lie in
`[0, H]` the determinant is at most `H ^ (M(M+1)/2)` in absolute value. Theorem Z.7: an excess
bounded above by `o(1)` and below by `c₀ A - o(A)`, with `c₀ > 0`, cannot exist for all large `A`.
-/

namespace GaloisGRH.ERHModel

open Matrix Finset

/-- The superfactorial divides the Vandermonde determinant of any integers. -/
theorem superFactorial_dvd (M : ℕ) (y : Fin (M + 1) → ℤ) :
    (M.superFactorial : ℤ) ∣ (vandermonde y).det :=
  superFactorial_dvd_vandermonde_det y

/-- For distinct integers the determinant is nonzero, so its absolute value is at least the
superfactorial. -/
theorem superFactorial_le_abs_det (M : ℕ) (y : Fin (M + 1) → ℤ) (hy : Function.Injective y) :
    (M.superFactorial : ℤ) ≤ |(vandermonde y).det| := by
  have hne : (vandermonde y).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hy
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (superFactorial_dvd M y))

/-- Each column contributes `⌊j/p⌋` factors of `p`: `p ^ ⌊j/p⌋` divides `j!`. -/
theorem pow_div_dvd_factorial (p j : ℕ) (hp : p.Prime) : p ^ (j / p) ∣ j.factorial := by
  rcases Nat.lt_or_ge j p with hjp | hjp
  · simp [Nat.div_eq_of_lt hjp]
  · have hlog : 1 ≤ Nat.log p j := Nat.le_log_of_pow_le hp.one_lt (by simpa using hjp)
    rw [hp.pow_dvd_factorial_iff (Nat.lt_succ_self (Nat.log p j))]
    have hmem : (1 : ℕ) ∈ Ico 1 (Nat.log p j).succ := by
      simp only [mem_Ico]; omega
    calc j / p = j / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Ico 1 (Nat.log p j).succ, j / p ^ i :=
        single_le_sum (f := fun i => j / p ^ i) (fun _ _ => Nat.zero_le _) hmem

/-- The number of pairs `i < j` among `M` indices is `M (M - 1) / 2`. -/
theorem sum_card_Ioi (M : ℕ) : ∑ i : Fin M, (Ioi i).card = M.choose 2 := by
  simp [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => M - 1 - i) M, Nat.choose_two_right]
  have h : ∑ j ∈ range M, (M - 1 - j) = ∑ j ∈ range M, j :=
    Finset.sum_range_reflect (fun i => i) M
  rw [h]
  exact Finset.sum_range_id M

/-- When the `yᵢ` lie in `[0, H]`, every difference is at most `H`, so the determinant is at most
`H ^ (M (M - 1) / 2)` in absolute value. -/
theorem abs_det_le (M : ℕ) (H : ℤ) (y : Fin M → ℤ) (h0 : ∀ i, 0 ≤ y i) (hH : ∀ i, y i ≤ H) :
    |(vandermonde y).det| ≤ H ^ M.choose 2 := by
  rw [det_vandermonde, Finset.abs_prod, ← sum_card_Ioi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [Finset.abs_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  rw [abs_le]
  constructor <;> linarith [h0 i, h0 j, hH i, hH j]

/-- The real form of Proposition Z.1 for consecutive heights: `log (1! ⋯ M!) ≤ C(M+1, 2) log H`
for distinct integers in `[0, H]`. -/
theorem log_superFactorial_le (M : ℕ) (H : ℤ) (y : Fin (M + 1) → ℤ) (hy : Function.Injective y)
    (h0 : ∀ i, 0 ≤ y i) (hH : ∀ i, y i ≤ H) :
    Real.log (M.superFactorial : ℝ) ≤ ((M + 1).choose 2 : ℝ) * Real.log H := by
  have h1 := superFactorial_le_abs_det M y hy
  have h2 := abs_det_le (M + 1) H y h0 hH
  have hsf0 : 0 < M.superFactorial := by
    rw [← Nat.prod_range_factorial_succ]
    exact Finset.prod_pos (fun i _ => Nat.factorial_pos _)
  have hsf : (0 : ℝ) < M.superFactorial := by exact_mod_cast hsf0
  have hle : ((M.superFactorial : ℤ) : ℝ) ≤ ((H ^ (M + 1).choose 2 : ℤ) : ℝ) := by
    exact_mod_cast h1.trans h2
  push_cast at hle
  rw [← Real.log_pow]
  exact Real.log_le_log hsf hle

/-- Theorem Z.7, the deduction: an excess `e(A)` bounded above by `ε(A) → 0` (the arithmetic bound)
and below by `c₀ A - δ(A) A` with `δ(A) → 0` and `c₀ > 0` (the geometric construction) cannot
exist for all large `A`. -/
theorem bounds_incompatible (e ε δ : ℕ → ℝ) (c₀ : ℝ) (hc : 0 < c₀)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (harith : ∀ᶠ A in Filter.atTop, e A ≤ ε A)
    (hgeom : ∀ᶠ A in Filter.atTop, c₀ * A - δ A * A ≤ e A) : False := by
  have h1 : ∀ᶠ A in Filter.atTop, ε A < 1 := hε.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ A in Filter.atTop, δ A < c₀ / 2 := hδ.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ A : ℕ in Filter.atTop, 2 / c₀ ≤ (A : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / c₀)
  obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := (h1.and (h2.and (h3.and (harith.and hgeom)))).exists
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hcA : 2 ≤ c₀ * A := by
    have := mul_le_mul_of_nonneg_left hA3 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hδA : δ A * A ≤ c₀ / 2 * A := mul_le_mul_of_nonneg_right hA2.le hA0
  nlinarith

end GaloisGRH.ERHModel
