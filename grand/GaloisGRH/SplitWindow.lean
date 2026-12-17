import Mathlib

/-!
# The window halved (Subsection K.7)

The algebraic steps of Lemmas K.27–K.29 and Theorem K.30 of the paper: the criterion is split
into a slope part near the real axis and a size part away from it, the two mirror halves are
compared through their Gamma factors, and the strip term enters through a ratio. The analytic
inputs (Stirling's formula, the Phragmén–Lindelöf theorem, Gaussian integrals, the bound of
Rosser and Schoenfeld for `π(x)`) enter only through the identities and inequalities proved here.

* `split_zero_free`: the split criterion (Lemma K.27), for an abstract half `a : ℝ → ℂ`.
* `gamma_compare`: the size comparison of the two halves (Theorem K.30, Step 2).
* `gamma_slope_log`: `log(√N/2π) + log T = log(√N T/2π)` (Lemma K.28).
* `re_inv_ge`: `Re (1/(1+w)) ≥ 1/(1+ρ)` for `‖w‖ ≤ ρ < 1` (Theorem K.30, Step 1).
* `im_inv_le`: `|Im (1/(1+w))| ≤ ρ/(1-ρ)²` for `‖w‖ ≤ ρ < 1` (Theorem K.30, Step 1).
* `ratio_identity`: `(cD + X)/(D(1+w)) = c/(1+w) + X/(D(1+w))` (Theorem K.30, Step 1).
* `criterion_split`: the closing inequality of Step 1.
* `lb_identity`: `(m - R)(1 - S/(m - R)) = m - R - S`.
* `mills_mono`, `branch_mono`: the monotonicity conditions in `σ₀` (Step 1).
* `square_complete`: `-Lμ + vL²/2 = -Lσ₀ - tL²/4` for `μ = σ₀ + tL/2`, `v = t/2`.
* `geom_tail`: `c/(1-r) + r/(1-r)² ≤ c/(1-r)²` for `c ≥ 1`, `0 ≤ r < 1` (Lemma K.29).
* `neg_log_one_sub_le`: `-log(1-x) ≤ x/(1-x)` for `x < 1` (Lemma K.29).
* `log_one_add_le`: `log(1+x) ≤ x` for `x ≥ 0` (Lemma K.29).
* `local_factor_upper`: `‖1 - a z + p z²‖ ≤ 1 + |a|‖z‖ + |p|‖z‖²` (Lemma K.29).
* `hasse_local`: `1 + |a|x + q²x² ≤ (1 + qx)²` for `|a| ≤ 2q`, `x ≥ 0` (Lemma K.29).
-/

namespace GaloisGRH.SplitWindow

open Complex

/-- Lemma K.27 (the split criterion), abstractly: if `‖a‖` strictly decreases on `[-y₁, y₁]`
and `‖a y‖ < ‖a (-y)‖` for `y₁ < y ≤ Y`, then `a y + conj (a (-y)) ≠ 0` for `0 < |y| ≤ Y`. -/
theorem split_zero_free (a : ℝ → ℂ) (y₁ Y : ℝ)
    (hdec : StrictAntiOn (fun y => ‖a y‖) (Set.Icc (-y₁) y₁))
    (hcmp : ∀ y, y₁ < y → y ≤ Y → ‖a y‖ < ‖a (-y)‖)
    (y : ℝ) (hy0 : y ≠ 0) (hyY : |y| ≤ Y) : a y + (starRingEnd ℂ) (a (-y)) ≠ 0 := by
  intro h
  have heq : ‖a y‖ = ‖a (-y)‖ := by
    have : a y = -(starRingEnd ℂ) (a (-y)) := eq_neg_of_add_eq_zero_left h
    rw [this, norm_neg, Complex.norm_conj]
  rcases le_or_gt (|y|) y₁ with hs | hl
  · have hm1 : y ∈ Set.Icc (-y₁) y₁ := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    have hm2 : -y ∈ Set.Icc (-y₁) y₁ := ⟨by linarith [le_abs_self y], by linarith [neg_abs_le y]⟩
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have := hdec hm1 hm2 (by linarith)
      simp only at this
      linarith
    · have := hdec hm2 hm1 (by linarith)
      simp only at this
      linarith
  · rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have habs : |y| = -y := abs_of_neg hneg
      have := hcmp (-y) (by linarith) (by linarith)
      rw [neg_neg] at this
      linarith
    · have habs : |y| = y := abs_of_pos hpos
      have := hcmp y (by linarith) (by linarith)
      linarith

/-- Theorem K.30, Step 2: the two halves compared through their Gamma factors. -/
theorem gamma_compare (Ay Am Ky Km U LB g : ℝ) (hKm : 0 < Km) (hU : 0 ≤ U)
    (hA : Ay ≤ Ky * U) (hK : Ky ≤ g * Km) (hg : g * U < LB) (hL : LB * Km ≤ Am) : Ay < Am := by
  have h1 : Ky * U ≤ g * Km * U := mul_le_mul_of_nonneg_right hK hU
  have h2 : g * Km * U = Km * (g * U) := by ring
  have h3 : Km * (g * U) < Km * LB := mul_lt_mul_of_pos_left hg hKm
  nlinarith

/-- Lemma K.28: the slope of `log |Λ_∞|` is `L` up to the Binet error. -/
theorem gamma_slope_log (N T : ℝ) (hN : 0 < N) (hT : 0 < T) :
    Real.log (Real.sqrt N / (2 * Real.pi)) + Real.log T =
      Real.log (Real.sqrt N * T / (2 * Real.pi)) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hp : 0 < 2 * Real.pi := by positivity
  rw [← Real.log_mul (by positivity) hT.ne']
  congr 1
  field_simp

/-- Theorem K.30, Step 1: `Re (1/(1+w)) ≥ 1/(1+ρ)` when `‖w‖ ≤ ρ < 1`. -/
theorem re_inv_ge (w : ℂ) (ρ : ℝ) (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1) :
    1 / (1 + ρ) ≤ (1 / (1 + w)).re := by
  have hx : |w.re| ≤ ρ := le_trans (Complex.abs_re_le_norm w) hw
  have hn : w.re ^ 2 + w.im ^ 2 ≤ ρ ^ 2 := by
    have h0 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) hx
  have hx1 : -ρ ≤ w.re := (abs_le.mp hx).1
  have hx2 : w.re ≤ ρ := (abs_le.mp hx).2
  have hpos : 0 < 1 + w.re := by linarith
  have hden : 0 < (1 + w.re) ^ 2 + w.im ^ 2 := by positivity
  have hre : (1 / (1 + w)).re = (1 + w.re) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring_nf
  rw [hre, div_le_div_iff₀ (by linarith) hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hρ.le)]

/-- Theorem K.30, Step 1: `|Im (1/(1+w))| ≤ ρ/(1-ρ)²` when `‖w‖ ≤ ρ < 1`. -/
theorem im_inv_le (w : ℂ) (ρ : ℝ) (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1) :
    |(1 / (1 + w)).im| ≤ ρ / (1 - ρ) ^ 2 := by
  have hy : |w.im| ≤ ρ := le_trans (Complex.abs_im_le_norm w) hw
  have hρ1 : 0 < 1 - ρ := by linarith
  have hlow : 1 - ρ ≤ ‖1 + w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    simp only [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hsq : (1 - ρ) ^ 2 ≤ Complex.normSq (1 + w) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hρ1.le hlow 2
  have hpos : 0 < Complex.normSq (1 + w) := lt_of_lt_of_le (by positivity) hsq
  have him : (1 / (1 + w)).im = -w.im / Complex.normSq (1 + w) := by
    rw [one_div, Complex.inv_im]
    simp only [Complex.add_im, Complex.one_im, zero_add]
  rw [him, abs_div, abs_neg, abs_of_pos hpos]
  calc |w.im| / Complex.normSq (1 + w) ≤ ρ / Complex.normSq (1 + w) :=
        div_le_div_of_nonneg_right hy hpos.le
    _ ≤ ρ / (1 - ρ) ^ 2 := by
        apply div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hy) (by positivity) hsq

/-- Theorem K.30, Step 1: the ratio `B/A` split along `A = D(1+w)`. -/
theorem ratio_identity (c D w X : ℂ) (hD : D ≠ 0) (hw : 1 + w ≠ 0) :
    (c * D + X) / (D * (1 + w)) = c / (1 + w) + X / (D * (1 + w)) := by
  field_simp

/-- Theorem K.30, Step 1: the closing inequality. -/
theorem criterion_split (h p ρ X Δ : ℝ) (w D Yc : ℂ) (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1)
    (hΔ : 0 < Δ) (hD : Δ ≤ ‖D‖) (hY : ‖Yc‖ ≤ X) (hh : 0 ≤ h)
    (hmain : X / (Δ * (1 - ρ)) < h / (1 + ρ) - |p| * (ρ / (1 - ρ) ^ 2)) :
    0 < (((h : ℂ) + (p : ℂ) * I) / (1 + w) + Yc / (D * (1 + w))).re := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg w) hw
  have hρ1 : 0 < 1 - ρ := by linarith
  have h1w : 1 - ρ ≤ ‖1 + w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    simp only [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le hΔ hD
  have hre1 := re_inv_ge w ρ hw hρ
  have him1 := im_inv_le w ρ hw hρ
  have e1 : (((h : ℂ) + (p : ℂ) * I) / (1 + w)).re =
      h * (1 / (1 + w)).re - p * (1 / (1 + w)).im := by
    rw [div_eq_mul_one_div]
    simp [Complex.mul_re]
  have hfirst : h / (1 + ρ) - |p| * (ρ / (1 - ρ) ^ 2) ≤
      (((h : ℂ) + (p : ℂ) * I) / (1 + w)).re := by
    rw [e1]
    have a1 : h / (1 + ρ) ≤ h * (1 / (1 + w)).re := by
      have := mul_le_mul_of_nonneg_left hre1 hh
      rwa [mul_one_div] at this
    have a2 : p * (1 / (1 + w)).im ≤ |p| * (ρ / (1 - ρ) ^ 2) := by
      calc p * (1 / (1 + w)).im ≤ |p * (1 / (1 + w)).im| := le_abs_self _
        _ = |p| * |(1 / (1 + w)).im| := abs_mul _ _
        _ ≤ |p| * (ρ / (1 - ρ) ^ 2) := mul_le_mul_of_nonneg_left him1 (abs_nonneg _)
    linarith
  have hsecond : |(Yc / (D * (1 + w))).re| ≤ X / (Δ * (1 - ρ)) := by
    calc |(Yc / (D * (1 + w))).re| ≤ ‖Yc / (D * (1 + w))‖ := Complex.abs_re_le_norm _
      _ = ‖Yc‖ / (‖D‖ * ‖1 + w‖) := by rw [norm_div, norm_mul]
      _ ≤ X / (Δ * (1 - ρ)) := by
        apply div_le_div₀ (le_trans (norm_nonneg _) hY) hY (by positivity)
        exact mul_le_mul hD h1w hρ1.le hDpos.le
  rw [Complex.add_re]
  have := neg_abs_le ((Yc / (D * (1 + w))).re)
  linarith

/-- `(m - R)(1 - S/(m - R)) = m - R - S`. -/
theorem lb_identity (m R S : ℝ) (h : 0 < m - R) : (m - R) * (1 - S / (m - R)) = m - R - S := by
  field_simp

/-- Monotonicity in `σ₀ ≤ 1` of the strip term with weight `|σ - σ₀|` (Step 1). -/
theorem mills_mono (L t y₁ σ₀ s : ℝ) (ht : 0 < t) (hs : s ^ 2 = t / 2) (hL : y₁ / t ≤ L)
    (h2 : 1 - σ₀ ≤ y₁ / 2) : -L + (1 - σ₀) / s ^ 2 ≤ 0 := by
  rw [hs]
  have : (1 - σ₀) / (t / 2) ≤ y₁ / t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith
  linarith

/-- Monotonicity in `σ₀ = 1 + u ≥ 1` of the strip term with weight `|σ - σ₀|` (Step 1). -/
theorem branch_mono (u s t y₁ L : ℝ) (ht : 0 < t) (hs : s ^ 2 = t / 2) (hu : u ≤ y₁ / 2)
    (hL : y₁ / t ≤ L) : u / s ^ 2 ≤ L := by
  rw [hs]
  have : u / (t / 2) ≤ y₁ / t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith
  linarith

/-- Completing the square in the strip term: `-Lμ + vL²/2 = -Lσ₀ - tL²/4`. -/
theorem square_complete (L t σ₀ : ℝ) :
    -L * (σ₀ + t * L / 2) + (t / 2) * L ^ 2 / 2 = -L * σ₀ - t * L ^ 2 / 4 := by
  ring

/-- Lemma K.29: `∑ (j + c) r^j = c/(1-r) + r/(1-r)² ≤ c/(1-r)²` for `c ≥ 1`. -/
theorem geom_tail (c r : ℝ) (hc : 1 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    c / (1 - r) + r / (1 - r) ^ 2 ≤ c / (1 - r) ^ 2 := by
  have h1 : 0 < 1 - r := by linarith
  have e : c / (1 - r) + r / (1 - r) ^ 2 = (c * (1 - r) + r) / (1 - r) ^ 2 := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- Lemma K.29: `-log(1-x) ≤ x/(1-x)` for `x < 1`. -/
theorem neg_log_one_sub_le (x : ℝ) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  linarith

/-- Lemma K.29: `log(1+x) ≤ x` for `x ≥ 0`. -/
theorem log_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- Lemma K.29: the local factor is bounded by the triangle inequality. -/
theorem local_factor_upper (a p : ℝ) (z : ℂ) :
    ‖1 - (a : ℂ) * z + (p : ℂ) * z ^ 2‖ ≤ 1 + |a| * ‖z‖ + |p| * ‖z‖ ^ 2 := by
  calc ‖1 - (a : ℂ) * z + (p : ℂ) * z ^ 2‖ ≤ ‖1 - (a : ℂ) * z‖ + ‖(p : ℂ) * z ^ 2‖ := norm_add_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * z‖ + ‖(p : ℂ) * z ^ 2‖ := by
        gcongr; exact norm_sub_le _ _
    _ = 1 + |a| * ‖z‖ + |p| * ‖z‖ ^ 2 := by
        simp [norm_pow, Complex.norm_real]

/-- Lemma K.29: under Hasse's bound `|a| ≤ 2q` the local factor is at most `(1 + qx)²`. -/
theorem hasse_local (a q x : ℝ) (ha : |a| ≤ 2 * q) (hx : 0 ≤ x) :
    1 + |a| * x + q ^ 2 * x ^ 2 ≤ (1 + q * x) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right ha hx]

end GaloisGRH.SplitWindow
