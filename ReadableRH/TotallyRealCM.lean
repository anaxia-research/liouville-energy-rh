import Mathlib

/-!
# Totally real and CM fields: the finite steps of Section 44

This file checks the steps of Section 44 of the paper that do not involve
L-functions. The extended Riemann hypothesis for totally real and CM fields is
the theorem of Axiom Math (Theorem 44.1 of the paper); Mathlib has no Hecke or
Artin L-functions, so that theorem, Brauer's induction theorem for Artin
L-functions and the explicit formula of Weil and Poitou are not formalized
here. What is checked:

* Corollary 44.10, complex conjugation: a `2 × 2` complex matrix `A` with
  `A * A = 1` and `det A = 1` is `1` or `-1`; an element of order dividing `2`
  in a group of odd order is trivial; under a faithful homomorphism, two
  elements sent to the same central element are equal and that element is
  central in the source.
* Corollary 44.12, the character criterion: a subset of a finite commutative
  group on which no nontrivial character is identically `1` generates the
  group.
* Theorem 44.13, the test function `G(u) = (1 - u) cos(πu) + sin(πu)/π`:
  its derivative, `G 0 = 1`, `G 1 = 0`, `0 ≤ G ≤ 1` and
  `1 - G u ≤ π² u² / 2` on `[0, 1]`; the bounds for `1/(2 sinh(x/2))`,
  `1/(2 cosh(x/2))` and `8 sinh(b/2)`; and the final inequality, with the
  explicit formula as a hypothesis.
-/

namespace ReadableRH.TotallyRealCM

open Real

/-! ## Complex conjugation (Corollary 44.10) -/

/-- A `2 × 2` complex matrix of square `1` and determinant `1` is `± 1`. -/
theorem matrix_two_eq_pm_one (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A * A = 1)
    (hd : A.det = 1) : A = 1 ∨ A = -1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  rw [Matrix.det_fin_two] at hd
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hb : b * (a + d) = 0 := by linear_combination h01
  have hc : c * (a + d) = 0 := by linear_combination h10
  by_cases hs : a + d = 0
  · exfalso
    have hd' : d = -a := by linear_combination hs
    rw [hd'] at hd h11
    have : (2 : ℂ) = 0 := by linear_combination -h00 - hd
    norm_num at this
  · have hb0 : b = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · exact absurd h hs
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · exact h
      · exact absurd h hs
    rw [hb0, hc0] at h00 h11 hd
    have ha2 : a * a = 1 := by linear_combination h00
    have had : a * d = 1 := by linear_combination hd
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at ha2
      norm_num at ha2
    have hda : d = a := by
      have : a * (d - a) = 0 := by linear_combination had - ha2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha0
      · linear_combination h
    have hpm : a = 1 ∨ a = -1 := by
      have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hpm with h1 | h1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at * <;> simp_all
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at * <;> simp_all

/-- In a finite group of odd order, an element whose square is `1` is `1`. -/
theorem eq_one_of_sq_eq_one_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {g : G} (hg : g ^ 2 = 1) : g = 1 := by
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
  have hc : orderOf g ∣ Fintype.card G := orderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
  have h1 : orderOf g ∣ Nat.gcd 2 (Fintype.card G) := Nat.dvd_gcd h2 hc
  rw [hcop] at h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)

/-- Under an injective homomorphism, elements with the same image are equal: all
complex conjugations with the image `ε I` are one element `c₀`. -/
theorem eq_of_faithful {G M : Type*} [Monoid G] [Monoid M] (ρ : G →* M)
    (hρ : Function.Injective ρ) {c c' : G} (h : ρ c = ρ c') : c = c' :=
  hρ h

/-- If an injective homomorphism sends `c` to an element commuting with
everything, then `c` is central. -/
theorem central_of_faithful {G M : Type*} [Monoid G] [Monoid M] (ρ : G →* M)
    (hρ : Function.Injective ρ) {c : G} (hs : ∀ x : M, x * ρ c = ρ c * x)
    (g : G) : g * c = c * g := by
  apply hρ
  rw [map_mul, map_mul, hs]

/-! ## Characters and generation (Corollary 44.12) -/

/-- If no nontrivial character of a finite commutative group is identically `1`
on `S`, then `S` generates the group. -/
theorem closure_eq_top_of_characters {G : Type*} [CommGroup G] [Finite G]
    (S : Set G) (h : ∀ φ : G →* ℂˣ, φ ≠ 1 → ∃ s ∈ S, φ s ≠ 1) :
    Subgroup.closure S = ⊤ := by
  by_contra hne
  set H := Subgroup.closure S
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun x _ => hall x)
  have hq : (QuotientGroup.mk g : G ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨ψ, hψ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ hq
  set φ : G →* ℂˣ := ψ.comp (QuotientGroup.mk' H)
  have hφ : φ ≠ 1 := by
    intro h1
    apply hψ
    have := congrArg (fun f : G →* ℂˣ => f g) h1
    simpa [φ] using this
  obtain ⟨s, hsS, hs⟩ := h φ hφ
  apply hs
  have : (QuotientGroup.mk s : G ⧸ H) = 1 :=
    (QuotientGroup.eq_one_iff s).mpr (Subgroup.subset_closure hsS)
  simp [φ, this]

/-! ## The test function (Theorem 44.13) -/

/-- The test function on `[0, 1]`. -/
noncomputable def G (u : ℝ) : ℝ := (1 - u) * cos (π * u) + sin (π * u) / π

theorem G_zero : G 0 = 1 := by simp [G]

theorem G_one : G 1 = 0 := by simp [G]

theorem hasDerivAt_G (u : ℝ) : HasDerivAt G (-(π * (1 - u) * sin (π * u))) u := by
  have h1 : HasDerivAt (fun u : ℝ => π * u) π u := by
    simpa using (hasDerivAt_id u).const_mul π
  have hc : HasDerivAt (fun u : ℝ => cos (π * u)) (-sin (π * u) * π) u :=
    (hasDerivAt_cos (π * u)).comp u h1
  have hs : HasDerivAt (fun u : ℝ => sin (π * u)) (cos (π * u) * π) u :=
    (hasDerivAt_sin (π * u)).comp u h1
  have hl : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have h := (hl.mul hc).add (hs.div_const π)
  have hπ : π ≠ 0 := pi_ne_zero
  have hG : G = fun u : ℝ => (1 - u) * cos (π * u) + sin (π * u) / π := rfl
  rw [hG]
  refine h.congr_deriv ?_
  field_simp
  ring

theorem deriv_G (u : ℝ) : deriv G u = -(π * (1 - u) * sin (π * u)) :=
  (hasDerivAt_G u).deriv

theorem continuous_G : Continuous G := by
  unfold G
  fun_prop

theorem G_antitoneOn : AntitoneOn G (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_G.continuousOn
  · intro x _
    exact (hasDerivAt_G x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_G]
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have hs : 0 ≤ sin (π * x) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · exact mul_nonneg pi_pos.le hx.1.le
      · nlinarith [pi_pos, hx.2]
    have : 0 ≤ π * (1 - x) * sin (π * x) := mul_nonneg (mul_nonneg pi_pos.le h1) hs
    linarith

theorem G_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ G u := by
  have := G_antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2
  rwa [G_one] at this

theorem G_le_one {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : G u ≤ 1 := by
  have := G_antitoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
  rwa [G_zero] at this

/-- `1 - G u ≤ π² u² / 2` on `[0, 1]`. -/
theorem one_sub_G_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - G u ≤ π ^ 2 * u ^ 2 / 2 := by
  set φ : ℝ → ℝ := fun v => π ^ 2 * v ^ 2 / 2 - 1 + G v with hφ
  have hd : ∀ v, HasDerivAt φ (π ^ 2 * v - π * (1 - v) * sin (π * v)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => π ^ 2 * v ^ 2 / 2) (π ^ 2 * v) v := by
      have h := ((hasDerivAt_pow 2 v).const_mul (π ^ 2)).div_const 2
      refine h.congr_deriv ?_
      norm_num
      ring
    have h := (h1.sub_const 1).add (hasDerivAt_G v)
    refine h.congr_deriv ?_
    ring
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Continuous.continuousOn (by
        show Continuous φ
        rw [hφ]
        exact (by fun_prop : Continuous fun v : ℝ => π ^ 2 * v ^ 2 / 2 - 1).add continuous_G))
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h1 : 0 ≤ 1 - x := by linarith [hx.2]
      have h1' : 1 - x ≤ 1 := by linarith [hx.1]
      have hs0 : 0 ≤ sin (π * x) := by
        apply sin_nonneg_of_nonneg_of_le_pi
        · exact mul_nonneg pi_pos.le hx.1.le
        · nlinarith [pi_pos, hx.2]
      have hsle : sin (π * x) ≤ π * x := sin_le (mul_nonneg pi_pos.le hx.1.le)
      have : (1 - x) * sin (π * x) ≤ π * x := by nlinarith
      nlinarith [pi_pos]
  have := hmono ⟨le_rfl, zero_le_one⟩ hu hu.1
  simp only [hφ, G_zero] at this
  linarith

/-- For `x ≥ 4`, `1 / (2 sinh(x/2)) ≤ e^{-x/2} / (1 - e^{-4})`. -/
theorem inv_two_sinh_le {x : ℝ} (hx : 4 ≤ x) :
    1 / (2 * sinh (x / 2)) ≤ exp (-(x / 2)) / (1 - exp (-4)) := by
  have he4 : exp (-4) < 1 := by
    have h := exp_lt_exp.mpr (show (-4 : ℝ) < 0 by norm_num)
    rwa [exp_zero] at h
  have hex : exp (-x) ≤ exp (-4) := exp_le_exp.mpr (by linarith)
  have hpos : 0 < 1 - exp (-4) := by linarith
  have hsinh : 2 * sinh (x / 2) = exp (x / 2) * (1 - exp (-x)) := by
    rw [sinh_eq, mul_sub, ← exp_add]
    ring_nf
  have hA : 0 < exp (x / 2) * (1 - exp (-4)) := mul_pos (exp_pos _) hpos
  have hB : exp (x / 2) * (1 - exp (-4)) ≤ 2 * sinh (x / 2) := by
    rw [hsinh]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hfinal : exp (-(x / 2)) / (1 - exp (-4)) = 1 / (exp (x / 2) * (1 - exp (-4))) := by
    rw [exp_neg]
    field_simp
  rw [hfinal]
  exact one_div_le_one_div_of_le hA hB

/-- `1 / (2 cosh(x/2)) ≤ e^{-x/2}`. -/
theorem inv_two_cosh_le (x : ℝ) : 1 / (2 * cosh (x / 2)) ≤ exp (-(x / 2)) := by
  have hc : exp (x / 2) ≤ 2 * cosh (x / 2) := by
    rw [cosh_eq]
    linarith [exp_pos (-(x / 2))]
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) hc

/-- `8 sinh(b/2) < 4 e^{b/2}`. -/
theorem eight_sinh_lt (b : ℝ) : 8 * sinh (b / 2) < 4 * exp (b / 2) := by
  rw [sinh_eq]
  linarith [exp_pos (-(b / 2))]

/-- `2 / (1 - e^{-4}) ≤ 2.04`. -/
theorem tail_constant : 2 / (1 - exp (-4)) ≤ 2.04 := by
  have he : (2.7182818283 : ℝ) ^ 4 < exp 4 := by
    have h := exp_one_gt_d9
    have : exp 4 = exp 1 ^ 4 := by
      rw [← exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have he' : exp (-4) < 1 / 51 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    have : (51 : ℝ) < 2.7182818283 ^ 4 := by norm_num
    linarith
  have hpos : 0 < 1 - exp (-4) := by linarith [exp_pos (-4)]
  rw [div_le_iff₀ hpos]
  nlinarith [exp_pos (-4)]

/-- The last step of Theorem 44.13: the explicit formula, with nonnegative sums
over zeros and prime ideals and the bounds for the three integrals, gives the
lower bound for `log rd_K = log Δ_K / n`. -/
theorem disc_bound {logD n r₁ γ c T₁ T₂ T₃ Z P b : ℝ} (hn : 0 < n) (hr₁ : 0 ≤ r₁)
    (hr₁n : r₁ ≤ n)
    (hEF : logD = π * r₁ / 2 + n * (γ + c) - n * T₁ - r₁ * T₂ - T₃ + Z + P)
    (hZ : 0 ≤ Z) (hP : 0 ≤ P)
    (hT₁ : T₁ ≤ 83.05 / b ^ 2 + 2.04 * exp (-(b / 2)))
    (hT₂ : T₂ ≤ 76.51 / b ^ 2 + 2 * exp (-(b / 2)))
    (hT₃ : T₃ ≤ 4 * exp (b / 2)) :
    γ + c + π * r₁ / (2 * n) - (83.05 + 76.51 * (r₁ / n)) / b ^ 2
      - 4.04 * exp (-(b / 2)) - 4 * exp (b / 2) / n ≤ logD / n := by
  have he : 0 ≤ exp (-(b / 2)) := (exp_pos _).le
  have hq : r₁ / n ≤ 1 := (div_le_one hn).mpr hr₁n
  have hq0 : 0 ≤ r₁ / n := div_nonneg hr₁ hn.le
  have key : logD / n = π * r₁ / (2 * n) + (γ + c) - T₁ - (r₁ / n) * T₂ - T₃ / n
      + Z / n + P / n := by
    rw [hEF]; field_simp
  rw [key]
  have h1 : (r₁ / n) * T₂ ≤ (r₁ / n) * (76.51 / b ^ 2 + 2 * exp (-(b / 2))) :=
    mul_le_mul_of_nonneg_left hT₂ hq0
  have h2 : T₃ / n ≤ 4 * exp (b / 2) / n := div_le_div_of_nonneg_right hT₃ hn.le
  have h3 : 0 ≤ Z / n := div_nonneg hZ hn.le
  have h4 : 0 ≤ P / n := div_nonneg hP hn.le
  have h5 : (r₁ / n) * (2 * exp (-(b / 2))) ≤ 2 * exp (-(b / 2)) := by nlinarith
  have h6 : (r₁ / n) * (76.51 / b ^ 2) = 76.51 * (r₁ / n) / b ^ 2 := by ring
  have h7 : (83.05 + 76.51 * (r₁ / n)) / b ^ 2 = 83.05 / b ^ 2 + 76.51 * (r₁ / n) / b ^ 2 := by
    ring
  rw [h7]
  nlinarith

end ReadableRH.TotallyRealCM
