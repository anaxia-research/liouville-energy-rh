import Mathlib

/-!
# Bhattacharjee's seam and the prime fluid (Subsection I.4)

The algebraic and real-variable steps of Lemma I.7, Theorem I.8 and Proposition I.9 of the
paper "Proof of the Grand Riemann Hypothesis". The analytic inputs (de Bruijn's strip theorem,
Dobner's theorem `Λ_F ≥ 0` for the extended Selberg class, the Hadamard product) enter as
hypotheses; everything else is proved here.

* `cole_hopf`: if `φ` solves the heat equation `∂_τ φ = ∂_z² φ` and does not vanish, then
  `v = -2 ∂_z φ / φ` solves the viscous Burgers equation `v_τ + v v_z = v_zz`
  (Proposition I.9(i)); `z` is complex and `τ` real.
* `root_normalisation`: `conj α_E · w_E = α_E` for `(α_E, w_E) = (1, 1)` and `(i, -1)`
  (Lemma I.7(iv)).
* `zero_point_*`: the zero `β + iγ` of `L(s, E)` corresponds to `z = 2γ - i(2β - 1)`;
  `z` is real iff `β = 1/2`, and `0 ≤ β ≤ 1` gives `|Im z| ≤ 1` (Lemma I.7(iii), Theorem I.8(i)).
* `strip_*`: the strip `|Im z| ≤ (max (Δ² - 2t) 0)^{1/2}` collapses to the real line exactly
  when `t ≥ Δ²/2`, so for `Δ = 1` at `t ≥ 1/2` (Theorem I.8(i)).
* `seam_theorem`: from the half-line property and Dobner's bound, `0 ≤ Λ ≤ 1/2`,
  `RH ↔ Λ = 0`, and the first blow-up time `sInf {τ | -τ < Λ}` equals `-Λ` (Theorem I.8,
  Proposition I.9(v)).
* `pair_term`, `pair_law`, `collision_time`: the pair law `d(δ²)/dτ ≥ -8` and the collision
  time `δ²/8` (Proposition I.9(iv)).
* `table_first_meetings`: the five first meetings of Table 27 satisfy `|t_c| ≥ δ²/8`.
-/

namespace GaloisGRH.Seam

open Complex Real Set

/-! ## The Cole–Hopf transform -/

section ColeHopf

variable (φ φ₁ φ₂ φ₃ : ℝ → ℂ → ℂ)

/-- The prime fluid `v = -2 ∂_z φ / φ`, written with `φ₁ = ∂_z φ`. -/
noncomputable def fluid (t : ℝ) (z : ℂ) : ℂ := -2 * φ₁ t z / φ t z

/-- Proposition I.9(i): the Cole–Hopf transform of a nonvanishing solution of the heat
equation `∂_τ φ = ∂_z² φ` solves the viscous Burgers equation. The hypotheses say that
`φ₁, φ₂, φ₃` are the first three `z`-derivatives of `φ`, and that `∂_τ φ = φ₂`,
`∂_τ φ₁ = φ₃`. The conclusion gives the three derivatives of `v` and the equation
`v_τ + v v_z = v_zz`. -/
theorem cole_hopf
    (hφ : ∀ t z, φ t z ≠ 0)
    (h0 : ∀ t z, HasDerivAt (fun y => φ t y) (φ₁ t z) z)
    (h1 : ∀ t z, HasDerivAt (fun y => φ₁ t y) (φ₂ t z) z)
    (h2 : ∀ t z, HasDerivAt (fun y => φ₂ t y) (φ₃ t z) z)
    (ht0 : ∀ t z, HasDerivAt (fun s => φ s z) (φ₂ t z) t)
    (ht1 : ∀ t z, HasDerivAt (fun s => φ₁ s z) (φ₃ t z) t)
    (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => fluid φ φ₁ s z)
      (-2 * (φ₃ t z / φ t z - φ₁ t z * φ₂ t z / φ t z ^ 2)) t ∧
    HasDerivAt (fun y => fluid φ φ₁ t y)
      (-2 * (φ₂ t z / φ t z - φ₁ t z ^ 2 / φ t z ^ 2)) z ∧
    HasDerivAt (fun y => deriv (fun w => fluid φ φ₁ t w) y)
      (-2 * (φ₃ t z / φ t z - 3 * φ₁ t z * φ₂ t z / φ t z ^ 2
        + 2 * φ₁ t z ^ 3 / φ t z ^ 3)) z ∧
    -2 * (φ₃ t z / φ t z - φ₁ t z * φ₂ t z / φ t z ^ 2)
      + fluid φ φ₁ t z * (-2 * (φ₂ t z / φ t z - φ₁ t z ^ 2 / φ t z ^ 2)) =
      -2 * (φ₃ t z / φ t z - 3 * φ₁ t z * φ₂ t z / φ t z ^ 2
        + 2 * φ₁ t z ^ 3 / φ t z ^ 3) := by
  have hfun : (fun w => fluid φ φ₁ t w) = (fun y => -2 * φ₁ t y) / (fun y => φ t y) := by
    funext w
    simp [fluid]
  -- the `z`-derivative of `v` at every point
  have hz : ∀ y, HasDerivAt (fun w => fluid φ φ₁ t w)
      (-2 * (φ₂ t y / φ t y - φ₁ t y ^ 2 / φ t y ^ 2)) y := by
    intro y
    have ha := hφ t y
    have := ((h1 t y).const_mul (-2 : ℂ)).div (h0 t y) ha
    rw [hfun]
    convert this using 1
    field_simp
    ring
  have hderiv : deriv (fun w => fluid φ φ₁ t w) =
      fun y => -2 * (φ₂ t y / φ t y - φ₁ t y ^ 2 / φ t y ^ 2) := by
    funext y
    exact (hz y).deriv
  have ha : φ t z ≠ 0 := hφ t z
  refine ⟨?_, hz z, ?_, ?_⟩
  · have hfunt : (fun s => fluid φ φ₁ s z) = (fun s => -2 * φ₁ s z) / (fun s => φ s z) := by
      funext s
      simp [fluid]
    have := ((ht1 t z).const_mul (-2 : ℂ)).div (ht0 t z) ha
    rw [hfunt]
    convert this using 1
    field_simp
    ring
  · rw [hderiv]
    have e1 : HasDerivAt (fun y => φ₁ t y ^ 2) (2 * φ₁ t z * φ₂ t z) z := by
      have := (h1 t z).pow 2
      convert this using 1
      push_cast
      ring
    have e2 : HasDerivAt (fun y => φ t y ^ 2) (2 * φ t z * φ₁ t z) z := by
      have := (h0 t z).pow 2
      convert this using 1
      push_cast
      ring
    have hsq := e1.div e2 (pow_ne_zero 2 ha)
    have hc := (h2 t z).div (h0 t z) ha
    have := (hc.sub hsq).const_mul (-2 : ℂ)
    convert this using 1
    field_simp
    ring
  · simp only [fluid]
    field_simp
    ring

end ColeHopf

/-! ## The normalisation of the gamma factor -/

/-- Lemma I.7(iv): with `α_E = 1` for root number `1` and `α_E = i` for root number `-1`,
`conj α_E · w_E = α_E`, so `ξ(s) = α_E Λ(s + 1/2, E)` satisfies `ξ(s) = conj ξ(1 - conj s)`. -/
theorem root_normalisation :
    (starRingEnd ℂ) 1 * 1 = (1 : ℂ) ∧ (starRingEnd ℂ) I * (-1) = I := by
  constructor
  · simp
  · simp

/-- Lemma I.7(i): `Φ_E(u) ∈ α_E ℝ` gives `conj Φ_E(u) = w_E Φ_E(u)`. -/
theorem conj_of_real_multiple (x : ℝ) :
    (starRingEnd ℂ) ((1 : ℂ) * x) = 1 * ((1 : ℂ) * x) ∧
    (starRingEnd ℂ) (I * x) = (-1) * (I * x) := by
  constructor
  · simp
  · simp [map_mul, Complex.conj_ofReal]

/-! ## Zeros and the strip -/

/-- The point of the seam that carries the zero `β + iγ` of `L(s, E)`. -/
def zeroPoint (β γ : ℝ) : ℂ := ⟨2 * γ, -(2 * β - 1)⟩

/-- Lemma I.7(iii): `1/2 + i z / 2 = β + i γ` at `z = zeroPoint β γ`. -/
theorem zeroPoint_spec (β γ : ℝ) :
    (1 / 2 : ℂ) + I * zeroPoint β γ / 2 = ⟨β, γ⟩ := by
  apply Complex.ext
  · simp [zeroPoint]
    ring
  · simp [zeroPoint]

/-- Lemma I.7(iii): the point is real exactly when `β = 1/2`. -/
theorem zero_point_real_iff (β γ : ℝ) : (zeroPoint β γ).im = 0 ↔ β = 1 / 2 := by
  simp only [zeroPoint]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Theorem I.8(i): a zero in the critical strip `0 ≤ β ≤ 1` gives `|Im z| ≤ 1`. -/
theorem zero_point_strip (β γ : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : |(zeroPoint β γ).im| ≤ 1 := by
  simp only [zeroPoint]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The half-width of de Bruijn's strip at blur `t`, starting from width `Δ`. -/
noncomputable def stripWidth (Δ t : ℝ) : ℝ := Real.sqrt (max (Δ ^ 2 - 2 * t) 0)

/-- Theorem I.8(i): the strip collapses to the real line exactly from `t = Δ²/2` on. -/
theorem strip_zero_iff (Δ t : ℝ) : stripWidth Δ t = 0 ↔ Δ ^ 2 / 2 ≤ t := by
  unfold stripWidth
  rw [Real.sqrt_eq_zero (le_max_right _ _)]
  constructor
  · intro h
    have : Δ ^ 2 - 2 * t ≤ 0 := by
      have := le_max_left (Δ ^ 2 - 2 * t) 0
      linarith
    linarith
  · intro h
    have : Δ ^ 2 - 2 * t ≤ 0 := by linarith
    exact max_eq_right this

/-- Theorem I.8(i) with `Δ = 1`: the fibre of every curve closes at blur `1/2`. -/
theorem strip_closes_at_half (t : ℝ) (ht : 1 / 2 ≤ t) : stripWidth 1 t = 0 :=
  (strip_zero_iff 1 t).mpr (by norm_num; linarith)

/-- Theorem I.8(i): for `0 ≤ t ≤ 1/2` the strip of width `1` has half-width `(1 - 2t)^{1/2}`. -/
theorem strip_width_one (t : ℝ) (ht : t ≤ 1 / 2) : stripWidth 1 t = Real.sqrt (1 - 2 * t) := by
  unfold stripWidth
  have h : (0 : ℝ) ≤ 1 ^ 2 - 2 * t := by norm_num; linarith
  rw [max_eq_left h, one_pow]

/-! ## The seam theorem: the logic of Theorem I.8 and Proposition I.9(v) -/

/-- Theorem I.8 (ii)–(v) and Proposition I.9(v), from the analytic inputs:
`closes t` (all zeros of `H_{E,t}` real) holds exactly on `[Λ, ∞)` (Dobner's Theorem 1 with
de Bruijn's theorem), it holds at `1/2` (part (i)), `Λ ≥ 0` (Dobner's Theorem 2), and RH for
`L(s, E)`, the closing of the torus and `S_E(∞) = 0` are each equivalent to `closes 0`
(Lemma I.7(iii), Proposition I.5). Conclusions: `0 ≤ Λ ≤ 1/2`; RH ↔ `Λ = 0` ↔ torus ↔
`S_E(∞) = 0`; the first blow-up time `sInf {τ | ¬ closes (-τ)}` equals `-Λ`, and RH holds
iff it is `0`. -/
theorem seam_theorem (closes : ℝ → Prop) (Λ : ℝ) (RH torus cantorZero : Prop)
    (hhalf : ∀ t, closes t ↔ Λ ≤ t)
    (hclosed : closes (1 / 2))
    (hdobner : 0 ≤ Λ)
    (hRH : RH ↔ closes 0)
    (htorus : torus ↔ RH)
    (hcantor : cantorZero ↔ RH) :
    (0 ≤ Λ ∧ Λ ≤ 1 / 2) ∧
    (RH ↔ Λ = 0) ∧ (torus ↔ Λ = 0) ∧ (cantorZero ↔ Λ = 0) ∧
    sInf {τ : ℝ | ¬ closes (-τ)} = -Λ ∧
    (RH ↔ sInf {τ : ℝ | ¬ closes (-τ)} = 0) := by
  have hle : Λ ≤ 1 / 2 := (hhalf _).mp hclosed
  have hRH' : RH ↔ Λ = 0 := by
    rw [hRH, hhalf]
    constructor
    · intro h; linarith
    · intro h; linarith
  have hset : {τ : ℝ | ¬ closes (-τ)} = Ioi (-Λ) := by
    ext τ
    simp only [Set.mem_ofPred_eq, mem_Ioi, hhalf, not_le]
    constructor <;> intro h <;> linarith
  have hinf : sInf {τ : ℝ | ¬ closes (-τ)} = -Λ := by
    rw [hset, csInf_Ioi]
  refine ⟨⟨hdobner, hle⟩, hRH', htorus.trans hRH', hcantor.trans hRH', hinf, ?_⟩
  rw [hinf, hRH']
  constructor <;> intro h <;> linarith

/-! ## The pair law -/

/-- The term of the pair law: for a pole `q` outside the interval `[a, b]`,
`1/(b - q) - 1/(a - q) = -(b - a)/((b - q)(a - q))`, and the denominator is positive. -/
theorem pair_term (a b q : ℝ) (hq : q < a ∨ b < q) (hab : a < b) :
    1 / (b - q) - 1 / (a - q) = -(b - a) / ((b - q) * (a - q)) ∧
    0 < (b - q) * (a - q) := by
  have hpos : 0 < (b - q) * (a - q) := by
    rcases hq with hq | hq
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hb : b - q ≠ 0 := by
    intro h; rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have ha : a - q ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨?_, hpos⟩
  field_simp
  ring

/-- Proposition I.9(iv) for finitely many other poles `q j`, all outside `[a, b]`: if the two
adjacent poles move by the pole law, so that `d(b - a)/dτ = -2 (2/δ + Σ_j (1/(b - q_j) -
1/(a - q_j)))` with `δ = b - a`, then `d(δ²)/dτ = 2δ · dδ/dτ = -8 + 4δ² Σ_j 1/((b - q_j)(a - q_j))
≥ -8`. -/
theorem pair_law {ι : Type*} (s : Finset ι) (q : ι → ℝ) (a b : ℝ) (hab : a < b)
    (hq : ∀ j ∈ s, q j < a ∨ b < q j) :
    2 * (b - a) * (-2 * (2 / (b - a) + ∑ j ∈ s, (1 / (b - q j) - 1 / (a - q j)))) =
      -8 + 4 * (b - a) ^ 2 * ∑ j ∈ s, 1 / ((b - q j) * (a - q j)) ∧
    -8 ≤ 2 * (b - a) * (-2 * (2 / (b - a) + ∑ j ∈ s, (1 / (b - q j) - 1 / (a - q j)))) := by
  have hδ : b - a ≠ 0 := by linarith
  have hterm : ∀ j ∈ s, 1 / (b - q j) - 1 / (a - q j) =
      -(b - a) * (1 / ((b - q j) * (a - q j))) := by
    intro j hj
    rw [(pair_term a b (q j) (hq j hj) hab).1]
    ring
  have hsum : ∑ j ∈ s, (1 / (b - q j) - 1 / (a - q j)) =
      -(b - a) * ∑ j ∈ s, 1 / ((b - q j) * (a - q j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hid : 2 * (b - a) * (-2 * (2 / (b - a) + ∑ j ∈ s, (1 / (b - q j) - 1 / (a - q j)))) =
      -8 + 4 * (b - a) ^ 2 * ∑ j ∈ s, 1 / ((b - q j) * (a - q j)) := by
    rw [hsum]
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnn : 0 ≤ ∑ j ∈ s, 1 / ((b - q j) * (a - q j)) :=
    Finset.sum_nonneg fun j hj => le_of_lt (one_div_pos.mpr (pair_term a b (q j) (hq j hj) hab).2)
  have : 0 ≤ 4 * (b - a) ^ 2 * ∑ j ∈ s, 1 / ((b - q j) * (a - q j)) := by positivity
  linarith

/-- Proposition I.9(iv): if `f = δ²` has derivative at least `-8` everywhere, then from
`f τ₀ = δ₀²` to a collision `f τ₁ = 0` at `τ₁ ≥ τ₀` takes fluid time at least `δ₀²/8`. -/
theorem collision_time (f f' : ℝ → ℝ) (hf : ∀ τ, HasDerivAt f (f' τ) τ)
    (hf' : ∀ τ, -8 ≤ f' τ) (τ₀ τ₁ δ₀ : ℝ) (h01 : τ₀ ≤ τ₁)
    (h0 : f τ₀ = δ₀ ^ 2) (h1 : f τ₁ = 0) :
    δ₀ ^ 2 / 8 ≤ τ₁ - τ₀ := by
  have hd : ∀ τ, HasDerivAt (fun τ => f τ + 8 * τ) (f' τ + 8) τ := by
    intro τ
    have h := (hf τ).add ((hasDerivAt_id' τ).const_mul (8 : ℝ))
    convert h using 1
    ring
  have hg : Monotone (fun τ => f τ + 8 * τ) := by
    apply monotone_of_deriv_nonneg
    · intro τ
      exact (hd τ).differentiableAt
    · intro τ
      rw [(hd τ).deriv]
      have := hf' τ
      linarith
  have := hg h01
  simp only at this
  rw [h0, h1] at this
  linarith

/-! ## Table 27 -/

/-- Table 27: the first meeting in the window for `11a1, 14a1, 15a1, 17a1, 37a1` lies at least
`δ²/8` below `0`, with `δ = 2(γ' - γ)` for the two zeros that meet (values as printed). -/
theorem table_first_meetings :
    (2 * (28.6839 - 28.4496 : ℝ)) ^ 2 / 8 ≤ 0.0281 ∧
    (2 * (27.9374 - 27.3480 : ℝ)) ^ 2 / 8 ≤ 0.2052 ∧
    (2 * (26.6755 - 25.8450 : ℝ)) ^ 2 / 8 ≤ 0.4921 ∧
    (2 * (27.7598 - 27.3794 : ℝ)) ^ 2 / 8 ≤ 0.0783 ∧
    (2 * (29.2817 - 29.0297 : ℝ)) ^ 2 / 8 ≤ 0.0332 := by
  norm_num

/-! ## Appendices J and K: the junction over finite Galois groups and the strict bound -/

/-- Theorem J.2(ii): a de Bruijn--Newman constant that is at most `0` (all zeros real at blur `0`)
and at least `0` (Dobner) is `0`. -/
theorem galois_junction {Λ : ℝ} (hle : Λ ≤ 0) (hge : 0 ≤ Λ) : Λ = 0 :=
  le_antisymm hle hge

/-- Lemma K.4: the blur `λ` of Ki, Kim and Lee is a quarter of the blur `t` of the seam, so
their threshold `1/8` is the blur `1/2`. -/
theorem kkl_threshold : 4 * (1 / 8 : ℝ) = 1 / 2 := by norm_num

/-- The arithmetic of Theorem K.6, in general form: if the zeros at blur `t₁` lie in the strip of
half-width `Δ₀` with `Δ₀² = 1 - 2t₁`, and after a further blur `λ > 0` they lie in a strip of
half-width `Δ` with `Δ² < Δ₀² - 2λ`, then the blur `t₁ + λ + Δ²/2` at which every zero is real
lies below `1/2`. -/
theorem strict_strip_bound {t₁ lam Δ₀ Δ : ℝ} (h₀ : Δ₀ ^ 2 = 1 - 2 * t₁)
    (hΔ : Δ ^ 2 < Δ₀ ^ 2 - 2 * lam) : t₁ + lam + Δ ^ 2 / 2 < 1 / 2 := by
  rw [h₀] at hΔ
  linarith

/-- Theorem K.6: with `t₁ = 1/4` and `λ = 1/8`, any `Λ ≤ 3/8 + Δ²/2` with `Δ² < 1/4` satisfies
`Λ < 1/2`. -/
theorem strict_bound {Λ Δ : ℝ} (hΛ : Λ ≤ 3 / 8 + Δ ^ 2 / 2) (hΔ : Δ ^ 2 < 1 / 4) :
    Λ < 1 / 2 := by
  have h := strict_strip_bound (t₁ := 1 / 4) (lam := 1 / 8) (Δ₀ := Real.sqrt (1 / 2)) (Δ := Δ)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; linarith)
  linarith

/-- Corollary K.7: the first blow-up time `T = -Λ` of the prime fluid lies in `(-1/2, 0]`. -/
theorem blowup_time_window {Λ : ℝ} (hge : 0 ≤ Λ) (hlt : Λ < 1 / 2) :
    -(1 / 2 : ℝ) < -Λ ∧ -Λ ≤ 0 := by
  constructor <;> linarith

end GaloisGRH.Seam
