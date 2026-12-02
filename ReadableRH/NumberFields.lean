import Mathlib

/-!
# Number fields: the half-plane constant and the counting steps

This file checks the parts of Section 43 of the paper (Part V, "A zero-free half-plane for
every number field") that do not need Hecke `L`-functions, class field theory or the
Chebotarev density theorem, none of which is in Mathlib.

* `exists_liu_root`, `Bflat`: the constant `B♭ = 0.874886647…` is a root of Liu's quartic in
  `[0.874886, 0.874887]`; the exponents used in the paper (`δ♭ = 1 - B♭`, `1/δ♭ < 8`,
  `(2B♭ - 1)/4`, `(3 + B♭)/4`, `1/(2δ♭) < 4`) follow.
* `interp_exponent`: the Phragmén–Lindelöf exponent of Theorem 43.4 (i).
* `exists_threshold`: Lemma 43.9 (every `x ≥ A T^{1/δ} (log T)^{2/δ}` has
  `x^δ ≥ C T (log x)^2`), with an explicit `A`.
* `card_mul_log_two_le`: the counting step of Lemma 43.10.
* `nonsplit_count`: the counting step of Theorem 43.11, from the Chebotarev inequalities of
  Frei, Sofos and Widmer taken as hypotheses.
* `rayclass_count`: the counting step of Corollary 43.14, from the same inequality.
* `card_trace_le`, `card_GL2`, `trace_ratio_le`: the matrix counts in the proof of
  Corollary 43.7 (a trace class of `GL₂(𝔽_p)` has at most `p³` elements, `GL₂(𝔽_p)` has
  `(p² - 1)(p² - p)`, so the ratio is at most `2/p` for `p ≥ 3`).
-/

open Real Finset

namespace ReadableRH.NumberFields

/-! ## The constant `B♭` -/

/-- Liu's quartic; `B♭` is its root near `0.8749`. -/
noncomputable def liuPoly (B : ℝ) : ℝ :=
  133488 * B ^ 4 - 376596 * B ^ 3 + 384534 * B ^ 2 - 167541 * B + 26231

theorem liuPoly_left_pos : 0 < liuPoly 0.874886 := by
  unfold liuPoly; norm_num

theorem liuPoly_right_neg : liuPoly 0.874887 < 0 := by
  unfold liuPoly; norm_num

theorem exists_liu_root : ∃ B ∈ Set.Icc (0.874886 : ℝ) 0.874887, liuPoly B = 0 := by
  have hc : ContinuousOn liuPoly (Set.Icc (0.874886 : ℝ) 0.874887) := by
    unfold liuPoly; fun_prop
  obtain ⟨B, hB, hfB⟩ :=
    intermediate_value_Icc' (by norm_num) hc ⟨liuPoly_right_neg.le, liuPoly_left_pos.le⟩
  exact ⟨B, hB, hfB⟩

/-- The constant `B♭` of Liu's half-plane. -/
noncomputable def Bflat : ℝ := Classical.choose exists_liu_root

theorem Bflat_mem : Bflat ∈ Set.Icc (0.874886 : ℝ) 0.874887 :=
  (Classical.choose_spec exists_liu_root).1

theorem liuPoly_Bflat : liuPoly Bflat = 0 :=
  (Classical.choose_spec exists_liu_root).2

/-- `δ♭ = 1 - B♭`. -/
noncomputable def δflat : ℝ := 1 - Bflat

theorem δflat_bounds : (0.125113 : ℝ) ≤ δflat ∧ δflat ≤ 0.125114 := by
  have h := Bflat_mem; unfold δflat; constructor <;> linarith [h.1, h.2]

theorem δflat_pos : 0 < δflat := by linarith [δflat_bounds.1]

theorem δflat_le_half : δflat ≤ 1 / 2 := by linarith [δflat_bounds.2]

/-- `1/δ♭ = 7.9927… < 8`: the exponent `7.993` of Section 43.2. -/
theorem inv_δflat_lt_eight : 1 / δflat < 8 := by
  rw [div_lt_iff₀ δflat_pos]; linarith [δflat_bounds.1]

theorem inv_δflat_gt : (7.99 : ℝ) < 1 / δflat := by
  rw [lt_div_iff₀ δflat_pos]; linarith [δflat_bounds.2]

/-- `1/(2δ♭) < 4`: the exponent of `|D|` in Corollary 43.15. -/
theorem inv_two_δflat_lt_four : 1 / (2 * δflat) < 4 := by
  rw [div_lt_iff₀ (by linarith [δflat_pos])]; linarith [δflat_bounds.1]

/-- The subconvexity exponent `ϑ♭ = (2B♭ - 1)/4 = 0.18744…` lies strictly below the convexity
exponent `1/4`. -/
theorem subconvex_exponent :
    (0.187443 : ℝ) ≤ (2 * Bflat - 1) / 4 ∧ (2 * Bflat - 1) / 4 < 1 / 4 := by
  have h := Bflat_mem; constructor <;> linarith [h.1, h.2]

/-- The Lang–Trotter exponent `(3 + B♭)/4 = 1 - δ♭/4 < 0.96873`. -/
theorem langTrotter_exponent :
    (3 + Bflat) / 4 = 1 - δflat / 4 ∧ (3 + Bflat) / 4 < 0.96873 := by
  have h := Bflat_mem; unfold δflat; constructor
  · ring
  · linarith [h.2]

/-- Phragmén–Lindelöf between `σ_L = 1 - σ_R` and `σ_R`: the exponent at `σ` of the line
interpolation from `0` at `σ_R` to `σ_R - 1/2` at `σ_L` is `(σ_R - σ)/2`. -/
theorem interp_exponent {σR σ : ℝ} (h : σR ≠ 1 / 2) :
    (σR - σ) / (σR - (1 - σR)) * (σR - 1 / 2) = (σR - σ) / 2 := by
  have h2 : σR - (1 - σR) = 2 * (σR - 1 / 2) := by ring
  have h3 : σR - 1 / 2 ≠ 0 := sub_ne_zero.mpr h
  have h4 : 2 * (σR - 1 / 2) ≠ 0 := mul_ne_zero two_ne_zero h3
  rw [h2, div_mul_eq_mul_div, div_eq_div_iff h4 two_ne_zero]
  ring

/-! ## Lemma 43.9: the threshold -/

private lemma add_le_two_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ 2 * (a * b) := by
  nlinarith

/-- `(log (x₀ t))² ≤ 2 (log x₀)² + 2 (log t)²`. -/
private lemma log_mul_sq_le {x0 t : ℝ} (hx0 : 0 < x0) (ht : 0 < t) :
    (log (x0 * t)) ^ 2 ≤ 2 * (log x0) ^ 2 + 2 * (log t) ^ 2 := by
  rw [log_mul hx0.ne' ht.ne']
  nlinarith [sq_nonneg (log x0 - log t)]

/-- `(log t)² ≤ 4 t^δ / δ²` for `t ≥ 1`. -/
private lemma log_sq_le_rpow {t δ : ℝ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    (log t) ^ 2 ≤ 4 * t ^ δ / δ ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hlogt0 : 0 ≤ log t := log_nonneg ht
  have h : log t ≤ t ^ (δ / 2) / (δ / 2) := log_le_rpow_div ht0.le (by positivity)
  have e : t ^ (δ / 2) / (δ / 2) = 2 * t ^ (δ / 2) / δ := by field_simp
  have h' : log t ≤ 2 * t ^ (δ / 2) / δ := e ▸ h
  have hsq : (t ^ (δ / 2)) ^ 2 = t ^ δ := by
    rw [← rpow_natCast, ← rpow_mul ht0.le]; norm_num
  calc (log t) ^ 2 ≤ (2 * t ^ (δ / 2) / δ) ^ 2 := pow_le_pow_left₀ hlogt0 h' 2
    _ = 4 * (t ^ (δ / 2)) ^ 2 / δ ^ 2 := by ring
    _ = 4 * t ^ δ / δ ^ 2 := by rw [hsq]

/-- `(A T^{1/δ} (log T)^{2/δ})^δ = A^δ T (log T)²`. -/
private lemma x0_rpow {A T δ : ℝ} (hA : 0 < A) (hT : 0 < T) (hl : 0 < log T) (hδ : 0 < δ) :
    (A * T ^ (1 / δ) * (log T) ^ (2 / δ)) ^ δ = A ^ δ * T * (log T) ^ 2 := by
  have hTp : 0 < T ^ (1 / δ) := rpow_pos_of_pos hT _
  have hlp : 0 < (log T) ^ (2 / δ) := rpow_pos_of_pos hl _
  rw [mul_rpow (by positivity) hlp.le, mul_rpow hA.le hTp.le, ← rpow_mul hT.le,
    ← rpow_mul hl.le]
  have e1 : 1 / δ * δ = 1 := by field_simp
  have e2 : 2 / δ * δ = 2 := by field_simp
  rw [e1, e2, rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- `log (A T^{1/δ} (log T)^{2/δ}) ≤ (6/δ) log A log T`. -/
private lemma log_x0_le {A T δ : ℝ} (hA0 : 0 < A) (hT0 : 0 < T) (hA : 1 ≤ log A)
    (hT : 1 ≤ log T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    log (A * T ^ (1 / δ) * (log T) ^ (2 / δ)) ≤ 6 / δ * (log A * log T) := by
  have hl0 : 0 < log T := by linarith
  have hTp : 0 < T ^ (1 / δ) := rpow_pos_of_pos hT0 _
  have hlp : 0 < (log T) ^ (2 / δ) := rpow_pos_of_pos hl0 _
  have hl : log (A * T ^ (1 / δ) * (log T) ^ (2 / δ))
      = log A + 1 / δ * log T + 2 / δ * log (log T) := by
    rw [log_mul (by positivity) hlp.ne', log_mul hA0.ne' hTp.ne', log_rpow hT0, log_rpow hl0]
  have hll : log (log T) ≤ log T := by
    have := log_le_sub_one_of_pos hl0; linarith
  have h2 : 2 / δ * log (log T) ≤ 2 / δ * log T :=
    mul_le_mul_of_nonneg_left hll (by positivity)
  have h3 : 1 ≤ 3 / δ * log T := by
    have h3a : 3 ≤ 3 / δ := by rw [le_div_iff₀ hδ]; linarith
    nlinarith
  have h4 := add_le_two_mul hA h3
  have e : 1 / δ * log T + 2 / δ * log T = 3 / δ * log T := by ring
  have e2 : 2 * (log A * (3 / δ * log T)) = 6 / δ * (log A * log T) := by ring
  rw [hl]
  linarith

/-- `144 C L² / δ² ≤ e^{δ L}` once `L ≥ 864 C / δ⁵`. -/
private lemma exp_bound {δ C L : ℝ} (hδ : 0 < δ) (hL0 : 0 < L)
    (hL : 864 * C / δ ^ 5 ≤ L) : 144 * C * L ^ 2 / δ ^ 2 ≤ exp (δ * L) := by
  have h2 : (δ * L) ^ 3 / 6 ≤ exp (δ * L) := by
    have := pow_div_factorial_le_exp (x := δ * L) (by positivity) 3
    simpa [Nat.factorial] using this
  refine le_trans ?_ h2
  have hδ5 : 0 < δ ^ 5 := by positivity
  have key : 864 * C ≤ L * δ ^ 5 := by
    have := (div_le_iff₀ hδ5).mp hL; linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hL2 : 0 ≤ L ^ 2 := by positivity
  calc 144 * C * L ^ 2 * 6 = (864 * C) * L ^ 2 := by ring
    _ ≤ (L * δ ^ 5) * L ^ 2 := mul_le_mul_of_nonneg_right key hL2
    _ = (δ * L) ^ 3 * δ ^ 2 := by ring

/-- Lemma 43.9. For `0 < δ ≤ 1` and `C > 0` there is `A ≥ e¹⁶` such that every `T ≥ e` and
every `x ≥ A T^{1/δ} (log T)^{2/δ}` satisfy `C T (log x)² ≤ x^δ`. -/
theorem exists_threshold {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) :
    ∃ A : ℝ, exp 16 ≤ A ∧ ∀ T x : ℝ, exp 1 ≤ T →
      A * T ^ (1 / δ) * (log T) ^ (2 / δ) ≤ x → C * T * (log x) ^ 2 ≤ x ^ δ := by
  obtain ⟨L, hL16, hLC⟩ : ∃ L : ℝ, 16 ≤ L ∧ 864 * C / δ ^ 5 ≤ L :=
    ⟨max 16 (864 * C / δ ^ 5), le_max_left _ _, le_max_right _ _⟩
  have hL0 : 0 < L := by linarith
  refine ⟨exp L, exp_le_exp.mpr hL16, ?_⟩
  intro T x hT hx
  have hA0 : 0 < exp L := exp_pos L
  have hlogA : log (exp L) = L := log_exp L
  have hT0 : 0 < T := lt_of_lt_of_le (exp_pos 1) hT
  have hlogT : 1 ≤ log T := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hT
  have hlogT0 : 0 < log T := by linarith
  have hAδ : 144 * C * L ^ 2 / δ ^ 2 ≤ exp L ^ δ := by
    rw [← exp_mul, mul_comm L δ]; exact exp_bound hδ hL0 hLC
  -- the point `x₀` and the ratio `t = x / x₀ ≥ 1`
  have hx0δ := x0_rpow hA0 hT0 hlogT0 hδ
  have hlx0 := log_x0_le hA0 hT0 (by rw [hlogA]; linarith) hlogT hδ hδ1
  rw [hlogA] at hlx0
  generalize hx0def : exp L * T ^ (1 / δ) * (log T) ^ (2 / δ) = x0 at hx hx0δ hlx0
  generalize hAδdef : exp L ^ δ = Aδ at hAδ hx0δ
  have hAδ0 : 0 ≤ Aδ := le_trans (by positivity) hAδ
  have hx00 : 0 < x0 := by
    rw [← hx0def]
    have := rpow_pos_of_pos hT0 (1 / δ)
    have := rpow_pos_of_pos hlogT0 (2 / δ)
    positivity
  have hlx0nn : 0 ≤ log x0 := by
    have h1 : 1 ≤ x0 := by
      rw [← hx0def]
      have a : 1 ≤ exp L := one_le_exp hL0.le
      have b : 1 ≤ T ^ (1 / δ) :=
        one_le_rpow (le_trans (by linarith [add_one_le_exp (1:ℝ)]) hT) (by positivity)
      have c : 1 ≤ (log T) ^ (2 / δ) := one_le_rpow hlogT (by positivity)
      calc (1:ℝ) = 1 * 1 * 1 := by ring
        _ ≤ exp L * T ^ (1 / δ) * (log T) ^ (2 / δ) := by gcongr
    exact log_nonneg h1
  obtain ⟨t, ht1, rfl⟩ : ∃ t : ℝ, 1 ≤ t ∧ x = x0 * t :=
    ⟨x / x0, by rw [le_div_iff₀ hx00]; linarith, by field_simp⟩
  have ht0 : 0 < t := by linarith
  have htδ : 1 ≤ t ^ δ := one_le_rpow ht1 hδ.le
  have hxδ : (x0 * t) ^ δ = Aδ * T * (log T) ^ 2 * t ^ δ := by
    rw [mul_rpow hx00.le ht0.le, hx0δ]
  rw [hxδ]
  have hsq := log_mul_sq_le hx00 ht0
  have hlt := log_sq_le_rpow ht1 hδ
  have hlx0sq : (log x0) ^ 2 ≤ 36 * L ^ 2 * (log T) ^ 2 / δ ^ 2 := by
    have := pow_le_pow_left₀ hlx0nn hlx0 2
    have e : (6 / δ * (L * log T)) ^ 2 = 36 * L ^ 2 * (log T) ^ 2 / δ ^ 2 := by
      field_simp; ring
    linarith
  -- the two halves
  have hCT : 0 < C * T := by positivity
  have hTl : 0 ≤ T * (log T) ^ 2 := by positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hfirst : C * T * (2 * (log x0) ^ 2) ≤ Aδ * T * (log T) ^ 2 * t ^ δ / 2 := by
    have a : C * T * (2 * (log x0) ^ 2)
        ≤ C * T * (2 * (36 * L ^ 2 * (log T) ^ 2 / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCT.le
    have b : C * T * (2 * (36 * L ^ 2 * (log T) ^ 2 / δ ^ 2))
        = (144 * C * L ^ 2 / δ ^ 2) * (T * (log T) ^ 2) / 2 := by ring
    have c : (144 * C * L ^ 2 / δ ^ 2) * (T * (log T) ^ 2) ≤ Aδ * (T * (log T) ^ 2) :=
      mul_le_mul_of_nonneg_right hAδ hTl
    have d : Aδ * (T * (log T) ^ 2) ≤ Aδ * (T * (log T) ^ 2) * t ^ δ :=
      le_mul_of_one_le_right (by positivity) htδ
    have e : Aδ * (T * (log T) ^ 2) * t ^ δ = Aδ * T * (log T) ^ 2 * t ^ δ := by ring
    linarith
  have hsecond : C * T * (2 * (log t) ^ 2) ≤ Aδ * T * (log T) ^ 2 * t ^ δ / 2 := by
    have a : C * T * (2 * (log t) ^ 2) ≤ C * T * (2 * (4 * t ^ δ / δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCT.le
    have hL2 : 16 * C / δ ^ 2 ≤ 144 * C * L ^ 2 / δ ^ 2 := by
      apply div_le_div_of_nonneg_right _ hδ2.le
      have hL2' : (16 : ℝ) ≤ 144 * L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hL2' hC.le]
    have hlt2 : 1 ≤ (log T) ^ 2 := by nlinarith
    have hA16 : 16 * C / δ ^ 2 ≤ Aδ * (log T) ^ 2 :=
      le_trans (le_trans hL2 hAδ) (le_mul_of_one_le_right hAδ0 hlt2)
    have hTt : 0 ≤ T * t ^ δ := by positivity
    have c : 16 * C / δ ^ 2 * (T * t ^ δ) ≤ Aδ * (log T) ^ 2 * (T * t ^ δ) :=
      mul_le_mul_of_nonneg_right hA16 hTt
    have b : C * T * (2 * (4 * t ^ δ / δ ^ 2)) = 16 * C / δ ^ 2 * (T * t ^ δ) / 2 := by ring
    have e : Aδ * (log T) ^ 2 * (T * t ^ δ) = Aδ * T * (log T) ^ 2 * t ^ δ := by ring
    linarith
  have hmain : C * T * (log (x0 * t)) ^ 2
      ≤ C * T * (2 * (log x0) ^ 2) + C * T * (2 * (log t) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq hCT.le
    linarith
  linarith

/-! ## Lemma 43.10: counting ramified primes -/

/-- If every element of `S` has norm at least `2`, then `|S| log 2 ≤ ∑ log N`. -/
theorem card_mul_log_two_le {ι : Type*} (S : Finset ι) (N : ι → ℝ)
    (hN : ∀ i ∈ S, 2 ≤ N i) : (S.card : ℝ) * log 2 ≤ ∑ i ∈ S, log (N i) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => log_le_log (by norm_num) (hN i hi)

/-! ## Theorem 43.11: the counting step -/

/-- The counting step of Theorem 43.11. The hypotheses `hK` and `h1` are the two inequalities
of Theorem 43.8 (Frei, Sofos and Widmer) for `K/K` and for the class `{1}` of `L/K`; `hR` is
Lemma 43.10; `hn` is Minkowski's bound; `hx` is Lemma 43.9 with `C = 192 c₁/δ`. Here
`ℓ = log x`, `logM = log M` and `logΔ = log Δ_K`. -/
theorem nonsplit_count {δ c₁ x m logM logΔ nK πK π1 R Li : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 1 ≤ c₁) (hm : 2 ≤ m) (hx1 : exp 1 ≤ x)
    (hM : 1 ≤ logM) (hΔ : logΔ ≤ logM) (hn : nK ≤ 3 * logM)
    (hLi : 2 * x / (3 * log x) ≤ Li)
    (hK : Li - c₁ * x ^ (1 - δ) * (logΔ / δ + nK * log x) ≤ πK)
    (h1 : π1 ≤ Li / m + c₁ * x ^ (1 - δ) * (logM / δ + nK * log x))
    (hR : R ≤ 3 * logM)
    (hx : 192 * c₁ / δ * logM * (log x) ^ 2 ≤ x ^ δ) :
    x / (4 * log x) ≤ πK - π1 - R := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hx1
  have hℓ : 1 ≤ log x := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hx1
  have hℓ0 : 0 < log x := by linarith
  set ℓ := log x with hℓdef
  set y := x ^ (1 - δ) with hydef
  set z := x ^ δ with hzdef
  have hy0 : 0 < y := rpow_pos_of_pos hx0 _
  have hyz : y * z = x := by
    rw [hydef, hzdef, ← rpow_add hx0]; simp
  have hz_le : z ≤ x := by
    have hx1' : 1 ≤ x := le_trans (by linarith [add_one_le_exp (1:ℝ)]) hx1
    calc z = x ^ δ := rfl
      _ ≤ x ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hx1' hδ1
      _ = x := rpow_one x
  have hinvδ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  -- the error terms
  have hbr1 : logΔ / δ + nK * ℓ ≤ 4 / δ * logM * ℓ := by
    have a : logΔ / δ ≤ logM / δ * ℓ := by
      have : logΔ / δ ≤ logM / δ := div_le_div_of_nonneg_right hΔ hδ.le
      have : logM / δ ≤ logM / δ * ℓ := le_mul_of_one_le_right (by positivity) hℓ
      linarith
    have b : nK * ℓ ≤ 3 / δ * logM * ℓ := by
      have : nK ≤ 3 / δ * logM := by
        have : 3 * logM ≤ 3 / δ * logM := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [le_div_iff₀ hδ]; linarith
        linarith
      exact mul_le_mul_of_nonneg_right this hℓ0.le
    have e : logM / δ * ℓ + 3 / δ * logM * ℓ = 4 / δ * logM * ℓ := by ring
    linarith
  have hbr2 : logM / δ + nK * ℓ ≤ 4 / δ * logM * ℓ := by
    have := hbr1; have : logM / δ + nK * ℓ ≤ logM / δ * ℓ + 3 / δ * logM * ℓ := by
      have a : logM / δ ≤ logM / δ * ℓ := le_mul_of_one_le_right (by positivity) hℓ
      have b : nK * ℓ ≤ 3 / δ * logM * ℓ := by
        have : nK ≤ 3 / δ * logM := by
          have : 3 * logM ≤ 3 / δ * logM := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [le_div_iff₀ hδ]; linarith
          linarith
        exact mul_le_mul_of_nonneg_right this hℓ0.le
      linarith
    have e : logM / δ * ℓ + 3 / δ * logM * ℓ = 4 / δ * logM * ℓ := by ring
    linarith
  have hE : 8 * c₁ / δ * logM * ℓ * y ≤ x / (24 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    have : 192 * c₁ / δ * logM * ℓ ^ 2 * y ≤ z * y :=
      mul_le_mul_of_nonneg_right hx hy0.le
    calc 8 * c₁ / δ * logM * ℓ * y * (24 * ℓ) = 192 * c₁ / δ * logM * ℓ ^ 2 * y := by ring
      _ ≤ z * y := this
      _ = x := by rw [mul_comm]; exact hyz
  have hRM : 3 * logM ≤ x / (24 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    have h192 : 192 * logM * ℓ ^ 2 ≤ z := by
      have : 192 * logM * ℓ ^ 2 ≤ 192 * c₁ / δ * logM * ℓ ^ 2 := by
        have hc' : 1 ≤ c₁ / δ := by
          rw [le_div_iff₀ hδ]; linarith
        have : 192 ≤ 192 * c₁ / δ := by
          have : 192 * c₁ / δ = 192 * (c₁ / δ) := by ring
          rw [this]; linarith
        have hp : 0 ≤ logM * ℓ ^ 2 := by positivity
        nlinarith
      linarith
    nlinarith
  have hmain : 2 * x / (3 * ℓ) / 2 ≤ (1 - 1 / m) * Li := by
    have hm' : 1 / 2 ≤ 1 - 1 / m := by
      have : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
      linarith
    have hLi0 : 0 ≤ Li := le_trans (by positivity) hLi
    nlinarith
  have hsum : πK - π1 - R ≥ (1 - 1 / m) * Li - 8 * c₁ / δ * logM * ℓ * y - 3 * logM := by
    have e1 : c₁ * y * (logΔ / δ + nK * ℓ) ≤ c₁ * y * (4 / δ * logM * ℓ) :=
      mul_le_mul_of_nonneg_left hbr1 (by positivity)
    have e2 : c₁ * y * (logM / δ + nK * ℓ) ≤ c₁ * y * (4 / δ * logM * ℓ) :=
      mul_le_mul_of_nonneg_left hbr2 (by positivity)
    have e3 : Li / m = 1 / m * Li := by ring
    have e4 : c₁ * y * (4 / δ * logM * ℓ) + c₁ * y * (4 / δ * logM * ℓ)
        = 8 * c₁ / δ * logM * ℓ * y := by ring
    linarith
  have e : 2 * x / (3 * ℓ) / 2 = x / (3 * ℓ) := by field_simp
  have e' : x / (3 * ℓ) - x / (24 * ℓ) - x / (24 * ℓ) = x / (4 * ℓ) := by
    field_simp; ring
  linarith

/-! ## Corollary 43.14: the counting step -/

/-- The counting step of Corollary 43.14. `hC` is Theorem 43.8 for the class `{σ_c}` of the ray
class field (with `|C|/|G| = 1/h` and `log Δ_L ≤ h log Q`); `hx` is Lemma 43.9 with
`C = 192 c₁/δ` and `T = h log Q`. More than `√x` of the counted primes avoid the at most
`2 log Q` primes dividing the modulus. -/
theorem rayclass_count {δ c₁ x h logQ nK πC Li : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hc : 1 ≤ c₁) (hh : 1 ≤ h) (hx1 : exp 1 ≤ x)
    (hQ : 1 ≤ logQ) (hn : nK ≤ 3 * logQ)
    (hLi : x / (2 * log x) ≤ Li)
    (hC : Li / h - c₁ * x ^ (1 - δ) * (logQ / δ + nK * log x) ≤ πC)
    (hx : 192 * c₁ / δ * (h * logQ) * (log x) ^ 2 ≤ x ^ δ) :
    x / (4 * h * log x) ≤ πC ∧ √x + 2 * logQ < πC := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hx1
  have hx1' : 1 ≤ x := le_trans (by linarith [add_one_le_exp (1:ℝ)]) hx1
  have hℓ : 1 ≤ log x := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hx1
  have hℓ0 : 0 < log x := by linarith
  set ℓ := log x with hℓdef
  set y := x ^ (1 - δ) with hydef
  set z := x ^ δ with hzdef
  have hy0 : 0 < y := rpow_pos_of_pos hx0 _
  have hyz : y * z = x := by
    rw [hydef, hzdef, ← rpow_add hx0]; simp
  have hysqrt : √x ≤ y := by
    rw [sqrt_eq_rpow, hydef]
    exact rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hh0 : 0 < h := by linarith
  have hbr : logQ / δ + nK * ℓ ≤ 4 / δ * logQ * ℓ := by
    have a : logQ / δ ≤ logQ / δ * ℓ := le_mul_of_one_le_right (by positivity) hℓ
    have b : nK * ℓ ≤ 3 / δ * logQ * ℓ := by
      have : nK ≤ 3 / δ * logQ := by
        have : 3 * logQ ≤ 3 / δ * logQ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [le_div_iff₀ hδ]; linarith
        linarith
      exact mul_le_mul_of_nonneg_right this hℓ0.le
    have e : logQ / δ * ℓ + 3 / δ * logQ * ℓ = 4 / δ * logQ * ℓ := by ring
    linarith
  have hE : 4 * c₁ / δ * logQ * ℓ * y ≤ x / (4 * h * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    have : 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y ≤ z * y :=
      mul_le_mul_of_nonneg_right hx hy0.le
    have hp : 0 ≤ 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y := by positivity
    calc 4 * c₁ / δ * logQ * ℓ * y * (4 * h * ℓ)
        = 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y / 12 := by ring
      _ ≤ 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y := by linarith
      _ ≤ z * y := this
      _ = x := by rw [mul_comm]; exact hyz
  have hmain : x / (2 * h * ℓ) ≤ Li / h := by
    rw [div_le_div_iff₀ (by positivity) hh0]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * ℓ)).mp hLi
    nlinarith
  have hlow : x / (2 * h * ℓ) - 4 * c₁ / δ * logQ * ℓ * y ≤ πC := by
    have e1 : c₁ * y * (logQ / δ + nK * ℓ) ≤ c₁ * y * (4 / δ * logQ * ℓ) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    have e2 : c₁ * y * (4 / δ * logQ * ℓ) = 4 * c₁ / δ * logQ * ℓ * y := by ring
    linarith
  have hhalf : x / (2 * h * ℓ) - x / (4 * h * ℓ) = x / (4 * h * ℓ) := by
    field_simp; ring
  have hfirst : x / (4 * h * ℓ) ≤ πC := by linarith
  refine ⟨hfirst, ?_⟩
  -- `x/(4hℓ) ≥ 48 c₁/δ · x^{1-δ} log Q · ℓ ≥ 4 √x log Q`
  have hbig : 4 * √x * logQ ≤ x / (4 * h * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    have hcd : 1 ≤ c₁ / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1 : 4 * √x * logQ * (4 * h * ℓ) ≤ 16 * y * logQ * h * ℓ ^ 2 := by
      have hs : 0 ≤ √x := sqrt_nonneg x
      have hℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
      have : 4 * √x * logQ * (4 * h * ℓ) = 16 * √x * logQ * h * ℓ := by ring
      rw [this]
      have a : 16 * √x * logQ * h * ℓ ≤ 16 * y * logQ * h * ℓ := by
        have : 0 ≤ 16 * logQ * h * ℓ := by positivity
        nlinarith
      have b : 16 * y * logQ * h * ℓ ≤ 16 * y * logQ * h * ℓ ^ 2 := by
        have : 0 ≤ 16 * y * logQ * h := by positivity
        nlinarith
      linarith
    have h2 : 16 * y * logQ * h * ℓ ^ 2 ≤ 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y := by
      have : 16 ≤ 192 * c₁ / δ := by
        have : 192 * c₁ / δ = 192 * (c₁ / δ) := by ring
        rw [this]; linarith
      have hp : 0 ≤ y * logQ * h * ℓ ^ 2 := by positivity
      nlinarith
    have h3 : 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y ≤ x := by
      calc 192 * c₁ / δ * (h * logQ) * ℓ ^ 2 * y ≤ z * y :=
            mul_le_mul_of_nonneg_right hx hy0.le
        _ = x := by rw [mul_comm]; exact hyz
    linarith
  have hs1 : 1 ≤ √x := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hx1'
  nlinarith

/-! ## Corollary 43.7: matrix counts in `GL₂(𝔽_p)` -/

/-- A trace class of `GL₂(𝔽_p)` has at most `p³` elements: a matrix with given trace is
determined by three of its entries. -/
theorem card_trace_le (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    (univ.filter (fun M : GL (Fin 2) (ZMod p) =>
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod p)) = a)).card ≤ p ^ 3 := by
  classical
  let f : GL (Fin 2) (ZMod p) → ZMod p × ZMod p × ZMod p := fun M =>
    ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0, (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1,
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0)
  have hinj : Set.InjOn f (univ.filter (fun M : GL (Fin 2) (ZMod p) =>
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod p)) = a) : Set (GL (Fin 2) (ZMod p))) := by
    intro M hM N hN hMN
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM hN
    simp only [f, Prod.mk.injEq] at hMN
    obtain ⟨h00, h01, h10⟩ := hMN
    have h11 : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
        = (N : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
      rw [Matrix.trace_fin_two] at hM hN
      have : (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = a - (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 := by
        rw [← hM]; ring
      have h' : (N : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = a - (N : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 := by
        rw [← hN]; ring
      rw [this, h', h00]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  have := card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_prod, ZMod.card, pow_succ, pow_two, mul_assoc] using this

/-- `|GL₂(𝔽_p)| = (p² - 1)(p² - p)`. -/
theorem card_GL2 (p : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  simp

/-- For `p ≥ 3` a trace class `C` of `GL₂(𝔽_p)` has `|C| / |GL₂(𝔽_p)| ≤ 2/p`, in the form
`p |C| ≤ 2 |GL₂(𝔽_p)|`. -/
theorem trace_ratio_le (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ZMod p) :
    p * (univ.filter (fun M : GL (Fin 2) (ZMod p) =>
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod p)) = a)).card
      ≤ 2 * Nat.card (GL (Fin 2) (ZMod p)) := by
  rw [card_GL2]
  have hc := card_trace_le p a
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : p ≤ p ^ 2 := by nlinarith
  have key : p ^ 4 ≤ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    zify [h1, h2]
    have : (3 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  calc p * (univ.filter _).card ≤ p * p ^ 3 := Nat.mul_le_mul_left _ hc
    _ = p ^ 4 := by ring
    _ ≤ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) := key

end ReadableRH.NumberFields
