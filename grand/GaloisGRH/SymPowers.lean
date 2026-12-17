import Mathlib

/-!
# Symmetric powers of every degree (Subsection 24.6)

The arithmetic steps of Proposition 24.14 and of the parameters in Table 12 of the paper
"Proof of the Grand Riemann Hypothesis". The local-global compatibility that produces the
local signs enters as a hypothesis; everything else is proved here.

* `kronM2`: the Kronecker symbol `(-2/n)` for odd `n`, which is `1` exactly when `n ≡ 1, 3 (mod 8)`.
* `archimedean_sign`: for odd `n`, `i^((n+1)(n+3)/4) = -(-2/n)`, the sign at infinity of `Sym^n`.
* `sign_odd`: the global sign `ε_n = -ε_∞(n) w(E)` equals `(-2/n) w(E)`.
* `forced_iff`: for odd `n`, `(-2/n) = -1` iff `n ≡ 5, 7 (mod 8)`; `forced_11a1` lists `5, 7, 13, 15`
  below `17`.
* `central_zero`: `Λ(1/2) = -Λ(1/2)` forces `Λ(1/2) = 0`.
* `gammaShifts`: the shifts `μ` of the gamma factors of `Sym^n`; there are `n + 1` of them, and for
  `n = 5, 6, 7, 8` they are PARI's `Vga + n/2` (Table 12).
-/

namespace GaloisGRH.SymPowers

open Complex

/-- The Kronecker symbol `(-2/n)` for odd `n`. -/
def kronM2 (n : ℕ) : ℤ := if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

private lemma exponent_eq (m : ℕ) : (2 * m + 1 + 1) * (2 * m + 1 + 3) / 4 = (m + 1) * (m + 2) := by
  have h : (2 * m + 1 + 1) * (2 * m + 1 + 3) = 4 * ((m + 1) * (m + 2)) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma I_pow_mod (e : ℕ) : I ^ e = I ^ (e % 4) := by
  conv_lhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- The sign at infinity of `Sym^n`, `n` odd: `i^((n+1)(n+3)/4) = -(-2/n)`. -/
theorem archimedean_sign (n : ℕ) (hn : n % 2 = 1) :
    I ^ ((n + 1) * (n + 3) / 4) = -((kronM2 n : ℤ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [exponent_eq, I_pow_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have key : (m + 1) * (m + 2) % 4 = ((m % 4 + 1) * (m % 4 + 2)) % 4 := by
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod m 2]
    conv_rhs => rw [Nat.mul_mod, Nat.add_mod (m % 4), Nat.add_mod (m % 4) 2]
    simp
  rw [key]
  unfold kronM2
  interval_cases h : m % 4
  · have : (2 * m + 1) % 8 = 1 := by omega
    simp [this, Complex.I_sq]
  · have : (2 * m + 1) % 8 = 3 := by omega
    simp [this, Complex.I_sq]
  · have h5 : (2 * m + 1) % 8 = 5 := by omega
    simp [h5]
  · have h7 : (2 * m + 1) % 8 = 7 := by omega
    simp [h7]

/-- The global sign of `Sym^n E`, `n` odd, `E` semistable without complex multiplication:
`ε_n = -ε_∞(n) w(E) = (-2/n) w(E)` (Proposition 24.14). -/
theorem sign_odd (n : ℕ) (hn : n % 2 = 1) (w : ℂ) :
    -(I ^ ((n + 1) * (n + 3) / 4)) * w = ((kronM2 n : ℤ) : ℂ) * w := by
  rw [archimedean_sign n hn, neg_neg]

/-- For odd `n`, the sign `(-2/n)` is `-1` exactly when `n ≡ 5, 7 (mod 8)`. -/
theorem forced_iff (n : ℕ) (hn : n % 2 = 1) : kronM2 n = -1 ↔ n % 8 = 5 ∨ n % 8 = 7 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  unfold kronM2
  rcases h8 with h1 | h1 | h1 | h1 <;> simp [h1]

/-- For `11a1` (`w = +1`), the symmetric powers below `17` with a forced central zero. -/
theorem forced_11a1 :
    (List.range 17).filter (fun n => n % 2 = 1 ∧ kronM2 n = -1) = [5, 7, 13, 15] := by
  decide

/-- The functional equation at the centre with sign `-1` forces a zero there. -/
theorem central_zero {Λ : ℂ} (h : Λ = -Λ) : Λ = 0 := by
  have : (2 : ℂ) * Λ = 0 := by linear_combination h
  simpa using this

/-- Twice the shifts `μ` of the gamma factors `Γ_ℝ(s + μ)` of `Sym^n` (analytic normalization):
`k, k + 2` for `k ≡ n (mod 2)`, `1 ≤ k ≤ n`, and `2 ((n/2) mod 2)` when `n` is even. -/
def gammaShifts2 (n : ℕ) : List ℤ :=
  (List.range ((n + 1) / 2)).flatMap (fun (j : ℕ) => [(n : ℤ) - 2 * (j : ℤ), (n : ℤ) - 2 * (j : ℤ) + 2]) ++
    (if n % 2 = 0 then [2 * ((n / 2 % 2 : ℕ) : ℤ)] else [])

/-- The shifts `μ` themselves. -/
def gammaShifts (n : ℕ) : List ℚ := List.map (fun (a : ℤ) => ((a : ℚ) / 2)) (gammaShifts2 n)

/-- There are `n + 1` gamma factors: `L(s, Sym^n E)` has degree `n + 1`. -/
theorem gammaShifts_length (n : ℕ) : (gammaShifts n).length = n + 1 := by
  unfold gammaShifts gammaShifts2
  rw [List.length_map, List.length_append, List.length_flatMap]
  have h2 : (List.map (fun (j : ℕ) => ([(n : ℤ) - 2 * (j : ℤ), (n : ℤ) - 2 * (j : ℤ) + 2] : List ℤ).length)
      (List.range ((n + 1) / 2))) = List.replicate ((n + 1) / 2) 2 := by
    simp [List.map_const', List.length_range]
  rw [h2, List.sum_replicate, smul_eq_mul]
  split_ifs with h <;> simp <;> omega

/-- PARI's parameters `Vga` of `lfunsympow(11a1, n)`, shifted by `(n + 1 - 1)/2 = n/2`, are the
shifts `μ` of Table 12, for `n = 5, 6, 7, 8` (stated for `2μ = 2 Vga + n`). -/
theorem shifts_match_pari :
    (gammaShifts2 5).Perm (([-2, -1, -1, 0, 0, 1] : List ℤ).map (2 * · + 5)) ∧
    (gammaShifts2 6).Perm (([-2, -2, -1, -1, 0, 0, 1] : List ℤ).map (2 * · + 6)) ∧
    (gammaShifts2 7).Perm (([-3, -2, -2, -1, -1, 0, 0, 1] : List ℤ).map (2 * · + 7)) ∧
    (gammaShifts2 8).Perm (([-4, -3, -2, -2, -1, -1, 0, 0, 1] : List ℤ).map (2 * · + 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end GaloisGRH.SymPowers
