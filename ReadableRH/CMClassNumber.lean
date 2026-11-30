/-
CM fields of class number one: the finite steps.

* The searches for normal CM fields of relative class number one use the
  discriminant bound `|disc L| ≤ B(d)`, obtained from the root-discriminant bound
  `ρ(L) ≤ α(d)` via `|disc L| = ρ(L)^d`.  For each degree `d` in the table we check
  whether `α(d)^d ≤ B(d)`.  It holds for nine degrees and fails for `d = 56` and
  `d = 88`, where `α(d)^d` exceeds the stated `B(d)`.
* The table of counts: the column sums are 227 and 368.
* The symmetric group on three letters has trivial centre, so no element of order
  two is central; this is why the Hilbert class field of `ℚ(√-23)`, with Galois
  group `S₃` over `ℚ`, is not a CM field.
-/
import Mathlib

namespace ReadableRH.CMClassNumber

/-! ### Root-discriminant bounds against the discriminant bounds -/

theorem disc_bound_16 : ((32470 : ℚ) / 100) ^ 16 ≤ 10 ^ 41 := by norm_num
theorem disc_bound_24 : ((16210 : ℚ) / 100) ^ 24 ≤ 10 ^ 54 := by norm_num
theorem disc_bound_32 : ((10930 : ℚ) / 100) ^ 32 ≤ 10 ^ 66 := by norm_num
theorem disc_bound_40 : ((8736 : ℚ) / 100) ^ 40 ≤ 10 ^ 78 := by norm_num
theorem disc_bound_48 : ((7508 : ℚ) / 100) ^ 48 ≤ 10 ^ 91 := by norm_num
theorem disc_bound_64 : ((6190 : ℚ) / 100) ^ 64 ≤ 10 ^ 115 := by norm_num
theorem disc_bound_72 : ((6019 : ℚ) / 100) ^ 72 ≤ 10 ^ 129 := by norm_num
theorem disc_bound_80 : ((5498 : ℚ) / 100) ^ 80 ≤ 10 ^ 140 := by norm_num
theorem disc_bound_96 : ((5071 : ℚ) / 100) ^ 96 ≤ 10 ^ 164 := by norm_num

/-- For `d = 56` the stated bound `10^103` is smaller than `α(56)^56`. -/
theorem disc_bound_56_short : (10 : ℚ) ^ 103 < ((6984 : ℚ) / 100) ^ 56 := by norm_num

/-- For `d = 88` the stated bound `10^152` is smaller than `α(88)^88`. -/
theorem disc_bound_88_short : (10 : ℚ) ^ 152 < ((5461 : ℚ) / 100) ^ 88 := by norm_num

/-- The bounds that do cover `α(d)^d` in these two degrees. -/
theorem disc_bound_56_fixed : ((6984 : ℚ) / 100) ^ 56 ≤ 10 ^ 104 := by norm_num
theorem disc_bound_88_fixed : ((5461 : ℚ) / 100) ^ 88 ≤ 10 ^ 153 := by norm_num

/-! ### The table of counts -/

/-- Class number one, by degree 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 32, 36, 40, 48. -/
def hOne : List ℕ := [9, 54, 17, 54, 3, 35, 2, 24, 3, 5, 12, 4, 3, 1, 1]
/-- Relative class number one, by the same degrees. -/
def hMinusOne : List ℕ := [9, 154, 26, 62, 3, 56, 2, 26, 3, 6, 12, 4, 3, 1, 1]
def hOneAb : List ℕ := [9, 54, 17, 37, 3, 26, 2, 12, 3, 4, 5, 0, 0, 0, 0]
def hMinusOneAb : List ℕ := [9, 154, 26, 43, 3, 40, 2, 13, 3, 4, 5, 0, 0, 0, 0]
def hOneNonab : List ℕ := [0, 0, 0, 17, 0, 9, 0, 12, 0, 1, 7, 4, 3, 1, 1]
def hMinusOneNonab : List ℕ := [0, 0, 0, 19, 0, 16, 0, 13, 0, 2, 7, 4, 3, 1, 1]

theorem sum_hOne : hOne.sum = 227 := by decide
theorem sum_hMinusOne : hMinusOne.sum = 368 := by decide
theorem sum_hOneAb : hOneAb.sum = 172 := by decide
theorem sum_hMinusOneAb : hMinusOneAb.sum = 302 := by decide
theorem sum_hOneNonab : hOneNonab.sum = 55 := by decide
theorem sum_hMinusOneNonab : hMinusOneNonab.sum = 66 := by decide

/-- Each row splits into its abelian and non-abelian parts. -/
theorem split_hOne : List.zipWith (· + ·) hOneAb hOneNonab = hOne := by decide
theorem split_hMinusOne :
    List.zipWith (· + ·) hMinusOneAb hMinusOneNonab = hMinusOne := by decide

/-! ### No central involution in `S₃` -/

/-- Every permutation of three letters that commutes with all others is the identity. -/
theorem perm3_center_trivial (g : Equiv.Perm (Fin 3)) (hg : ∀ h : Equiv.Perm (Fin 3), g * h = h * g) :
    g = 1 := by
  revert hg
  revert g
  decide

end ReadableRH.CMClassNumber
