/-
  Class numbers prime to 5 (paper: Corollary "Class numbers prime to 5").

  `#Cl(K)[5]` is `1` when `5 ∤ h_K` and at least `5` otherwise (an elementary abelian 5-group).
  For any finite family of such sizes, four times the number of fields with `5 | h_K` is at most
  the sum of `#Cl(K)[5] - 1`.  So if the average of `#Cl(K)[5]` is at most `2 + δ`, the proportion
  of fields with `5 | h_K` is at most `(1 + δ)/4`.
-/
namespace GLnFinite.ClassNumber

/-- `xs` lists the sizes `#Cl(K)[5]`; each is `1` or at least `5`. -/
def Admissible (xs : List Nat) : Prop := ∀ x ∈ xs, x = 1 ∨ 5 ≤ x

def divisible (xs : List Nat) : Nat := (xs.filter (fun x => decide (5 ≤ x))).length

theorem markov (xs : List Nat) (h : Admissible xs) :
    4 * divisible xs + xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp [divisible]
  | cons x t ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    unfold divisible at ht ⊢
    simp only [List.filter_cons, List.length_cons, List.sum_cons]
    rcases hx with rfl | hx
    · simp; omega
    · simp [hx]; omega

/-- With the average at most `2 + δ`, written `xs.sum ≤ (2 + δ) * xs.length` with `δ = d / q`
cleared of denominators: `4 q * divisible ≤ (q + d) * length`. -/
theorem proportion (xs : List Nat) (h : Admissible xs) (q d : Nat)
    (havg : q * xs.sum ≤ (2 * q + d) * xs.length) :
    q * (4 * divisible xs) ≤ (q + d) * xs.length := by
  have hm := markov xs h
  have h1 : q * (4 * divisible xs) + q * xs.length ≤ q * xs.sum := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q hm
  have h2 : (2 * q + d) * xs.length = q * xs.length + (q + d) * xs.length := by
    rw [show 2 * q + d = q + (q + d) by omega, Nat.add_mul]
  rw [h2] at havg
  generalize q * (4 * divisible xs) = X at *
  generalize q * xs.length = Y at *
  generalize q * xs.sum = Z at *
  generalize (q + d) * xs.length = W at *
  omega

end GLnFinite.ClassNumber
