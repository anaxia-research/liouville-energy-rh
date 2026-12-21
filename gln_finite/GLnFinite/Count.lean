/-
  The counting step of every zero computation in the paper (Propositions on zeros in ball
  arithmetic, Theorem "Higher heights in degrees three to six").

  Below height `T`: `found` are the multiplicities of the `n` zeros located on the line by sign
  changes (each of odd order, so at least `1`); `others` is the total multiplicity of all other
  zeros with `0 < γ ≤ T`, on the line or off it; `r0` is the order at the centre and `r ≤ r0` a
  known lower bound for it.  The argument principle gives the total `2 (Σ found + others) + r0`,
  and the computation shows that it equals `2 n + r`.  Then every found zero is simple, there are
  no other zeros, and the central order is exactly `r`.
-/
namespace GLnFinite.Count

def total (found : List Nat) (others r0 : Nat) : Nat := 2 * (found.sum + others) + r0

theorem length_le_sum (found : List Nat) (h : ∀ m ∈ found, 1 ≤ m) : found.length ≤ found.sum := by
  induction found with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx := h x (by simp)
    have ht := ih (fun m hm => h m (by simp [hm]))
    omega

theorem all_one_of_sum_eq_length (found : List Nat) (h : ∀ m ∈ found, 1 ≤ m)
    (hs : found.sum = found.length) : ∀ m ∈ found, m = 1 := by
  induction found with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.sum_cons] at hs
    have hx := h x (by simp)
    have ht := length_le_sum t (fun m hm => h m (by simp [hm]))
    have hx1 : x = 1 := by omega
    have ht' : t.sum = t.length := by omega
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hx1
    · exact ih (fun m hm => h m (by simp [hm])) ht' m hm

theorem count_closes (found : List Nat) (others r0 r : Nat)
    (hodd : ∀ m ∈ found, 1 ≤ m) (hr : r ≤ r0)
    (hcount : total found others r0 = 2 * found.length + r) :
    others = 0 ∧ r0 = r ∧ ∀ m ∈ found, m = 1 := by
  unfold total at hcount
  have hl := length_le_sum found hodd
  have h1 : others = 0 := by omega
  have h2 : r0 = r := by omega
  have h3 : found.sum = found.length := by omega
  exact ⟨h1, h2, all_one_of_sum_eq_length found hodd h3⟩

end GLnFinite.Count
