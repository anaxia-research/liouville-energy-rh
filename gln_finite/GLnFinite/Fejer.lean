/-
  The Fejér kernel in Chebyshev form (paper: Lemma "The Fejér kernel in Chebyshev form").

  With `a M k = M * max(1 - k/M, 0) = M - k` (natural subtraction) and
  `c M k = a M k - a M (k+2)`, the coefficients `c M k / M` are the weights of the
  symmetric-power family, and the identity `F_M = sum_k c_{M,k} U_k` says that the
  multiplicity of the weight `m` in `sum_k c_{M,k} U_k` is `a_{|m|}`.  Everything is
  scaled by `M`, so all quantities are natural numbers.
-/
namespace GLnFinite.Fejer

/-- `M * max(1 - k/M, 0)`. -/
def a (M k : Nat) : Nat := M - k

/-- `M * c_{M,k}`. -/
def c (M k : Nat) : Nat := a M k - a M (k + 2)

theorem c_of_le (M k : Nat) (h : k + 2 ≤ M) : c M k = 2 := by
  unfold c a; omega

theorem c_last (M : Nat) (h : 1 ≤ M) : c M (M - 1) = 1 := by
  unfold c a; omega

theorem c_of_ge (M k : Nat) (h : M ≤ k) : c M k = 0 := by
  unfold c a; omega

theorem c_pos (M k : Nat) (h : k < M) : 0 < c M k := by
  unfold c a; omega

/-- The weight function of `U_k`: the multiplicity of `m` (as `|m|`) in
`U_k(cos θ) = sum_{l=0}^{k} e^{i(k-2l)θ}` is `1` exactly when `|m| ≤ k` and `k ≡ |m| mod 2`. -/
def u (k m : Nat) : Nat := if m ≤ k ∧ (k - m) % 2 = 0 then 1 else 0

/-- Telescoping: `sum_{i<j} c M (m+2i) + a M (m+2j) = a M m`. -/
theorem telescope (M m j : Nat) :
    (List.range j).foldr (fun i s => c M (m + 2 * i) + s) 0 + a M (m + 2 * j) = a M m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hfold : ∀ (l : List Nat) (x : Nat),
        l.foldr (fun i s => c M (m + 2 * i) + s) x
          = l.foldr (fun i s => c M (m + 2 * i) + s) 0 + x := by
      intro l x
      induction l with
      | nil => simp
      | cons y t iht => simp only [List.foldr_cons]; rw [iht]; omega
    rw [hfold]
    have hm : m + 2 * (j + 1) = m + 2 * j + 2 := by omega
    rw [hm]
    have : c M (m + 2 * j) + a M (m + 2 * j + 2) = a M (m + 2 * j) := by
      unfold c a; omega
    omega

/-- The coefficient identity: once `m + 2j ≥ M`, the sum of `c M (m+2i)`, `i < j`, is `a M m`.
This is the coefficient of `e^{imθ}` in `sum_k c_{M,k} U_k`, scaled by `M`. -/
theorem coeff_identity (M m j : Nat) (h : M ≤ m + 2 * j) :
    (List.range j).foldr (fun i s => c M (m + 2 * i) + s) 0 = a M m := by
  have := telescope M m j
  have h0 : a M (m + 2 * j) = 0 := by unfold a; omega
  omega

/-- `sum_{k<M} (M c_{M,k}) (k+1) = M^2`, i.e. `sum_k c_{M,k} (k+1) = F_M(0) = M`. -/
def massSum (M : Nat) : Nat := (List.range M).foldr (fun k s => c M k * (k + 1) + s) 0

theorem massSum_eq : ∀ M, 1 ≤ M → massSum M = M * M := by
  intro M hM
  -- c M k = 2 for k ≤ M-2, c M (M-1) = 1: sum = 2 * (1 + ... + (M-1)) + M = (M-1)M + M = M^2
  have key : ∀ n, n ≤ M - 1 →
      (List.range n).foldr (fun k s => c M k * (k + 1) + s) 0 = n * (n + 1) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      have hfold : ∀ (l : List Nat) (x : Nat),
          l.foldr (fun k s => c M k * (k + 1) + s) x
            = l.foldr (fun k s => c M k * (k + 1) + s) 0 + x := by
        intro l x
        induction l with
        | nil => simp
        | cons y t iht => simp only [List.foldr_cons]; rw [iht]; omega
      rw [hfold, ih (by omega), c_of_le M n (by omega)]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
  have hM' : M = (M - 1) + 1 := by omega
  unfold massSum
  rw [hM', List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  have hfold : ∀ (l : List Nat) (x : Nat),
      l.foldr (fun k s => c ((M - 1) + 1) k * (k + 1) + s) x
        = l.foldr (fun k s => c ((M - 1) + 1) k * (k + 1) + s) 0 + x := by
    intro l x
    induction l with
    | nil => simp
    | cons y t iht => simp only [List.foldr_cons]; rw [iht]; omega
  rw [hfold, ← hM', key (M - 1) (Nat.le_refl _), c_last M hM]
  have : M - 1 + 1 = M := by omega
  rw [this, Nat.one_mul]
  have h2 : (M - 1) * M + M = M * M := by
    cases M with
    | zero => omega
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]
  rw [this] at *
  omega

/-- A finite check of the weight form of the identity, with `U_k` as an explicit list of weights,
for `2 ≤ M ≤ 9` and every weight `|m| < 12`. -/
def weights (k : Nat) : List Int := (List.range (k + 1)).map (fun (l : Nat) => (k : Int) - 2 * (l : Int))

def mult (M : Nat) (m : Int) : Nat :=
  (List.range M).foldr (fun k s => c M k * (weights k).count m + s) 0

def weightRange : List Int := (List.range 23).map (fun (i : Nat) => (i : Int) - 11)

theorem weight_form_small :
    ∀ M ∈ List.range' 2 8, ∀ m ∈ weightRange, mult M m = a M m.natAbs := by
  decide

end GLnFinite.Fejer
