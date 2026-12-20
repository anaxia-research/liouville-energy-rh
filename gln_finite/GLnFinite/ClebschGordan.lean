/-
  The Clebsch–Gordan matrix (paper: Proposition "The Clebsch–Gordan matrix" and Corollary
  "Rankin–Selberg products of symmetric powers").

  The parameter of `Sym^a` at a place is `Sym^a` of a parameter with values in SL₂(ℂ); its
  weights (exponents of the eigenvalues `e^{iθ}`) are `a, a-2, …, -a`.  The weights of
  `Sym^a ⊗ Sym^b` are the sums of weights, and they agree as a multiset with the weights of
  `⊕_{j ≤ b} Sym^{a+b-2j}`.  We prove the degree and conductor identities in general and the
  multiset identity for every pair used in the paper (`a + b ≤ 5`) and beyond (`a + b ≤ 8`).
-/
namespace GLnFinite.ClebschGordan

def wts (a : Nat) : List Int := (List.range (a + 1)).map (fun (l : Nat) => (a : Int) - 2 * (l : Int))

def tensorWts (a b : Nat) : List Int := (wts a).flatMap (fun x => (wts b).map (fun y => x + y))

def cgWts (a b : Nat) : List Int := (List.range (b + 1)).flatMap (fun j => wts (a + b - 2 * j))

/-- Multiset equality, tested by counting every weight that can occur. -/
def sameMultiset (L M : List Int) (bound : Nat) : Bool :=
  L.length == M.length &&
  ((List.range (2 * bound + 1)).all fun (i : Nat) =>
      L.count ((i : Int) - bound) == M.count ((i : Int) - bound))

theorem cg_used : ∀ a ∈ List.range 6, ∀ b ∈ List.range 6, b ≤ a → a + b ≤ 5 →
    sameMultiset (tensorWts a b) (cgWts a b) 5 = true := by decide

theorem cg_upto8 : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, b ≤ a → a + b ≤ 8 →
    sameMultiset (tensorWts a b) (cgWts a b) 8 = true := by decide

def sumRange (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldr (fun j s => f j + s) 0

theorem sumRange_succ (n : Nat) (f : Nat → Nat) : sumRange (n + 1) f = sumRange n f + f n := by
  unfold sumRange
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  have hfold : ∀ (l : List Nat) (x : Nat),
      l.foldr (fun j s => f j + s) x = l.foldr (fun j s => f j + s) 0 + x := by
    intro l x
    induction l with
    | nil => simp
    | cons y t iht => simp only [List.foldr_cons]; rw [iht]; omega
  rw [hfold]; omega

/-- Degrees: `(a+1)(b+1) = sum_{j=0}^{b} (a+b-2j+1)` for `b ≤ a`. -/
theorem degree_identity (a b : Nat) (h : b ≤ a) :
    sumRange (b + 1) (fun j => a + b - 2 * j + 1) = (a + 1) * (b + 1) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [sumRange_succ]
    have ih' := ih (by omega)
    -- shift: the terms for b+1 are those for b plus one, with one more term
    have shift : sumRange (b + 1) (fun j => a + (b + 1) - 2 * j + 1)
        = sumRange (b + 1) (fun j => a + b - 2 * j + 1) + (b + 1) := by
      have gen : ∀ n, n ≤ b + 1 → sumRange n (fun j => a + (b + 1) - 2 * j + 1)
          = sumRange n (fun j => a + b - 2 * j + 1) + n := by
        intro n
        induction n with
        | zero => simp [sumRange]
        | succ n ihn =>
          intro hn
          rw [sumRange_succ, sumRange_succ, ihn (by omega)]
          omega
      exact gen (b + 1) (Nat.le_refl _)
    rw [shift, ih']
    have : a + (b + 1) - 2 * (b + 1) + 1 = a - b := by omega
    rw [this]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- Conductor exponents at a prime of multiplicative reduction: `Sym^n` has exponent `n`, so the
product has `sum_{j=0}^{b} (a+b-2j) = a (b+1)`, the exponent of `sp(a+1) ⊗ sp(b+1)`. -/
theorem conductor_identity (a b : Nat) (h : b ≤ a) :
    sumRange (b + 1) (fun j => a + b - 2 * j) = a * (b + 1) := by
  have hd := degree_identity a b h
  have hsplit : ∀ n, n ≤ b + 1 → sumRange n (fun j => a + b - 2 * j + 1)
      = sumRange n (fun j => a + b - 2 * j) + n := by
    intro n
    induction n with
    | zero => simp [sumRange]
    | succ n ihn => intro hn; rw [sumRange_succ, sumRange_succ, ihn (by omega)]; omega
  rw [hsplit (b + 1) (Nat.le_refl _)] at hd
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hd ⊢
  omega

end GLnFinite.ClebschGordan
