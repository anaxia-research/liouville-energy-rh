/-
The discriminant `-23`: finite facts behind Remark 45.20 (the Frobenius thread and Bhattacharjee's shuttle),
Proposition 45.21 (no real zero) and Subsection 45.10 (the dihedral window bound at `-23`, Proposition 45.23) of the
paper.

* `disc_m23`, `class_number_three`: `x³ - x - 1` has discriminant `-23`, and the reduced forms of discriminant `-23`
  are `x² + xy + 6y²` and `2x² ± xy + 3y²`, so `h(ℚ(√-23)) = 3`.
* `splitting_dictionary`, `ramified_23`: for every prime `p < 150`, `p ≠ 23`, the cubic has `0`, `1` or `3` roots
  modulo `p`, and three exactly when `p` is represented by `x² + xy + 6y²`; `23` is ramified.
* `nroots_small`, `bp_small`, `eta_first`: `b_p = #roots - 1` for `p ≤ 13` matches the first coefficients of
  `η(z) η(23z) = q ∏ (1 - qⁿ)(1 - q²³ⁿ)`, and `x³ - x - 1` splits completely modulo `59`.
* `sturm_bound`: `[SL₂(ℤ) : Γ₀(23)]/12 = 24/12 = 2`, so two coefficients decide a form of weight one on `Γ₀(23)`.
* `rankin_selberg`, `rho_c_not_scalar`: `ρ ⊗ ρ̄ = 1 ⊕ sgn ⊕ ρ` on the characters of `S₃`, and `ρ(c)` is not scalar.

The analytic statements (`L(σ, ψ) > 0` on `(0, 1]` and the `787` zeros with `0 < Im s ≤ 500` on the critical line)
are certificates in interval arithmetic in the paper and are not formalized here.
-/
import Mathlib

namespace ReadableRH.Shuttle23

/-- The discriminant of `x³ + ax + b`. -/
def disc3 (a b : ℤ) : ℤ := -4 * a ^ 3 - 27 * b ^ 2

/-- `x³ - x - 1` has discriminant `-23`. -/
theorem disc_m23 : disc3 (-1) (-1) = -23 := by decide

/-- Reduced positive definite forms `(a, b, c)` of discriminant `b² - 4ac = -23`: `|b| ≤ a ≤ c`, and `b ≥ 0` when
`|b| = a` or `a = c`. Since `3a² ≤ 23`, `a ≤ 2`, and `|b| ≤ a ≤ 2`. -/
def reduced : List (ℤ × ℤ × ℤ) :=
  ((List.range 3).map (fun a => (a : ℤ))).flatMap fun a =>
    ((List.range 5).map (fun i => (i : ℤ) - 2)).filterMap fun b =>
      if 1 ≤ a ∧ (b * b + 23) % (4 * a) = 0 then
        let c := (b * b + 23) / (4 * a)
        if |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b) then some (a, b, c) else none
      else none

/-- The class number of `ℚ(√-23)` is `3`: `x² + xy + 6y²`, `2x² - xy + 3y²`, `2x² + xy + 3y²`. -/
theorem class_number_three : reduced = [(1, 1, 6), (2, -1, 3), (2, 1, 3)] := by decide

/-- The number of roots of `x³ - x - 1` modulo `p`. -/
def nroots (p : ℕ) : ℕ := ((List.range p).filter fun x => ((x : ℤ) ^ 3 - x - 1) % (p : ℤ) = 0).length

/-- `p` is represented by `x² + xy + 6y²` with `|x|, |y| ≤ 12`; this suffices for `p < 150`, since
`4(x² + xy + 6y²) = (2x + y)² + 23y²`. -/
def repPrincipal (p : ℕ) : Bool :=
  ((List.range 25).map (fun i => (i : ℤ) - 12)).any fun x =>
    ((List.range 25).map (fun j => (j : ℤ) - 12)).any fun y => x * x + x * y + 6 * y * y = (p : ℤ)

def primesBelow (n : ℕ) : List ℕ := (List.range n).filter Nat.Prime

/-- For every prime `p < 150`, `p ≠ 23`, `x³ - x - 1` has `0`, `1` or `3` roots modulo `p`, and three exactly when `p`
is represented by the principal form, that is, splits completely in the Hilbert class field. -/
theorem splitting_dictionary :
    (primesBelow 150).all (fun p => p == 23 ||
      ((nroots p == 0 || nroots p == 1 || nroots p == 3) && ((nroots p == 3) == repPrincipal p))) = true := by
  decide +kernel

/-- `23` is ramified: `x³ - x - 1 ≡ (x - 3)(x - 10)² (mod 23)`. -/
theorem ramified_23 :
    nroots 23 = 2 ∧ ((3 : ℤ) ^ 3 - 3 - 1) % 23 = 0 ∧ ((10 : ℤ) ^ 3 - 10 - 1) % 23 = 0 ∧
    ((3 : ℤ) + 2 * 10) % 23 = 0 := by
  decide

/-- `x³ - x - 1` splits completely modulo `59`, the first prime represented by `x² + xy + 6y²`, has one root modulo
`5, 7, 11` and none modulo `2, 3, 13`. -/
theorem nroots_small :
    nroots 59 = 3 ∧ repPrincipal 59 = true ∧ nroots 5 = 1 ∧ nroots 7 = 1 ∧ nroots 11 = 1 ∧
    nroots 2 = 0 ∧ nroots 3 = 0 ∧ nroots 13 = 0 := by
  decide

/-- `b_p = #roots - 1` for the primes `p ≤ 13`. -/
theorem bp_small :
    ([2, 3, 5, 7, 11, 13] : List ℕ).map (fun p => (nroots p : ℤ) - 1) = [-1, -1, 0, 0, 0, -1] := by
  decide

/-- Truncated products of power series, as lists of coefficients up to `q^N`. -/
def truncMul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun k => ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

def oneMinusQPow (N m : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun k => if k = 0 then 1 else if k = m then -1 else 0

/-- `q ∏_{n ≥ 1} (1 - qⁿ)(1 - q²³ⁿ)` up to `q^N`. -/
def etaProd (N : ℕ) : List ℤ :=
  let base : List ℤ := (List.range (N + 1)).map fun k => if k = 1 then 1 else 0
  let f1 := (List.range N).foldl (fun acc n => truncMul N acc (oneMinusQPow N (n + 1))) base
  (List.range (N / 23 + 1)).foldl
    (fun acc n => if n = 0 then acc else truncMul N acc (oneMinusQPow N (23 * n))) f1

/-- The first coefficients of `η(z) η(23z)`: `b₁, …, b₁₃ = 1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1`, in agreement
with `b_p` above, with `b₄ = 0` (no root modulo `2`, so `b_{2^j} = 1, -1, 0` by `j mod 3`) and with
`b₆ = b₂ b₃ = 1`. -/
theorem eta_first : (etaProd 13).drop 1 = [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1] := by
  decide +kernel

/-- Sturm's bound for weight one on `Γ₀(23)`: `[SL₂(ℤ) : Γ₀(23)] = 23 + 1 = 24` and `1 · 24/12 = 2`. -/
theorem sturm_bound : (23 + 1) * 1 / 12 = 2 := by decide

/-- Characters of `S₃` on the classes (identity, transpositions, three-cycles). -/
def chiTriv : ℤ × ℤ × ℤ := (1, 1, 1)
def chiSgn : ℤ × ℤ × ℤ := (1, -1, 1)
def chiRho : ℤ × ℤ × ℤ := (2, 0, -1)
def mulC (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)
def addC (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Proposition 45.23(ii): `ρ ⊗ ρ̄ = 1 ⊕ sgn ⊕ ρ` on characters (`ρ` is real), so the Rankin--Selberg square of
`θ_ψ = η(z)η(23z)` has, away from `23`, the Euler factors of `ζ(s) L(s, χ₋₂₃) L(s, ψ)`. -/
theorem rankin_selberg : mulC chiRho chiRho = addC chiTriv (addC chiSgn chiRho) := by decide

/-- `ρ(c)` is not scalar: `χ_ρ(c) = 0` while a scalar `±1` would give `±2`. -/
theorem rho_c_not_scalar : chiRho.2.1 ≠ chiRho.1 ∧ chiRho.2.1 ≠ -chiRho.1 := by decide

end ReadableRH.Shuttle23
