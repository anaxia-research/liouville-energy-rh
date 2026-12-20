/-
  The integer bookkeeping of the certified zero tables.  For each row the paper states the
  number `n` of sign changes found on `0 < γ ≤ T`, the lower bound `r` for the central order and
  the integer `M` contained in the computed ball of the argument count; `Count.count_closes`
  turns `M = 2 n + r` into the statement that every zero below `T` is on the line and simple and
  that the central order is `r`.  These are the rows of the tables of the paper.
-/
import GLnFinite.Count

namespace GLnFinite.Tables

structure Row where
  name : String
  n : Nat
  r : Nat
  M : Nat
deriving Repr

def closes (row : Row) : Bool := row.M == 2 * row.n + row.r

/-- Table "The count of Proposition (Zeros of E₀ and of eight further curves)". -/
def ellipticRows : List Row :=
  [ ⟨"E0 (32), T = 20000.5", 56015, 0, 112030⟩,
    ⟨"14a1, T = 10000.5", 24486, 0, 48972⟩,
    ⟨"15a1, T = 10000.5", 24596, 0, 49192⟩,
    ⟨"17a1, T = 10000.5", 24795, 0, 49590⟩,
    ⟨"19a1, T = 10000.5", 24972, 0, 49944⟩,
    ⟨"43a1, T = 10000.5", 26272, 1, 52545⟩,
    ⟨"53a1, T = 10000.5", 26605, 1, 53211⟩,
    ⟨"433a1, T = 5000.5", 13871, 2, 27744⟩,
    ⟨"[1,0,0,-12,0] (4614), T = 2000.5", 5720, 0, 11440⟩ ]

/-- Table of Theorem "Higher heights in degrees three to six" (symmetric powers of 11a1). -/
def symRows : List Row :=
  [ ⟨"Sym^2 11a1, T = 700", 1776, 0, 3552⟩,
    ⟨"Sym^3 11a1, T = 150", 380, 0, 760⟩,
    ⟨"Sym^4 11a1, T = 50", 121, 0, 242⟩,
    ⟨"Sym^5 11a1, T = 20", 43, 1, 87⟩ ]

theorem elliptic_rows_close : ellipticRows.all closes = true := by decide
theorem sym_rows_close : symRows.all closes = true := by decide

/-- Total number of zeros with `|γ| ≤ T` of the eight further curves (the `342 638` of the paper). -/
theorem eight_curves_total : ((ellipticRows.drop 1).map (fun r => r.M)).sum = 342638 := by decide

end GLnFinite.Tables
