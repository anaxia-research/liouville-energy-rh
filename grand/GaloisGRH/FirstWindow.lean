import Mathlib

/-!
# The first window for newforms of every character: the parity step

Proposition 44.25 of the paper covers every holomorphic newform, of any
character. A newform of weight `k` with character `χ` has `χ(-1) = (-1)^k`, so
an odd weight needs an odd character. Every Dirichlet character of modulus 1 or
2 is even, so odd weights start at level 3.
-/

namespace GaloisGRH

/-- Every Dirichlet character modulo 1 is even. -/
theorem dirichlet_even_mod_one (χ : DirichletCharacter ℂ 1) : χ (-1) = 1 := by
  have h : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h]
  exact map_one χ

/-- Every Dirichlet character modulo 2 is even. -/
theorem dirichlet_even_mod_two (χ : DirichletCharacter ℂ 2) : χ (-1) = 1 := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [h]
  exact map_one χ

/-- An odd power of `-1` is not `1` in `ℂ`. -/
theorem neg_one_pow_odd_ne_one {k : ℕ} (hk : Odd k) : ((-1 : ℂ) ^ k) ≠ 1 := by
  rw [hk.neg_one_pow]
  norm_num

/-- So no Dirichlet character of modulus at most 2 has `χ(-1) = (-1)^k` with `k` odd. -/
theorem no_odd_weight_mod_le_two {k : ℕ} (hk : Odd k) :
    (∀ χ : DirichletCharacter ℂ 1, χ (-1) ≠ (-1 : ℂ) ^ k) ∧
    (∀ χ : DirichletCharacter ℂ 2, χ (-1) ≠ (-1 : ℂ) ^ k) := by
  refine ⟨fun χ h => ?_, fun χ h => ?_⟩
  · rw [dirichlet_even_mod_one χ] at h
    exact neg_one_pow_odd_ne_one hk h.symm
  · rw [dirichlet_even_mod_two χ] at h
    exact neg_one_pow_odd_ne_one hk h.symm

end GaloisGRH
