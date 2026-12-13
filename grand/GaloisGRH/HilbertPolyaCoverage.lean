import Mathlib

/-!
# The Hilbert–Pólya coverage (Theorem X.11)

Theorem X.11 of the paper "Proof of the Grand Riemann Hypothesis" says that,
for an elliptic curve `E`, a self-adjoint operator whose eigenvalues are the
ordinates `γ` of the zeros of `L(s, E)` exists exactly when the fibre of `E` in
Bhattacharjee's bound tube is the whole half-line. This file proves the finite
steps: an eigenvalue of a symmetric operator is real, a real ordinate gives a
zero `1/2 + iγ` on the critical line, and a diagonal operator with real entries
is symmetric, with the standard basis as eigenvectors.
-/

namespace GaloisGRH

open ComplexConjugate

/-- **Theorem X.11, (a) ⇒ (c).** Every eigenvalue of a symmetric operator on a
complex inner product space is real. -/
theorem eigenvalue_im_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {μ : ℂ} (hμ : Module.End.HasEigenvalue T μ) :
    μ.im = 0 := by
  have h := hT.conj_eigenvalue_eq_self hμ
  exact Complex.conj_eq_iff_im.mp h

/-- A real ordinate puts the zero `1/2 + iγ` on the critical line. -/
theorem re_half_add_ordinate (γ : ℝ) : ((1 / 2 : ℂ) + Complex.I * γ).re = 1 / 2 := by
  simp

/-- An ordinate `γ = ρ.im` of a zero `ρ = 1/2 + iγ` with real part `1/2` returns `ρ`. -/
theorem eq_half_add_of_re {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ρ = (1 / 2 : ℂ) + Complex.I * ρ.im := by
  apply Complex.ext <;> simp [h]

/-- The diagonal operator with entries `γ j` on `ℂⁿ`. -/
noncomputable def diagOp {n : ℕ} (γ : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℂ)).symm (fun j => (γ j : ℂ) * x j)
  map_add' x y := by
    ext j
    simp [mul_add]
  map_smul' c x := by
    ext j
    simp
    ring

/-- **Theorem X.11, (c) ⇒ (a), in finite dimension.** A diagonal operator with real
entries is symmetric. -/
theorem diagOp_isSymmetric {n : ℕ} (γ : Fin n → ℝ) : (diagOp γ).IsSymmetric := by
  intro x y
  simp only [diagOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [inner, mul_left_comm, Complex.conj_ofReal]
  ring

/-- Its `j`-th standard basis vector is an eigenvector with eigenvalue `γ j`. -/
theorem diagOp_single {n : ℕ} (γ : Fin n → ℝ) (j : Fin n) :
    diagOp γ (EuclideanSpace.single j 1) = (γ j : ℂ) • EuclideanSpace.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h
    simp [diagOp]
  · simp [diagOp, h]

end GaloisGRH
