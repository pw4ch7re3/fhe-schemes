/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hadamard's inequality

`|det A| ≤ ∏_i ‖A_i‖₂` for a real square matrix with rows `A_i`. Proof: write the rows in the
Gram–Schmidt orthonormal basis `e` of the rows; the coordinate matrix is triangular, so
`det_e(A) = ∏_i ⟪e_i, A_i⟫`, each factor is at most `‖A_i‖` (Cauchy–Schwarz), and the change of
orthonormal basis has determinant `±1`.

Used for the lower bound `λ_1(I) ≥ det(I)^{1/n}` on ideal lattices in `ℤ[x]/(x^n+1)`, which
replaces the arithmetic–geometric mean inequality on the algebraic norm in the proof of
[SS11, Lemma 3.2].
-/

namespace FheSchemes.Matrix

open InnerProductSpace

variable {n : ℕ}

/-- **Theorem** (Hadamard's inequality). `|det A| ≤ ∏_i √(Σ_j A_{ij}²)`. -/
theorem abs_det_le_prod_norm_rows (A : _root_.Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  set v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  set std := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet : A.det = std.toBasis.det v := by
    rw [Module.Basis.det_apply, ← _root_.Matrix.det_transpose]
    congr 1
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  set e := gramSchmidtOrthonormalBasis h v
  have hmul : std.toBasis.det v = std.toBasis.det e.toBasis * e.toBasis.det v := by
    have := AlternatingMap.eq_smul_basis_det e.toBasis std.toBasis.det
    exact congrArg (fun f => f v) this
  rw [hdet, hmul, abs_mul,
    gramSchmidtOrthonormalBasis_det, Finset.abs_prod]
  have h1 : |std.toBasis.det e.toBasis| = 1 := by
    rcases std.det_to_matrix_orthonormalBasis_real e with h | h <;> simp [h]
  rw [h1, one_mul]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  calc |⟪e i, v i⟫_ℝ| ≤ ‖e i‖ * ‖v i‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (∑ j, A i j ^ 2) := by
      rw [e.orthonormal.1 i, one_mul, EuclideanSpace.norm_eq]
      simp [v, Real.norm_eq_abs, sq_abs]

end FheSchemes.Matrix
