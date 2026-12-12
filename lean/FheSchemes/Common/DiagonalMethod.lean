/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# The diagonal method for matrix-vector products ([GV23, §4.1, Eqs. (14), (15)])

[GV23, §4.1]: "For a vector `α ∈ E^{ℓ_i}`, let `α_v` be the vector obtained by rotating the
entries of `α` by `v` positions. … it was established by Halevi and Shoup that we can rewrite
the matrix-vector product as `Mα = Σ_{v=0}^{ℓ_i−1} M_v α_v` where each `M_v` is a diagonal
matrix", and hence a one-dimensional linear transformation is `L(α) = Σ_v κ_v · ρ^v(α)`
(Eq. (15)), with `κ_v` the `v`-th generalized diagonal placed in the slots.

Slots of one hypercolumn are indexed by `ZMod ℓ`; the rotation by `v` is `ρ^v(α) i = α (i + v)`
and slot-wise products are products in `ZMod ℓ → R`. The coefficient ring `R` is any
commutative semiring (the slot algebra `E` in the paper).
-/

namespace FheSchemes

open Finset

variable {R : Type*} [CommSemiring R] {ℓ : ℕ} [NeZero ℓ]

/-- **Definition** (rotation of a hypercolumn by `v` positions, `ρ^v`). -/
def rotate (v : ZMod ℓ) (α : ZMod ℓ → R) : ZMod ℓ → R := fun i => α (i + v)

/-- **Definition** (the `v`-th generalized diagonal `κ_v i = M_{i, i+v}`). -/
def diag (M : Matrix (ZMod ℓ) (ZMod ℓ) R) (v : ZMod ℓ) : ZMod ℓ → R := fun i => M i (i + v)

/-- **Theorem** ([GV23, Eqs. (14), (15)]). `M α = Σ_v κ_v · ρ^v(α)`. -/
theorem mulVec_eq_sum_diag_mul_rotate (M : Matrix (ZMod ℓ) (ZMod ℓ) R) (α : ZMod ℓ → R) :
    M.mulVec α = ∑ v : ZMod ℓ, diag M v * rotate v α := by
  funext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, diag, rotate]
  exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun v => rfl).symm

omit [CommSemiring R] [NeZero ℓ] in
/-- Rotations compose additively, so `ρ^v = (ρ^1)^v`: one rotation key suffices in principle. -/
lemma rotate_add (v w : ZMod ℓ) (α : ZMod ℓ → R) :
    rotate v (rotate w α) = rotate (v + w) α := by
  funext i; simp only [rotate, add_assoc]

/-- Baby-step/giant-step splitting ([GV23, §4.1], citing Halevi–Shoup): with `v = g + b`,
`Σ_v κ_v ρ^v(α) = Σ_g ρ^g(Σ_b ρ^{-g}(κ_{g+b}) · ρ^b(α))`, so only the giant-step rotations act
on the result of the inner sums. Here `g` runs over any set `G` and `b` over any set `B` whose
sums `g + b` enumerate `ZMod ℓ` exactly once. -/
theorem sum_diag_bsgs (M : Matrix (ZMod ℓ) (ZMod ℓ) R) (α : ZMod ℓ → R)
    (G B : Finset (ZMod ℓ)) (hGB : ∀ v, ∃! gb : ZMod ℓ × ZMod ℓ, gb ∈ G ×ˢ B ∧ gb.1 + gb.2 = v) :
    ∑ v : ZMod ℓ, diag M v * rotate v α
      = ∑ g ∈ G, rotate g (∑ b ∈ B, rotate (-g) (diag M (g + b)) * rotate b α) := by
  funext i
  simp only [Finset.sum_apply, Pi.mul_apply, rotate, diag, add_neg_cancel_right]
  rw [← Finset.sum_product' (f := fun g b => M i (i + (g + b)) * α (i + g + b))]
  refine (Finset.sum_bij' (fun v _ => (hGB v).choose) (fun gb _ => gb.1 + gb.2) ?_ ?_ ?_ ?_ ?_)
  · intro v _; exact (hGB v).choose_spec.1.1
  · intro _ _; exact mem_univ _
  · intro v _; exact (hGB v).choose_spec.1.2
  · intro gb hgb; exact ((hGB _).choose_spec.2 gb ⟨hgb, rfl⟩).symm
  · intro v _
    obtain ⟨-, h⟩ := (hGB v).choose_spec.1
    simp only [add_assoc, h]

end FheSchemes
