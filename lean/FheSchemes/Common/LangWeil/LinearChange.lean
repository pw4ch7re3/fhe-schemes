/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Linear changes of coordinates in `K[X₁,…,Xₙ]`

[CM06] and [Sch74] repeatedly apply `K`-linear changes of variables `f ↦ f(A·X)` (to make
a polynomial monic in a variable, or to make a projection injective on a finite set). This
module provides them:

* `linSubst A f = f(A·X)`, with `eval x (linSubst A f) = eval (A·x) f`;
* homogeneity and total degree are preserved (`IsHomogeneous.linSubst`,
  `totalDegree_linSubst_le`, and equality for invertible `A`);
* `linSubst A ∘ linSubst B = linSubst (B·A)`, so invertible `A` give algebra automorphisms.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The linear form `Σ_j A i j · X_j` (the `i`-th coordinate of `A·X`). -/
noncomputable def linForm (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ j, C (A i j) * X j

/-- The substitution `f ↦ f(A·X)`. -/
noncomputable def linSubst (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  bind₁ (linForm A)

lemma eval_linForm (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i : Fin n) :
    eval x (linForm A i) = (A.mulVec x) i := by
  simp [linForm, Matrix.mulVec, dotProduct]

theorem eval_linSubst (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (f : MvPolynomial (Fin n) K) : eval x (linSubst A f) = eval (A.mulVec x) f := by
  have h := aeval_bind₁ (R := K) x (linForm A) f
  have e : (fun i ↦ aeval x (linForm A i)) = A.mulVec x := by
    funext i; exact (eval_linForm A x i)
  rw [e] at h
  simpa [coe_aeval_eq_eval, linSubst] using h

lemma isHomogeneous_linForm (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (linForm A i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _

theorem IsHomogeneous.linSubst {F : MvPolynomial (Fin n) K} {d : ℕ} (hF : F.IsHomogeneous d)
    (A : Matrix (Fin n) (Fin n) K) : (linSubst A F).IsHomogeneous d := by
  have := hF.eval₂ (algebraMap K (MvPolynomial (Fin n) K)) (linForm A)
    (fun r ↦ isHomogeneous_C _ r) (isHomogeneous_linForm A)
  rwa [one_mul] at this

theorem totalDegree_linSubst_le (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    (linSubst A f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  exact (IsHomogeneous.linSubst (homogeneousComponent_isHomogeneous d f) A).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))

theorem linSubst_linSubst (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    linSubst A (linSubst B f) = linSubst (B * A) f := by
  rw [linSubst, linSubst, linSubst, bind₁_bind₁]
  congr 2
  funext i
  simp only [linForm, map_sum, map_mul, bind₁_C_right, bind₁_X_right, Finset.mul_sum,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem linSubst_one (f : MvPolynomial (Fin n) K) : linSubst 1 f = f := by
  have : linForm (1 : Matrix (Fin n) (Fin n) K) = X := by
    funext i; simp [linForm, Matrix.one_apply]
  rw [linSubst, this, bind₁_X_left]; rfl

/-- For invertible `A`, `linSubst A` is undone by `linSubst A⁻¹`. -/
theorem linSubst_inv_linSubst {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det)
    (f : MvPolynomial (Fin n) K) : linSubst A⁻¹ (linSubst A f) = f := by
  rw [linSubst_linSubst, Matrix.mul_nonsing_inv _ hA, linSubst_one]

theorem totalDegree_linSubst {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det)
    (f : MvPolynomial (Fin n) K) : (linSubst A f).totalDegree = f.totalDegree :=
  le_antisymm (totalDegree_linSubst_le A f) (by
    conv_lhs => rw [← linSubst_inv_linSubst hA f]
    exact totalDegree_linSubst_le _ _)

end FheSchemes.LangWeil
