/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Biv
import FheSchemes.Common.LangWeil.FinSucc

/-!
# Restricting to coordinate planes

For `f ∈ F[X₀,…,X_{m+1}]` and `c ∈ Fᵐ`, the slice `f(Y, X, c)` is a bivariate polynomial;
we take it over an extension field `L ⊇ F` (`sliceHom c`), so that the plane Bézout bound
(over the infinite field `L`) can be applied. `sliceHom` and the elimination
`finSuccEquiv` commute (`toBiv_sliceHom`), so the resultant of the slices is the
specialization of the resultant (`thetaHom`). Used in the proof of [CM06, Lemma 2.2].
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] {m : ℕ}

/-- The images of the variables under the slice: `X₀ ↦ Y`, `X₁ ↦ X`, `X_{i+2} ↦ cᵢ`. -/
noncomputable def sliceVars (c : Fin m → F) : Fin (m + 2) → MvPolynomial (Fin 2) L :=
  Fin.cons (X 0) (Fin.cons (X 1) fun i ↦ C (algebraMap F L (c i)))

/-- The slice `f ↦ f(Y, X, c)` into `L[Y, X]` (`Y = X 0`, `X = X 1`). -/
noncomputable def sliceHom (c : Fin m → F) : MvPolynomial (Fin (m + 2)) F →+* MvPolynomial (Fin 2) L :=
  eval₂Hom ((C : L →+* MvPolynomial (Fin 2) L).comp (algebraMap F L)) (sliceVars c)

/-- The point `(y, x, c)`. -/
def pt (y x : F) (c : Fin m → F) : Fin (m + 2) → F := Fin.cons y (Fin.cons x c)

lemma eval_sliceHom (c : Fin m → F) (y x : F) (f : MvPolynomial (Fin (m + 2)) F) :
    eval ![algebraMap F L y, algebraMap F L x] (sliceHom c f) = algebraMap F L (eval (pt y x c) f) := by
  have : ((eval ![algebraMap F L y, algebraMap F L x]).comp (sliceHom (L := L) c)) =
      (algebraMap F L).comp (eval (pt y x c)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [sliceHom]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [sliceHom, sliceVars, pt]
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [sliceHom, sliceVars, pt]
        · simp [sliceHom, sliceVars, pt]
  exact congrArg (· f) this

/-- The specialization `R[X₁,…] → L[X]`, `X₁ ↦ X`, `X_{i+2} ↦ cᵢ`. -/
noncomputable def thetaHom (c : Fin m → F) : MvPolynomial (Fin (m + 1)) F →+* Polynomial L :=
  eval₂Hom ((Polynomial.C : L →+* Polynomial L).comp (algebraMap F L))
    (Fin.cons Polynomial.X fun i ↦ Polynomial.C (algebraMap F L (c i)))

/-- Slicing then viewing as a polynomial in `Y` equals eliminating `X₀` then specializing. -/
theorem toBiv_sliceHom (c : Fin m → F) (f : MvPolynomial (Fin (m + 2)) F) :
    toBiv (sliceHom (L := L) c f) = (finSuccEquiv F (m + 1) f).map (thetaHom c) := by
  have : ((toBiv : MvPolynomial (Fin 2) L ≃ₐ[L] _).toRingEquiv.toRingHom.comp (sliceHom c)) =
      (Polynomial.mapRingHom (thetaHom (L := L) c)).comp
        (finSuccEquiv F (m + 1)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [sliceHom, sliceVars, thetaHom, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [sliceHom, sliceVars, thetaHom, finSuccEquiv_apply]
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [RingHom.comp_apply, sliceHom, sliceVars, coe_eval₂Hom, eval₂_X,
            Fin.cons_succ, Fin.cons_zero, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_mapRingHom, thetaHom]
          have e : (finSuccEquiv F (m + 1)).toRingEquiv (X (Fin.succ 0)) =
              Polynomial.C (X 0) := finSuccEquiv_X_succ
          rw [e]
          simp
        · simp [sliceHom, sliceVars, thetaHom, finSuccEquiv_apply]
  exact congrArg (· f) this

/-- Evaluation of the coefficients at `c` (then into `L`). -/
noncomputable def evalcHom (c : Fin m → F) : MvPolynomial (Fin m) F →+* L :=
  (algebraMap F L).comp (eval c)

/-- `thetaHom c` is `finSuccEquiv` followed by evaluating the coefficients at `c`. -/
theorem thetaHom_eq (c : Fin m → F) (R : MvPolynomial (Fin (m + 1)) F) :
    thetaHom (L := L) c R = (finSuccEquiv F m R).map (evalcHom c) := by
  have : (thetaHom (L := L) c) = (Polynomial.mapRingHom (evalcHom (L := L) c)).comp
      (finSuccEquiv F m).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [thetaHom, evalcHom, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [thetaHom, evalcHom, finSuccEquiv_apply]
      · simp [thetaHom, evalcHom, finSuccEquiv_apply]
  exact congrArg (· R) this

/-- If `R` has a nonzero `X₀^{deg R}`-coefficient, every specialization `thetaHom c R` is
nonzero. -/
theorem thetaHom_ne_zero (c : Fin m → F) {R : MvPolynomial (Fin (m + 1)) F}
    (hR : R.coeff (Finsupp.single 0 R.totalDegree) ≠ 0) : thetaHom (L := L) c R ≠ 0 := by
  intro h0
  have := congrArg (fun p : Polynomial L ↦ p.coeff R.totalDegree) h0
  simp only [thetaHom_eq, Polynomial.coeff_map, coeff_finSuccEquiv_totalDegree,
    Polynomial.coeff_zero, evalcHom, RingHom.comp_apply, eval_C] at this
  exact hR ((FaithfulSMul.algebraMap_injective F L) (by rw [this, map_zero]))

/-- Total degree does not grow under `sliceHom`. -/
theorem totalDegree_sliceHom_le (c : Fin m → F) (f : MvPolynomial (Fin (m + 2)) F) :
    (sliceHom (L := L) c f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [sliceHom, coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hs' := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at hs'
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hs'
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (sliceVars (L := L) c i).totalDegree ≤ 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [sliceVars, totalDegree_X]
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [sliceVars, totalDegree_X]
      · simp [sliceVars]
  calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ h1
    _ = s i := mul_one _

end FheSchemes.LangWeil
