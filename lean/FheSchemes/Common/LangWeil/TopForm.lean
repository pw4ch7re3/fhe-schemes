/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.LinearChange

/-!
# Making a bivariate polynomial monic by a shear

For `f ∈ K[X₀, X₁]` of total degree `D` with top homogeneous part `F_D`, the coefficient of
`X₀^D` in `f(A·X)` is `F_D(A·e₀)` (`coeff_single_linSubst`). For the shear
`A_t = [[1, 0], [−t, 1]]` this is `F_D(1, −t)`, a nonzero polynomial in `t`
(`finite_bad_shear`), so all but finitely many shears make `f` monic in `X₀` up to a
constant. This is the "generic linear change of coordinates" used in the plane Bézout
bound (proof of [CM06, Lemma 2.2]).
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- For `H` homogeneous of degree `D` in two variables, the coefficient of `X₀^D` is
`H(1, 0)`. -/
lemma coeff_single_eq_eval {H : MvPolynomial (Fin 2) K} {D : ℕ} (hH : H.IsHomogeneous D) :
    H.coeff (Finsupp.single 0 D) = eval ![1, 0] H := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 D)]
  · simp [Fin.prod_univ_two]
  · intro s hs hne
    have hdeg := hH (mem_support_iff.mp hs)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    rw [Fin.prod_univ_two]
    have h1 : s 1 ≠ 0 := by
      intro h1; apply hne; ext i; fin_cases i <;> simp [h1] at hdeg ⊢; omega
    simp [zero_pow h1]
  · intro hs; rw [notMem_support_iff.mp hs, zero_mul]

/-- **Leading coefficient after a linear change**: the coefficient of `X₀^D` in `f(A·X)`
(`D = deg f`) is `F_D(A·e₀)`, `F_D` the top homogeneous component of `f`. -/
theorem coeff_single_linSubst (A : Matrix (Fin 2) (Fin 2) K) (f : MvPolynomial (Fin 2) K) :
    (linSubst A f).coeff (Finsupp.single 0 f.totalDegree) =
      eval (A.mulVec ![1, 0]) (homogeneousComponent f.totalDegree f) := by
  set D := f.totalDegree
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum, coeff_sum]
  rw [Finset.sum_eq_single D]
  · rw [coeff_single_eq_eval (IsHomogeneous.linSubst (homogeneousComponent_isHomogeneous D f) A),
      eval_linSubst]
  · intro d _ hd
    exact (IsHomogeneous.linSubst (homogeneousComponent_isHomogeneous d f) A).coeff_eq_zero
      (by simp [Finsupp.degree_single]; omega)
  · intro h; simp at h; omega

/-- The shear `(x₀, x₁) ↦ (x₀, x₁ − t·x₀)`. -/
def shear (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; -t, 1]

lemma shear_mulVec_e0 (t : K) : (shear t).mulVec ![1, 0] = ![1, -t] := by
  ext i; fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct]

lemma det_shear (t : K) : (shear t).det = 1 := by simp [shear, Matrix.det_fin_two]

/-- A nonzero homogeneous `F` vanishes at `(1, −t)` for only finitely many `t`. -/
theorem finite_bad_shear [Infinite K] {F : MvPolynomial (Fin 2) K} {D : ℕ}
    (hF : F.IsHomogeneous D) (h0 : F ≠ 0) : {t : K | eval ![1, -t] F = 0}.Finite := by
  classical
  -- `q(t) = F(1, −t)` as a one-variable polynomial
  set q : Polynomial K := aeval (![1, -Polynomial.X] : Fin 2 → Polynomial K) F
  have hq : ∀ t, q.eval t = eval ![1, -t] F := by
    intro t
    have : (Polynomial.evalRingHom t).comp (aeval (![1, -Polynomial.X] :
        Fin 2 → Polynomial K)).toRingHom = eval ![1, -t] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; fin_cases i <;> simp
    exact congrArg (· F) this
  have hq0 : q ≠ 0 := by
    intro hq0
    apply h0
    -- `X₀·F` vanishes on all of `K²`
    have hall : ∀ x : Fin 2 → K, eval x (X 0 * F) = 0 := by
      intro x
      rw [eval_mul, eval_X]
      by_cases hx : x 0 = 0
      · rw [hx, zero_mul]
      · have hxs : x = x 0 • ![1, -(-(x 1 / x 0))] := by
          ext i; fin_cases i <;> simp; field_simp
        rw [hxs, hF.eval_smul, ← hq, hq0]; simp
    have := MvPolynomial.funext (p := X 0 * F) (q := 0) (fun x ↦ by rw [hall]; simp)
    exact (mul_eq_zero.mp this).resolve_left (X_ne_zero _)
  refine (q.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  simp only [Set.mem_ofPred_eq] at ht
  simp [Polynomial.mem_roots hq0, hq, ht]

end FheSchemes.LangWeil
