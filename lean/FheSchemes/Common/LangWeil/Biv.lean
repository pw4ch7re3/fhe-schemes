/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Bivariate polynomials as polynomials over `K[X]`

To take resultants of plane curves we view `f ∈ K[Y, X]` (variables `X 0 = Y`, `X 1 = X`)
as a polynomial in `Y` with coefficients in `K[X]`: `toBiv : K[Y,X] ≃ₐ K[X][Y]`.

* `ev2_toBiv`: evaluating `toBiv f` at `X = x`, `Y = y` is `f(y, x)`;
* `natDegree_coeff_toBiv_add_le`: the `Y^k`-coefficient has `X`-degree `≤ deg f − k`;
* `coeff_toBiv_totalDegree`: the `Y^{deg f}`-coefficient is the constant `f_{(deg f, 0)}`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable {K : Type*} [Field K]

/-- `K[X₀, X₁] ≃ K[X][Y]` with `X₀ ↦ Y` (outer) and `X₁ ↦ X` (inner). -/
noncomputable def toBiv : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))

@[simp] lemma toBiv_X0 : toBiv (X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [toBiv, finSuccEquiv_X_zero]

@[simp] lemma toBiv_X1 :
    toBiv (X 1 : MvPolynomial (Fin 2) K) = Polynomial.C Polynomial.X := by
  have : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [this]
  rw [toBiv, AlgEquiv.trans_apply, finSuccEquiv_X_succ]
  simp

@[simp] lemma toBiv_C (c : K) :
    toBiv (C c : MvPolynomial (Fin 2) K) = Polynomial.C (Polynomial.C c) := by
  rw [← algebraMap_eq, AlgEquiv.commutes]; rfl

lemma toBiv_monomial (s : Fin 2 →₀ ℕ) (c : K) :
    toBiv (monomial s c) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ s 1) * Polynomial.X ^ s 0 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, toBiv_C, toBiv_X0, toBiv_X1]
  ring

/-- Evaluation of `p ∈ K[X][Y]` at `X = x`, `Y = y`. -/
noncomputable def ev2 (p : Polynomial (Polynomial K)) (x y : K) : K :=
  (p.map (Polynomial.evalRingHom x)).eval y

theorem ev2_toBiv (f : MvPolynomial (Fin 2) K) (x y : K) :
    ev2 (toBiv f) x y = eval ![y, x] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev2]
  | add p q hp hq => simp [ev2, Polynomial.map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [ev2] at *
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, eval_mul, eval_X]
    fin_cases i <;> simp

lemma coeff_toBiv (f : MvPolynomial (Fin 2) K) (k : ℕ) : (toBiv f).coeff k = ∑ s ∈ f.support,
      if s 0 = k then Polynomial.C (f.coeff s) * Polynomial.X ^ s 1 else 0 := by
  have hf : toBiv f = ∑ s ∈ f.support,
      Polynomial.C (Polynomial.C (f.coeff s) * Polynomial.X ^ s 1) * Polynomial.X ^ s 0 := by
    conv_lhs => rw [f.as_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ toBiv_monomial s _
  rw [hf, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : s 0 = k
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- The `Y^k`-coefficient of `toBiv f` has `X`-degree `≤ deg f − k`, if nonzero. -/
theorem natDegree_coeff_toBiv_add_le (f : MvPolynomial (Fin 2) K) (k : ℕ)
    (hk : (toBiv f).coeff k ≠ 0) :
    ((toBiv f).coeff k).natDegree + k ≤ f.totalDegree := by
  have hc := coeff_toBiv f k
  -- some monomial has `s 0 = k`
  obtain ⟨s, hs, hsk⟩ : ∃ s ∈ f.support, s 0 = k := by
    by_contra! H
    exact hk (by rw [hc]; exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (H s hs))
  have hkD : k ≤ f.totalDegree := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    omega
  have : ((toBiv f).coeff k).natDegree ≤ f.totalDegree - k := by
    rw [hc]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    split_ifs with h
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
      omega
    · simp
  omega

/-- The `Y^{deg f}`-coefficient of `toBiv f` is the constant `f_{(deg f, 0)}`. -/
theorem coeff_toBiv_totalDegree (f : MvPolynomial (Fin 2) K) :
    (toBiv f).coeff f.totalDegree =
      Polynomial.C (f.coeff (Finsupp.single 0 f.totalDegree)) := by
  rw [coeff_toBiv]
  rw [Finset.sum_eq_single (Finsupp.single 0 f.totalDegree)]
  · simp
  · intro s hs hne
    rw [ite_eq_right_iff]
    intro h0
    exfalso; apply hne
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    ext i; fin_cases i <;> simp [h0]; omega
  · intro hs
    rw [MvPolynomial.notMem_support_iff] at hs
    simp [hs]

end FheSchemes.LangWeil
