/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.LinearChange

/-!
# Coordinates in which a polynomial is monic in `X₀` (over `𝔽_q`)

For `f ∈ K[X₀,…,Xₙ]` of total degree `D` with top homogeneous part `F_D`, the coefficient of
`X₀^D` in `f(A·X)` is `F_D(A·e₀)` (`coeff_single_linSubst_gen`). Over a finite field `𝔽_q`
with `q > D`, Schwartz–Zippel gives `v ∈ 𝔽_qⁿ⁺¹` with `F_D(v) ≠ 0`, and an invertible
`A ∈ GL(𝔽_q)` with `A·e₀ = v` (`exists_monic_coords`): after this `𝔽_q`-rational change of
coordinates `f` is monic in `X₀` up to a nonzero constant. This is the standard first step
of the elimination arguments in [Sch74, §IV] and [CM06, §2], which we use for
[CM06, Lemma 2.2].
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {K : Type*} [Field K] {n : ℕ}

lemma homogeneousComponent_totalDegree_ne_zero' {m : ℕ} {f : MvPolynomial (Fin m) K}
    (hf : f ≠ 0) : homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨s, hs, hsD⟩ := Finset.exists_mem_eq_sup f.support
    (support_nonempty.mpr hf) fun s ↦ s.sum fun _ e ↦ e
  intro h0
  have := congrArg (fun p : MvPolynomial (Fin m) K ↦ p.coeff s) h0
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
  have hdeg : Finsupp.degree s = f.totalDegree := by
    rw [totalDegree, hsD, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rw [ite_eq_left hdeg] at this
  exact (mem_support_iff.mp hs) this

/-- For `H` homogeneous of degree `D`, the coefficient of `X₀^D` is `H(e₀)`. -/
lemma coeff_single_eq_eval_gen {H : MvPolynomial (Fin (n + 1)) K} {D : ℕ}
    (hH : H.IsHomogeneous D) :
    H.coeff (Finsupp.single 0 D) = eval (Pi.single 0 1) H := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 D)]
  · rw [Fin.prod_univ_succ]
    simp
  · intro s hs hne
    have hdeg := hH (mem_support_iff.mp hs)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ] at hdeg
    obtain ⟨j, hj⟩ : ∃ j : Fin n, s j.succ ≠ 0 := by
      by_contra! H
      apply hne
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Finsupp.single_eq_same]; simp [H] at hdeg; omega
      · simp [H j]
    rw [Fin.prod_univ_succ]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
  · intro hs; rw [notMem_support_iff.mp hs, zero_mul]

/-- **Leading coefficient after a linear change**: the coefficient of `X₀^D` in `f(A·X)`
(`D = deg f`) is `F_D(A·e₀)`. -/
theorem coeff_single_linSubst_gen (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (f : MvPolynomial (Fin (n + 1)) K) :
    (linSubst A f).coeff (Finsupp.single 0 f.totalDegree) =
      eval (A.mulVec (Pi.single 0 1)) (homogeneousComponent f.totalDegree f) := by
  set D := f.totalDegree
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum, coeff_sum]
  rw [Finset.sum_eq_single D]
  · rw [coeff_single_eq_eval_gen
      (IsHomogeneous.linSubst (homogeneousComponent_isHomogeneous D f) A), eval_linSubst]
  · intro d _ hd
    exact (IsHomogeneous.linSubst (homogeneousComponent_isHomogeneous d f) A).coeff_eq_zero
      (by simp [Finsupp.degree_single]; omega)
  · intro h; simp at h; omega

/-- An invertible matrix with prescribed first column `v ≠ 0`. -/
lemma exists_unit_mulVec_e0 {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUnit A.det ∧ A.mulVec (Pi.single 0 1) = v := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! H; exact hv (funext H)
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (1 : Matrix _ _ K).updateCol j v
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (Equiv.swap 0 j).permMatrix K
  refine ⟨B * P, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_permutation]
    have hB : B.det = v j := by
      rw [show B.det = Matrix.cramer 1 v j from (Matrix.cramer_apply _ _ _).symm,
        Matrix.cramer_one]; rfl
    rw [hB]
    refine IsUnit.mul (isUnit_iff_ne_zero.mpr hj) ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with h | h <;> simp [h]
  · rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
    have : (Pi.single 0 1 : Fin (n + 1) → K) ∘ (Equiv.swap 0 j) = Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · by_cases hi0 : i = 0
        · subst hi0; simp [Equiv.swap_apply_left, Ne.symm hi]
        · simp [Equiv.swap_apply_of_ne_of_ne hi0 hi, hi, hi0]
    rw [this]
    ext i
    simp [B, Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Pi.single_apply]

variable {F : Type*} [Field F] [Fintype F]

/-- **Monic coordinates over `𝔽_q`**: if `f ≠ 0` and `deg f < q`, some `𝔽_q`-rational
invertible change of coordinates makes the coefficient of `X₀^{deg f}` nonzero. -/
theorem exists_monic_coords {f : MvPolynomial (Fin (n + 1)) F} (hf : f ≠ 0)
    (hq : f.totalDegree < Fintype.card F) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) F, IsUnit A.det ∧
      (linSubst A f).coeff (Finsupp.single 0 f.totalDegree) ≠ 0 := by
  classical
  set D := f.totalDegree
  set Ftop := homogeneousComponent D f
  have hF0 : Ftop ≠ 0 := homogeneousComponent_totalDegree_ne_zero' hf
  -- a point where `F_D` does not vanish (Schwartz–Zippel)
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → F, eval v Ftop ≠ 0 := by
    by_contra! H
    have hSZ := schwartz_zippel_totalDegree hF0 (Finset.univ : Finset F)
    have hall : ({x ∈ Fintype.piFinset fun _ ↦ (univ : Finset F) | eval x Ftop = 0} :
        Finset (Fin (n + 1) → F)) = Fintype.piFinset fun _ ↦ univ := by
      ext x; simp [H x]
    rw [hall, Fintype.card_piFinset, prod_const, card_univ, card_univ] at hSZ
    simp only [Fintype.card_fin] at hSZ
    have hq0 : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    push_cast at hSZ
    rw [div_self (by positivity), le_div_iff₀ hq0, one_mul] at hSZ
    have hdeg : Ftop.totalDegree ≤ D :=
      (homogeneousComponent_isHomogeneous D f).totalDegree_le
    have : (Fintype.card F : ℚ≥0) ≤ D := hSZ.trans (by exact_mod_cast hdeg)
    have : Fintype.card F ≤ D := by exact_mod_cast this
    omega
  by_cases hD : D = 0
  · refine ⟨1, by simp, ?_⟩
    rw [linSubst_one, hD]
    have := hv
    rw [show Ftop = homogeneousComponent 0 f from by rw [← hD], homogeneousComponent_zero,
      eval_C] at this
    simpa using this
  · have hv0 : v ≠ 0 := by
      rintro rfl
      apply hv
      have := (homogeneousComponent_isHomogeneous D f).eval_smul (0 : F) (fun _ ↦ 1)
      simpa [zero_pow hD] using this
    obtain ⟨A, hA, hAv⟩ := exists_unit_mulVec_e0 hv0
    exact ⟨A, hA, by rw [coeff_single_linSubst_gen, hAv]; exact hv⟩

end FheSchemes.LangWeil
