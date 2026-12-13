/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Roots

/-!
# Coefficientwise maps on `R[X]/(f)` for monic `f`

For monic `f` of degree `d > 0`, every `x ∈ R[X]/(f)` has a unique representative
`Σ_{k<d} x_k X^k` (`AdjoinRoot.modByMonicHom`). For any map `F : R → R` (not necessarily
additive, e.g. rounding) `mapCoeff F x = Σ_k F(x_k) X^k`.

* `coeff_mapCoeff`: the coefficients of `mapCoeff F x` are `F(x_k)`.
* `mapCoeff_decomp`: if `c·F(a) + G(a) = a` for all `a ∈ R`, then
  `c·mapCoeff F x + mapCoeff G x = x`. Applied with `F = ⌊·/q⌉` and `G` the rounding residue,
  this lifts the decomposition `a = q·⌊a/q⌉ + (a − q·⌊a/q⌉)` through nested quotient rings
  (used for the rescaling by `q_o` in [GL25, §2.3]).
* `eq_zero_of_forall_lift`: if a family of homs `φ_t : R → K` is jointly injective and, for
  each `t`, `x_{t,0}, …, x_{t,d−1}` are distinct roots of `f^{φ_t}`, then the evaluations
  `y ↦ y^{φ_t}(x_{t,j})` are jointly injective on `R[X]/(f)` (a polynomial of degree `< d` with
  `d` roots vanishes). Iterated, this gives injectivity of the matrix decoding of [GL25, §3.1].
-/

namespace FheSchemes.AdjoinRootCoeff

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]} (hf : f.Monic)

/-- The `k`-th coefficient of the reduced representative. -/
noncomputable def coeff (x : AdjoinRoot f) (k : ℕ) : R :=
  (AdjoinRoot.modByMonicHom hf x).coeff k

/-- **Definition.** `mapCoeff F (Σ_k x_k X^k) = Σ_k F(x_k) X^k`. -/
noncomputable def mapCoeff (F : R → R) (x : AdjoinRoot f) : AdjoinRoot f :=
  AdjoinRoot.mk f (∑ k : Fin f.natDegree, C (F (coeff hf x k)) * X ^ (k : ℕ))

lemma coeff_mk_of_natDegree_lt (p : R[X]) (hp : p.degree < f.natDegree) (k : ℕ) :
    coeff hf (AdjoinRoot.mk f p) k = p.coeff k := by
  have h : p %ₘ f = p := (modByMonic_eq_self_iff hf).2 (by rwa [degree_eq_natDegree hf.ne_zero])
  rw [coeff, AdjoinRoot.modByMonicHom_mk, h]

include hf in
/-- `R[X]/(f)` is nontrivial for monic `f` of positive degree. -/
lemma nontrivial_of_natDegree_pos (hd : 0 < f.natDegree) : Nontrivial (AdjoinRoot f) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (fun y => coeff hf y 0) h
    have h1 : coeff hf (1 : AdjoinRoot f) 0 = 1 := by
      rw [← map_one (AdjoinRoot.mk f), coeff_mk_of_natDegree_lt hf _
        (by rw [degree_one]; exact_mod_cast hd)]
      simp
    have h0 : coeff hf (0 : AdjoinRoot f) 0 = 0 := by
      simp [coeff]
    simp only [h1, h0] at this
    exact one_ne_zero this⟩⟩

/-- The coefficients of `mapCoeff F x` are `F(x_k)` (`k < d`). -/
lemma coeff_mapCoeff (F : R → R) (x : AdjoinRoot f) {k : ℕ} (hk : k < f.natDegree) :
    coeff hf (mapCoeff hf F x) k = F (coeff hf x k) := by
  rw [mapCoeff, coeff_mk_of_natDegree_lt hf _ (degree_sum_fin_lt _), finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

omit [Nontrivial R] in
/-- **Lemma.** `x = Σ_{k<d} x_k X^k`. -/
lemma mk_sum_coeff (hd : 0 < f.natDegree) (x : AdjoinRoot f) :
    AdjoinRoot.mk f (∑ k : Fin f.natDegree, C (coeff hf x k) * X ^ (k : ℕ)) = x := by
  have hf1 : f ≠ 1 := fun h => by simp [h] at hd
  induction x using AdjoinRoot.induction_on with
  | ih p =>
  have hlt := natDegree_modByMonic_lt p hf hf1
  have key := as_sum_range' _ _ hlt
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse hf (AdjoinRoot.mk f p), AdjoinRoot.modByMonicHom_mk,
    key]
  rw [Fin.sum_univ_eq_sum_range (fun k => C (coeff hf (AdjoinRoot.mk f p) k) * X ^ k)]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [C_mul_X_pow_eq_monomial, coeff, AdjoinRoot.modByMonicHom_mk]

omit [Nontrivial R] in
/-- **Lemma.** If `c·F(a) + G(a) = a` on `R`, then `c·mapCoeff F x + mapCoeff G x = x`. -/
theorem mapCoeff_decomp (hd : 0 < f.natDegree) (c : R) (F G : R → R)
    (hFG : ∀ a, c * F a + G a = a) (x : AdjoinRoot f) :
    AdjoinRoot.of f c * mapCoeff hf F x + mapCoeff hf G x = x := by
  conv_rhs => rw [← mk_sum_coeff hf hd x]
  rw [mapCoeff, mapCoeff, ← AdjoinRoot.mk_C, ← map_mul, ← map_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← mul_assoc, ← C_mul, ← add_mul, ← C_add, hFG]

omit [Nontrivial R] in
/-- **Lemma.** If `c·F(a) = c'·a + G(a)` on `R`, then `c·mapCoeff F x = c'·x + mapCoeff G x`. -/
theorem mapCoeff_linear (hd : 0 < f.natDegree) (c c' : R) (F G : R → R)
    (hFG : ∀ a, c * F a = c' * a + G a) (x : AdjoinRoot f) :
    AdjoinRoot.of f c * mapCoeff hf F x = AdjoinRoot.of f c' * x + mapCoeff hf G x := by
  have hx : AdjoinRoot.of f c' * x = AdjoinRoot.mk f
      (∑ k : Fin f.natDegree, C (c' * coeff hf x k) * X ^ (k : ℕ)) := by
    conv_lhs => rw [← mk_sum_coeff hf hd x]
    rw [← AdjoinRoot.mk_C, ← map_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [← mul_assoc, ← C_mul]
  rw [hx, mapCoeff, mapCoeff, ← AdjoinRoot.mk_C, ← map_mul, ← map_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← mul_assoc, ← C_mul, ← add_mul, ← C_add, hFG]

omit [Nontrivial R] in
/-- **Lemma.** If `G(a) = c·H(a)` on `R`, then `mapCoeff G x = c·mapCoeff H x`. -/
theorem mapCoeff_mul (c : R) (G H : R → R) (hGH : ∀ a, G a = c * H a) (x : AdjoinRoot f) :
    mapCoeff hf G x = AdjoinRoot.of f c * mapCoeff hf H x := by
  rw [mapCoeff, mapCoeff, ← AdjoinRoot.mk_C, ← map_mul, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [hGH, C_mul, mul_assoc]

omit [Nontrivial R] in
include hf in
/-- **Lemma** (joint injectivity of evaluations). -/
theorem eq_zero_of_forall_lift (hd : 0 < f.natDegree) {K : Type*} [Field K] {ι : Type*}
    (φ : ι → R →+* K) (hφ : ∀ r, (∀ t, φ t r = 0) → r = 0) (x : ι → Fin f.natDegree → K)
    (hx : ∀ t, Function.Injective (x t)) (hroot : ∀ t j, f.eval₂ (φ t) (x t j) = 0)
    (y : AdjoinRoot f) (hy : ∀ t j, AdjoinRoot.lift (φ t) (x t j) (hroot t j) y = 0) : y = 0 := by
  have hc : ∀ k, coeff hf y k = 0 := by
    intro k
    refine hφ _ fun t => ?_
    let Q : K[X] := ∑ k : Fin f.natDegree, C (φ t (coeff hf y k)) * X ^ (k : ℕ)
    have hQ : Q = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (hx t) (fun j => ?_) ?_
      · have := hy t j
        rw [← mk_sum_coeff hf hd y, AdjoinRoot.lift_mk, eval₂_finsetSum] at this
        simpa [Q, eval_finsetSum] using this
      · rw [Fintype.card_fin]
        by_cases hQ0 : Q = 0
        · rw [hQ0, natDegree_zero]; exact hd
        · exact (natDegree_lt_iff_degree_lt hQ0).2 (degree_sum_fin_lt _)
    by_cases hk : k < f.natDegree
    · have := congrArg (fun P => P.coeff k) hQ
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by
        have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [this]) (by simp)] at this
      simpa using this
    · rw [coeff, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      have : (AdjoinRoot.modByMonicHom hf y).natDegree < f.natDegree := by
        induction y using AdjoinRoot.induction_on with
        | ih P =>
          rw [AdjoinRoot.modByMonicHom_mk]
          exact natDegree_modByMonic_lt P hf (fun h => by simp [h] at hd)
      omega
  rw [← mk_sum_coeff hf hd y]
  simp [hc]

end FheSchemes.AdjoinRootCoeff
