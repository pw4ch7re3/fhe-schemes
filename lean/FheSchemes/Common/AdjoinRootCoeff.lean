/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.RingTheory.AdjoinRoot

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

end FheSchemes.AdjoinRootCoeff
