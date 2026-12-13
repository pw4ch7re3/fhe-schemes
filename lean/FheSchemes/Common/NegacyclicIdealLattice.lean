/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMulCoeff
import FheSchemes.Common.Matrix.HadamardIneq
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Short vectors in ideal lattices of `ℤ[x]/(x^n+1)`

An ideal of `R = ℤ[x]/(x^n+1)` is a subgroup `J ≤ ℤ^n` (coefficient embedding) closed under the
negacyclic shift `t ↦ x·t`. For `n` a power of two `x^n + 1` is irreducible over `ℚ`, so for
`t ∈ J ∖ 0` the rotations `t, xt, …, x^{n−1}t` are linearly independent and span the principal
ideal `tR ⊆ J`. Hence

  `[ℤ^n : J] ≤ [ℤ^n : tR] = |det M_t| ≤ ‖t‖₂^n`

(Hadamard's inequality, every row of `M_t` is a signed permutation of `t`).

This is the bound `‖t‖ = (1/√n)·√T₂(t) ≥ N(t)^{1/n} ≥ N(J)^{1/n}` used in the proof of
[SS11, Lemma 3.2] (via the arithmetic–geometric mean inequality on the canonical embedding);
`N(t) = |det M_t|` and the comparison of `T₂` with the AM–GM bound is replaced by Hadamard's
inequality, which gives the same estimate.

* `irreducible_X_pow_two_pow_add_one` : `x^{2^k} + 1` is irreducible over `ℚ`.
* `negConv_eq_zero` : `c·t = 0` with `t ≠ 0` forces `c = 0`.
* `sum_sq_negShift_iterate` : rotations preserve `‖t‖₂`.
* `index_le_norm_pow` : `[ℤ^n : J] ≤ ‖t‖₂^n` for `0 ≠ t ∈ J`.
-/

open Polynomial

namespace FheSchemes

variable {N : ℕ} [NeZero N]

/-- **Lemma.** `x^{2^k} + 1 = Φ_{2^{k+1}}` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_two_pow_add_one (k : ℕ) :
    Irreducible (negacyclicPoly ℚ (2 ^ k)) := by
  have h := cyclotomic.irreducible_rat (n := 2 ^ (k + 1)) (by positivity)
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
  simpa [Finset.sum_range_succ, negacyclicPoly, add_comm] using h

/-- **Lemma.** If `x^n + 1` is irreducible over `ℚ` and `t ≠ 0`, then `c·t = 0` forces `c = 0`
in `ℤ[x]/(x^n+1)`. -/
theorem negConv_eq_zero (hirr : Irreducible (negacyclicPoly ℚ N)) {t c : Fin N → ℤ}
    (ht : t ≠ 0) (h : negConv c t = 0) : c = 0 := by
  have := Fact.mk hirr
  set f := Int.castRingHom ℚ
  have hq : NegacyclicRing.ofCoeffs (N := N) (fun k => f (c k)) *
      NegacyclicRing.ofCoeffs (fun k => f (t k)) = 0 := by
    rw [NegacyclicRing.ofCoeffs_mul, negConv_map, h]
    apply NegacyclicRing.coeff_injective
    simp; rfl
  rcases mul_eq_zero.mp hq with h0 | h0
  · funext k
    have := congrArg (fun x => NegacyclicRing.coeff x k) h0
    simpa [f] using this
  · exfalso; apply ht; funext k
    have := congrArg (fun x => NegacyclicRing.coeff x k) h0
    simpa [f] using this

/-- **Lemma.** The rotations `x^i·t` have the same Euclidean norm as `t`. -/
theorem sum_sq_negShift_iterate (y : Fin N → ℤ) (i : Fin N) :
    ∑ k, (negShift^[i] y k) ^ 2 = ∑ k, (y k) ^ 2 := by
  simp only [negShift_iterate_apply, mul_pow]
  have hs : ∀ k, ((negSign k i : ℤ)) ^ 2 = 1 := fun k => by
    unfold negSign; split_ifs <;> norm_num
  simp only [Int.cast_id, hs, one_mul]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => rfl

omit [NeZero N] in
/-- The rotation matrix `M_t` (rows `x^i·t`) and `c ᵥ* M_t = c·t`. -/
lemma vecMul_rot (c t : Fin N → ℤ) :
    _root_.Matrix.vecMul c (_root_.Matrix.of fun i : Fin N => negShift^[i] t) = negConv c t := by
  funext j
  simp only [_root_.Matrix.vecMul, dotProduct, negConv, Finset.sum_apply, _root_.Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]

/-- **Theorem** (minimum of an ideal lattice). If `x^n + 1` is irreducible over `ℚ`, `J ≤ ℤ^n` is
closed under `t ↦ x·t` and `0 ≠ t ∈ J`, then `[ℤ^n : J] ≤ ‖t‖₂^n`. -/
theorem index_le_norm_pow (hirr : Irreducible (negacyclicPoly ℚ N))
    (J : AddSubgroup (Fin N → ℤ)) (hJ : ∀ x ∈ J, negShift x ∈ J) {t : Fin N → ℤ}
    (htJ : t ∈ J) (ht : t ≠ 0) :
    (J.index : ℝ) ≤ Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) ^ N := by
  classical
  set M : _root_.Matrix (Fin N) (Fin N) ℤ := _root_.Matrix.of fun i => negShift^[i] t
  -- `det M_t ≠ 0`
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := _root_.Matrix.exists_vecMul_eq_zero_iff.mpr h0
    rw [vecMul_rot] at hv0
    exact hv (negConv_eq_zero hirr ht hv0)
  -- the rows are linearly independent
  have hli : LinearIndependent ℤ (fun i => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : negConv g t = 0 := by
      rw [← vecMul_rot]; rw [← hg]; funext j
      simp [_root_.Matrix.vecMul, dotProduct, Finset.sum_apply, M]
    exact congrFun (negConv_eq_zero hirr ht this)
  set L := (Submodule.span ℤ (Set.range fun i => M i)).toAddSubgroup
  have hLJ : L ≤ J := by
    intro x hx
    have hrow : ∀ i : ℕ, negShift^[i] t ∈ J := by
      intro i; induction i with
      | zero => exact htJ
      | succ i ih => rw [Function.iterate_succ_apply']; exact hJ _ ih
    refine Submodule.span_induction (p := fun x _ => x ∈ J) ?_ J.zero_mem
      (fun _ _ _ _ => J.add_mem) (fun c _ _ h => by
        rw [show c • _ = (c : ℤ) • _ from rfl]; exact J.zsmul_mem h c) hx
    rintro _ ⟨i, rfl⟩; exact hrow i
  have hL : L.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin N)) L (Module.Basis.span hli)]
    congr 1
    rw [Module.Basis.det_apply, ← _root_.Matrix.det_transpose]
    congr 1
    ext i j
    rw [_root_.Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
      Module.Basis.span_apply]
  have hJL : J.index ≤ L.index := Nat.le_of_dvd (by rw [hL]; exact Int.natAbs_pos.mpr hdet)
    (AddSubgroup.index_dvd_of_le hLJ)
  calc (J.index : ℝ) ≤ (M.det.natAbs : ℝ) := by rw [← hL]; exact_mod_cast hJL
    _ = |((Int.castRingHom ℝ).mapMatrix M).det| := by
      rw [← RingHom.map_det, Nat.cast_natAbs]; simp
    _ ≤ ∏ i, Real.sqrt (∑ j, ((Int.castRingHom ℝ).mapMatrix M) i j ^ 2) :=
      Matrix.abs_det_le_prod_norm_rows _
    _ = Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) ^ N := by
      rw [Finset.prod_congr rfl (g := fun _ => Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2))
        (fun i _ => ?_), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have := sum_sq_negShift_iterate t i
      simp only [RingHom.mapMatrix_apply, _root_.Matrix.map_apply, M, _root_.Matrix.of_apply,
        eq_intCast]
      exact_mod_cast this

end FheSchemes
