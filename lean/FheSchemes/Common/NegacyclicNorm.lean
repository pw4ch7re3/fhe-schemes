/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicIdealLattice
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean norm of a negacyclic product

For integer coefficient vectors `p, x ∈ ℤ^N` (elements of `ℤ[X]/(X^N + 1)`):

* `l2_negConv_le`: `‖p·x‖ ≤ ‖p‖₁·‖x‖`, since `p·x = Σ_i p_i·(X^i x)` and every rotation `X^i x`
  has norm `‖x‖` (`sum_sq_negShift_iterate`);
* `sum_abs_le_sqrt_mul_l2`: `‖p‖₁ ≤ √N·‖p‖` (Cauchy–Schwarz);
* `sum_abs_le_sqrt_two_mul_l2`: `‖p‖₁ ≤ √2·‖p‖` when `deg p ≤ 1`.

These are the norm estimates behind [SS11, Lemma 3.6].
-/

namespace FheSchemes

variable {N : ℕ}

/-- **Definition.** `‖v‖ = √(Σ v_i²)` for `v ∈ ℤ^N`. -/
noncomputable def l2 (v : Fin N → ℤ) : ℝ := Real.sqrt (∑ i, ((v i : ℤ) : ℝ) ^ 2)

lemma l2_nonneg (v : Fin N → ℤ) : 0 ≤ l2 v := Real.sqrt_nonneg _

/-- `v ↦ v ∈ ℝ^N` as a vector of the Euclidean space. -/
noncomputable def toE (v : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

lemma norm_toE (v : Fin N → ℤ) : ‖toE v‖ = l2 v := by
  rw [EuclideanSpace.norm_eq]
  simp [toE, l2, Real.norm_eq_abs, sq_abs]

lemma l2_negShift_iterate [NeZero N] (x : Fin N → ℤ) (i : Fin N) : l2 (negShift^[i] x) = l2 x := by
  unfold l2
  congr 1
  exact_mod_cast sum_sq_negShift_iterate x i

lemma toE_negConv (p x : Fin N → ℤ) :
    toE (negConv p x) = ∑ i, (p i : ℝ) • toE (negShift^[i] x) := by
  refine PiLp.ext fun j => ?_
  simp [toE, negConv, Finset.sum_apply]

/-- **Lemma.** `‖p·x‖ ≤ (Σ_i |p_i|)·‖x‖` in `ℤ[X]/(X^N + 1)`. -/
theorem l2_negConv_le [NeZero N] (p x : Fin N → ℤ) :
    l2 (negConv p x) ≤ (∑ i, |((p i : ℤ) : ℝ)|) * l2 x := by
  rw [← norm_toE, toE_negConv, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_toE, l2_negShift_iterate]

/-- **Lemma** (Cauchy–Schwarz). `Σ_i |p_i| ≤ √N·‖p‖`. -/
theorem sum_abs_le_sqrt_mul_l2 (p : Fin N → ℤ) :
    ∑ i, |((p i : ℤ) : ℝ)| ≤ Real.sqrt N * l2 p := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |((p i : ℤ) : ℝ)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h
  rw [l2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

/-- **Lemma.** If `deg p ≤ 1` then `Σ_i |p_i| ≤ √2·‖p‖`. -/
theorem sum_abs_le_sqrt_two_mul_l2 (p : Fin N → ℤ) (hp : ∀ i : Fin N, 2 ≤ (i : ℕ) → p i = 0) :
    ∑ i, |((p i : ℤ) : ℝ)| ≤ Real.sqrt 2 * l2 p := by
  classical
  set T := Finset.univ.filter fun i : Fin N => (i : ℕ) < 2
  have hT : T.card ≤ 2 := by
    calc T.card ≤ (Finset.range 2).card :=
          Finset.card_le_card_of_injOn (fun i => (i : ℕ))
            (fun i hi => by simp only [T, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq] at hi; simpa using hi)
            (fun a _ b _ h => Fin.ext h)
      _ = 2 := Finset.card_range 2
  have hsplit : ∀ f : Fin N → ℝ, (∀ i : Fin N, 2 ≤ (i : ℕ) → f i = 0) →
      ∑ i, f i = ∑ i ∈ T, f i := by
    intro f hf
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact hf i (by omega)
  have h1 : ∑ i, |((p i : ℤ) : ℝ)| = ∑ i ∈ T, |((p i : ℤ) : ℝ)| :=
    hsplit _ fun i hi => by simp [hp i hi]
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => |((p i : ℤ) : ℝ)|)
  simp only [sq_abs] at h
  have h2 : (T.card : ℝ) * ∑ i ∈ T, ((p i : ℤ) : ℝ) ^ 2 ≤ 2 * ∑ i, ((p i : ℤ) : ℝ) ^ 2 := by
    rw [hsplit (fun i => ((p i : ℤ) : ℝ) ^ 2) fun i hi => by simp [hp i hi]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [h1, l2, ← Real.sqrt_mul (by norm_num)]
  exact Real.le_sqrt_of_sq_le (h.trans h2)

end FheSchemes
