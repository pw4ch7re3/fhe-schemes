/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRing

/-!
# Multiplication in `R[X]/(X^N + 1)` on coefficient vectors

Multiplying by `X` in `R[X]/(X^N+1)` rotates the coefficient vector one step and negates the
coefficient that wraps around (`X^N = -1`). Hence the product of two elements is the
*negacyclic convolution* of their coefficient vectors:

  `(a·b)_k = Σ_i a_i · (X^i·b)_k`, with `X^i·b` the `i`-fold negacyclic shift of `b`.

## Main results

* `NegacyclicRing.ofCoeffs_mul` : `ofCoeffs x * ofCoeffs y = ofCoeffs (negConv x y)`.
* `abs_negConv_le` : over `ℤ`, if `|x_i| ≤ A` and `|y_j| ≤ B` then `|(negConv x y)_k| ≤ N·A·B`.
  This is the bound `‖a·b‖ ≤ δ_R·‖a‖·‖b‖` with `δ_R ≤ N` for `X^N + 1`, where
  `δ_R = max ‖a·b‖/(‖a‖·‖b‖)` is the expansion factor of [FV12, §2.1].
-/

open Polynomial

namespace FheSchemes

variable {R : Type*} [CommRing R] {N : ℕ}

/-- **Definition.** The negacyclic shift `(y_0, …, y_{N-1}) ↦ (-y_{N-1}, y_0, …, y_{N-2})`,
the coefficient vector of `X·y` in `R[X]/(X^N+1)`. -/
def negShift (y : Fin N → R) : Fin N → R := fun k =>
  if h : (k : ℕ) = 0 then -y ⟨N - 1, by omega⟩ else y ⟨k - 1, by omega⟩

/-- **Definition** (negacyclic convolution). `negConv x y = Σ_i x_i · negShift^[i] y`, the
coefficient vector of `x·y` in `R[X]/(X^N+1)`. -/
def negConv (x y : Fin N → R) : Fin N → R :=
  ∑ i : Fin N, x i • (negShift^[i] y)

lemma negShift_map {S : Type*} [CommRing S] (f : R →+* S) (y : Fin N → R) :
    negShift (fun k => f (y k)) = fun k => f (negShift y k) := by
  funext k; unfold negShift; split_ifs <;> simp

lemma negShift_iterate_map {S : Type*} [CommRing S] (f : R →+* S) (y : Fin N → R) (i : ℕ) :
    negShift^[i] (fun k => f (y k)) = fun k => f (negShift^[i] y k) := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, negShift_map, ih]

/-- Ring homomorphisms (e.g. `ℤ → ℤ_q`) commute with `negConv`. -/
lemma negConv_map {S : Type*} [CommRing S] (f : R →+* S) (x y : Fin N → R) :
    negConv (fun k => f (x k)) (fun k => f (y k)) = fun k => f (negConv x y k) := by
  funext k
  simp [negConv, negShift_iterate_map, map_sum, Finset.sum_apply]

namespace NegacyclicRing

variable [NeZero N]

omit [NeZero N] in
lemma root_pow_N : (AdjoinRoot.root (negacyclicPoly R N)) ^ N = -1 := by
  have h := AdjoinRoot.mk_self (f := negacyclicPoly R N)
  rw [negacyclicPoly, map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

omit [NeZero N] in
/-- `ofCoeffs v = Σ_i v_i · X^i`. -/
lemma ofCoeffs_eq_sum (v : Fin N → R) :
    ofCoeffs v = ∑ i : Fin N, AdjoinRoot.of _ (v i) * AdjoinRoot.root (negacyclicPoly R N) ^ (i : ℕ) := by
  simp only [ofCoeffs, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]

omit [NeZero N] in
lemma ofCoeffs_smul (c : R) (v : Fin N → R) : ofCoeffs (c • v) = AdjoinRoot.of _ c * ofCoeffs v := by
  simp only [ofCoeffs, ← map_mul (AdjoinRoot.mk _), ← AdjoinRoot.mk_C, Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul, C_mul_monomial]

omit [NeZero N] in
lemma ofCoeffs_sum {ι : Type*} (s : Finset ι) (v : ι → Fin N → R) :
    ofCoeffs (∑ i ∈ s, v i) = ∑ i ∈ s, ofCoeffs (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofCoeffs]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ofCoeffs_add, ih]

omit [NeZero N] in
lemma ofCoeffs_neg (v : Fin N → R) : ofCoeffs (-v) = -ofCoeffs v := by
  simp [ofCoeffs, Finset.sum_neg_distrib]

omit [NeZero N] in
lemma ofCoeffs_sub (v w : Fin N → R) : ofCoeffs (v - w) = ofCoeffs v - ofCoeffs w := by
  rw [sub_eq_add_neg, ofCoeffs_add, ofCoeffs_neg, ← sub_eq_add_neg]

/-- Multiplication by `X` is the negacyclic shift. -/
theorem root_mul_ofCoeffs (y : Fin N → R) :
    AdjoinRoot.root (negacyclicPoly R N) * ofCoeffs y = ofCoeffs (negShift y) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have h0 : negShift y 0 = -y (Fin.last M) := by
    simp only [negShift, Fin.val_zero]; rfl
  have hs : ∀ k : Fin M, negShift y k.succ = y k.castSucc := by
    intro k; simp only [negShift, Fin.val_succ, Nat.add_one_ne_zero, dite_false]; rfl
  have hN : AdjoinRoot.root (negacyclicPoly R (M + 1)) ^ (M + 1) = -1 := root_pow_N
  rw [ofCoeffs_eq_sum, ofCoeffs_eq_sum, Finset.mul_sum, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ, h0, add_comm]
  congr 1
  · simp only [Fin.val_last, Fin.val_zero, pow_zero, mul_one, map_neg]
    rw [mul_left_comm, ← pow_succ', hN]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring

lemma root_pow_mul_ofCoeffs (y : Fin N → R) (i : ℕ) :
    AdjoinRoot.root (negacyclicPoly R N) ^ i * ofCoeffs y = ofCoeffs (negShift^[i] y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, root_mul_ofCoeffs, Function.iterate_succ_apply']

/-- **Theorem.** The product in `R[X]/(X^N+1)` is the negacyclic convolution of
coefficient vectors. -/
theorem ofCoeffs_mul (x y : Fin N → R) : ofCoeffs x * ofCoeffs y = ofCoeffs (negConv x y) := by
  rw [ofCoeffs_eq_sum x, Finset.sum_mul, negConv, ofCoeffs_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofCoeffs_smul, mul_assoc, root_pow_mul_ofCoeffs]

end NegacyclicRing

/-! ### Size bounds over `ℤ` -/

lemma abs_negShift_le {y : Fin N → ℤ} {B : ℤ} (hy : ∀ j, |y j| ≤ B) (k : Fin N) :
    |negShift y k| ≤ B := by
  unfold negShift; split_ifs <;> simp [hy]

lemma abs_negShift_iterate_le {y : Fin N → ℤ} {B : ℤ} (hy : ∀ j, |y j| ≤ B) (i : ℕ) (k : Fin N) :
    |negShift^[i] y k| ≤ B := by
  induction i generalizing k with
  | zero => exact hy k
  | succ i ih => rw [Function.iterate_succ_apply']; exact abs_negShift_le ih k

/-- **Theorem** (expansion factor of `X^N + 1` is at most `N`). If every coefficient of `x`
is at most `A` and every coefficient of `y` at most `B` in absolute value, then every
coefficient of `x·y` is at most `N·A·B`. -/
theorem abs_negConv_le {x y : Fin N → ℤ} {A B : ℤ} (hx : ∀ i, |x i| ≤ A) (hy : ∀ j, |y j| ≤ B)
    (k : Fin N) : |negConv x y k| ≤ N * A * B := by
  unfold negConv
  rw [Finset.sum_apply]
  calc |∑ i : Fin N, (x i • negShift^[i] y) k|
      ≤ ∑ i : Fin N, |(x i • negShift^[i] y) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, A * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul (hx i) (abs_negShift_iterate_le hy i k) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hx i))
    _ = N * A * B := by simp [mul_assoc]

end FheSchemes
