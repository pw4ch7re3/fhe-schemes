/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMap
import FheSchemes.Common.InfNorm

/-!
# Coefficient bounds in `α[X]/(X^N+1)` over an ordered ring

For noise analyses that leave `R_q` (BFV multiplication computes the tensor product in
`R = ℤ[X]/(X^N+1)` and scales it by `t/Q` in `ℚ[X]/(X^N+1)`, [KPZ21, §2.2.2, §3.1]) we bound
coefficients directly: `CoeffLe x b` means `|x_i| ≤ b` for every coefficient, i.e.
`‖x‖_∞ ≤ b`.

* `CoeffLe.add`, `CoeffLe.neg`, `CoeffLe.sub`, `CoeffLe.smul` : the norm is a norm;
* `CoeffLe.mul` : `‖x·y‖_∞ ≤ N·‖x‖_∞·‖y‖_∞` (the expansion factor `δ_R = N` of [KPZ21, §2],
  over any ordered ring; `abs_negConv_le` is the `ℤ` case);
* `CoeffLe.map_intCast` : bounds transfer along `ℤ → ℚ`.
-/

set_option linter.unusedSectionVars false

namespace FheSchemes

open NegacyclicRing

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {N : ℕ} [NeZero N]

/-- **Definition.** `‖x‖_∞ ≤ b`: every coefficient of `x` has absolute value at most `b`. -/
def CoeffLe (x : NegacyclicRing α N) (b : α) : Prop := ∀ i, |coeff x i| ≤ b

namespace CoeffLe

lemma nonneg {x : NegacyclicRing α N} {b : α} (h : CoeffLe x b) : 0 ≤ b :=
  (abs_nonneg _).trans (h ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

lemma mono {x : NegacyclicRing α N} {b c : α} (h : CoeffLe x b) (hbc : b ≤ c) : CoeffLe x c :=
  fun i => (h i).trans hbc

lemma zero : CoeffLe (0 : NegacyclicRing α N) 0 := fun i => by simp

lemma add {x y : NegacyclicRing α N} {a b : α} (hx : CoeffLe x a) (hy : CoeffLe y b) :
    CoeffLe (x + y) (a + b) := fun i => by
  rw [map_add, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

lemma neg {x : NegacyclicRing α N} {a : α} (hx : CoeffLe x a) : CoeffLe (-x) a := fun i => by
  rw [map_neg, Pi.neg_apply, abs_neg]; exact hx i

lemma sub {x y : NegacyclicRing α N} {a b : α} (hx : CoeffLe x a) (hy : CoeffLe y b) :
    CoeffLe (x - y) (a + b) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- Multiplication by a constant `c ∈ α`. -/
lemma smul {x : NegacyclicRing α N} {a : α} (hx : CoeffLe x a) (c : α) :
    CoeffLe (algebraMap α _ c * x) (|c| * a) := fun i => by
  rw [coeff_algebraMap_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg c)

lemma abs_negShift_le {y : Fin N → α} {B : α} (hy : ∀ j, |y j| ≤ B) (k : Fin N) :
    |negShift y k| ≤ B := by
  unfold negShift; split_ifs <;> simp [hy]

lemma abs_negShift_iterate_le {y : Fin N → α} {B : α} (hy : ∀ j, |y j| ≤ B) (i : ℕ)
    (k : Fin N) : |negShift^[i] y k| ≤ B := by
  induction i generalizing k with
  | zero => exact hy k
  | succ i ih => rw [Function.iterate_succ_apply']; exact abs_negShift_le ih k

/-- `|(x·y)_k| ≤ N·A·B` for coefficient vectors (the argument of `abs_negConv_le`, over any
ordered ring). -/
lemma abs_negConv_le' {x y : Fin N → α} {A B : α} (hx : ∀ i, |x i| ≤ A) (hy : ∀ j, |y j| ≤ B)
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

lemma coeff_mul (x y : NegacyclicRing α N) :
    coeff (x * y) = negConv (coeff x) (coeff y) := by
  conv_lhs => rw [← ofCoeffs_coeff x, ← ofCoeffs_coeff y, ofCoeffs_mul]
  exact coeff_ofCoeffs _

/-- **Lemma** (`δ_R = N`, [KPZ21, §2]). -/
lemma mul {x y : NegacyclicRing α N} {a b : α} (hx : CoeffLe x a)
    (hy : CoeffLe y b) : CoeffLe (x * y) (N * a * b) := fun k => by
  rw [coeff_mul]; exact abs_negConv_le' hx hy k

/-- Bounds transfer along `ℤ → ℚ`. -/
lemma map_intCast {x : NegacyclicRing ℤ N} {b : ℤ} (hx : CoeffLe x b) :
    CoeffLe (map (Int.castRingHom ℚ) x) (b : ℚ) := fun i => by
  rw [coeff_map, eq_intCast, ← Int.cast_abs]; exact_mod_cast hx i

end CoeffLe

end FheSchemes
