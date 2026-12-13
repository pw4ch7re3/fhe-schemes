/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRing
import FheSchemes.Common.NegacyclicMul

/-!
# The infinity norm on `R_q` and the expansion factor `δ_R`

Facts about `Rq.infNorm` (`‖x‖_∞ = max_i |[x_i]_q|`) used by every noise analysis, and the
expansion factor of [KPZ21, §2]: "There exists a constant `δ_R` such that
`‖a·b‖_∞ ≤ δ_R ‖a‖_∞ ‖b‖_∞` for any `(a, b) ∈ R²`." [FV12, §2.1] defines the same constant
as `δ_R = sup {‖a·b‖ / (‖a‖·‖b‖)}`.

## Main results

* `NegacyclicRing.ext_coeff` : an element is determined by its `N` coefficients
  (from `NegacyclicRing.coeff_injective`).
* `natAbs_centered_le_natAbs` : `[x]_q` has the smallest absolute value among the integer
  lifts of `x`. Every bound below follows from it.
* `Rq.infNorm_le_of_coeff` : to bound `‖x‖_∞`, exhibit small integer lifts of its coefficients.
* `Rq.infNorm_add_le`, `Rq.infNorm_neg`, `Rq.infNorm_sub_le`, `Rq.infNorm_natCast_mul_le`.
* `Rq.ExpansionBound q N δ` : `δ` is an expansion factor for `R_q`.

*Modelling note.* [KPZ21] states `δ_R` for the integer ring `R = ℤ[X]/(X^N+1)`. We state it
directly on `R_q` with the centered norm. Since `[·]_q` minimises the absolute value, any `δ`
valid on `R` is valid on `R_q` (the product of the centered lifts is an integer lift of the
product), so the hypothesis is no stronger than the paper's. `δ` is a natural number; the
paper's worst-case value `δ_R = N` is one.
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

theorem ext_coeff [Nontrivial R] {x y : NegacyclicRing R N} (h : ∀ i, coeff x i = coeff y i) :
    x = y :=
  coeff_injective (funext h)

/-- Multiplying by a scalar `c ∈ R` (embedded as a constant) multiplies every coefficient. -/
lemma coeff_algebraMap_mul (c : R) (x : NegacyclicRing R N) (i : Fin N) :
    coeff (algebraMap R _ c * x) i = c * coeff x i := by
  rw [← Algebra.smul_def, map_smul]; rfl

lemma coeff_natCast_mul (c : ℕ) (x : NegacyclicRing R N) (i : Fin N) :
    coeff ((c : NegacyclicRing R N) * x) i = c * coeff x i := by
  rw [← map_natCast (algebraMap R (NegacyclicRing R N)), coeff_algebraMap_mul]

end NegacyclicRing

/-- **Lemma** (minimality of the centered representative). If `y ∈ ℤ` lifts `x ∈ ℤ_q`, then
`|[x]_q| ≤ |y|`. -/
lemma natAbs_centered_le_natAbs {q : ℕ} [NeZero q] {x : ZMod q} {y : ℤ}
    (h : (y : ZMod q) = x) : (centered x).natAbs ≤ y.natAbs :=
  ZMod.natAbs_min_of_le_div_two q _ _ (by rw [centered_cast, h]) (natAbs_centered_le x)

namespace Rq

open NegacyclicRing

variable {q N : ℕ} [NeZero N]

lemma infNorm_le_iff (x : Rq q N) (B : ℕ) :
    infNorm x ≤ B ↔ ∀ i, (centered (coeff x i)).natAbs ≤ B := by
  simp [infNorm, Finset.sup_le_iff]

/-- To bound `‖x‖_∞ ≤ B`, it suffices to give integer lifts of the coefficients of size `≤ B`. -/
lemma infNorm_le_of_coeff [NeZero q] {x : Rq q N} {B : ℕ} (y : Fin N → ℤ)
    (hy : ∀ i, (y i : ZMod q) = coeff x i) (hB : ∀ i, (y i).natAbs ≤ B) : infNorm x ≤ B :=
  (infNorm_le_iff x B).2 fun i => (natAbs_centered_le_natAbs (hy i)).trans (hB i)

lemma abs_centered_coeff_le (x : Rq q N) (i : Fin N) :
    |centered (coeff x i)| ≤ (infNorm x : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_coeff_le_infNorm x i

@[simp] lemma infNorm_zero : infNorm (0 : Rq q N) = 0 := by
  simp [infNorm, ZMod.valMinAbs_zero, centered]

/-- `‖a + b‖_∞ ≤ ‖a‖_∞ + ‖b‖_∞`. -/
lemma infNorm_add_le [NeZero q] (a b : Rq q N) : infNorm (a + b) ≤ infNorm a + infNorm b :=
  infNorm_le_of_coeff (fun i => centered (coeff a i) + centered (coeff b i))
    (fun i => by simp) fun i =>
      (Int.natAbs_add_le _ _).trans
        (add_le_add (natAbs_centered_coeff_le_infNorm a i) (natAbs_centered_coeff_le_infNorm b i))

/-- `‖-a‖_∞ = ‖a‖_∞`. -/
lemma infNorm_neg (a : Rq q N) : infNorm (-a) = infNorm a := by
  simp [infNorm, centered, ZMod.natAbs_valMinAbs_neg]

lemma infNorm_sub_le [NeZero q] (a b : Rq q N) : infNorm (a - b) ≤ infNorm a + infNorm b := by
  simpa [sub_eq_add_neg, infNorm_neg] using infNorm_add_le a (-b)

/-- `‖c·a‖_∞ ≤ c·‖a‖_∞` for a natural number `c`. -/
lemma infNorm_natCast_mul_le [NeZero q] (c : ℕ) (a : Rq q N) :
    infNorm ((c : Rq q N) * a) ≤ c * infNorm a :=
  infNorm_le_of_coeff (fun i => c * centered (coeff a i)) (fun i => by
      rw [NegacyclicRing.coeff_natCast_mul]; push_cast; simp)
    fun i => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (natAbs_centered_coeff_le_infNorm a i)

/-- **Definition** (expansion factor, [KPZ21, §2], [FV12, §2.1]). `δ` is an expansion factor
of `R_q` if `‖a·b‖_∞ ≤ δ·‖a‖_∞·‖b‖_∞` for all `a, b`. -/
def ExpansionBound (q N : ℕ) [NeZero N] (δ : ℕ) : Prop :=
  ∀ a b : Rq q N, infNorm (a * b) ≤ δ * infNorm a * infNorm b

/-- Every `x ∈ R_q` is `ofCoeffs` of the reductions of its centered coefficients. -/
lemma ofCoeffs_centered [Fact (1 < q)] (x : Rq q N) :
    ofCoeffs (fun i => ((centered (coeff x i) : ℤ) : ZMod q)) = x := by
  simp only [centered_cast]; exact ofCoeffs_coeff x

/-- **Theorem** (`δ_R = N` is an expansion factor, [KPZ21, §2]: "It is well-known that for
`R = ℤ[X]/(X^N + 1)`, `δ_R = N`"). Proved from the negacyclic convolution bound
`NegacyclicRing.abs_negConv_le`. -/
theorem expansionBound_N [NeZero q] [Fact (1 < q)] : ExpansionBound q N N := by
  intro a b
  set x : Fin N → ℤ := fun i => centered (coeff a i)
  set y : Fin N → ℤ := fun i => centered (coeff b i)
  have hab : a * b = ofCoeffs (fun k => ((negConv x y k : ℤ) : ZMod q)) := by
    conv_lhs => rw [← ofCoeffs_centered a, ← ofCoeffs_centered b]
    rw [ofCoeffs_mul]
    congr 1
    exact negConv_map (Int.castRingHom (ZMod q)) x y
  refine infNorm_le_of_coeff (fun k => negConv x y k) (fun k => by rw [hab, coeff_ofCoeffs]) ?_
  intro k
  have h := FheSchemes.abs_negConv_le (x := x) (y := y) (A := infNorm a) (B := infNorm b)
    (fun i => abs_centered_coeff_le a i) (fun j => abs_centered_coeff_le b j) k
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

end Rq

end FheSchemes
