/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# Rounding to the nearest integer

`round x = ⌊x + 1/2⌋` (Mathlib's `round`), written `⌊x⌉` ("rounding to the nearest integer")
in [FV12, §2.1]. Ties `k + 1/2` round up; no lemma below depends on how ties are broken.

The only fact the decryption lemmas need: adding a perturbation of size `< 1/2` to an
integer does not change the rounded value.
-/

namespace FheSchemes

/-- If `|δ| < 1/2` then `round (n + δ) = n`. -/
theorem round_intCast_add_of_abs_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (n : ℤ) {δ : α} (hδ : |δ| < 1 / 2) : round ((n : α) + δ) = n := by
  rw [round_intCast_add, add_eq_left, round_eq, Int.floor_eq_iff]
  obtain ⟨h1, h2⟩ := abs_lt.mp hδ
  constructor <;> push_cast <;> linarith

end FheSchemes
