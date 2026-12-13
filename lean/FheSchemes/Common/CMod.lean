/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# Centered reduction of a real (or rational) number

[CS15, §1, Notation]: "Given `x, p ∈ ℝ`, we let `[x]_p` denote the unique number in
`(−p/2, p/2]` that is congruent to `x` modulo `p`." For integers this is `centered`
(`FheSchemes.Common.Centered`); here `x` and `p` live in an ordered field with a floor
(we use `ℚ`, as [CS15] says reals are manipulated through finite-precision approximations).

`cmod x p = x − p·⌈x/p − 1/2⌉`.
-/

namespace FheSchemes

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-- **Definition** (`[x]_p`, [CS15, §1]). -/
def cmod (x p : α) : α := x - p * ⌈x / p - 1 / 2⌉

/-- `[x]_p ∈ (−p/2, p/2]`. -/
theorem cmod_mem {p : α} (hp : 0 < p) (x : α) : -(p / 2) < cmod x p ∧ cmod x p ≤ p / 2 := by
  have h1 := Int.ceil_lt_add_one (x / p - 1 / 2)
  have h2 := Int.le_ceil (x / p - 1 / 2)
  have hx : x = p * (x / p) := by field_simp
  unfold cmod
  constructor
  · have := mul_lt_mul_of_pos_left h1 hp
    nlinarith
  · have := mul_le_mul_of_nonneg_left h2 hp.le
    nlinarith

lemma abs_cmod_le {p : α} (hp : 0 < p) (x : α) : |cmod x p| ≤ p / 2 := by
  obtain ⟨h1, h2⟩ := cmod_mem hp x
  exact abs_le.mpr ⟨h1.le, h2⟩

omit [IsStrictOrderedRing α] in
/-- `[x]_p ≡ x (mod p)`. -/
lemma cmod_eq_sub (x p : α) : ∃ k : ℤ, cmod x p = x - p * k := ⟨_, rfl⟩

/-- `[x]_p = x` for `x ∈ (−p/2, p/2]`. -/
theorem cmod_eq_self {p x : α} (hp : 0 < p) (h1 : -(p / 2) < x) (h2 : x ≤ p / 2) :
    cmod x p = x := by
  unfold cmod
  have : ⌈x / p - 1 / 2⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; push_cast; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp]; push_cast; linarith
  rw [this]; simp

end FheSchemes
