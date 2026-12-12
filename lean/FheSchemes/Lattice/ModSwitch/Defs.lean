/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Basic

/-!
# Modulus switching: `Scale` ([BGV12, Definition 6])

**[BGV12, Definition 6] (Scale).** "For integer vector `x` and integers `q > p > m`, we define
`x' ← Scale(x, q, p, r)` to be the `R`-vector closest to `(p/q)·x` that satisfies
`x' = x mod r`."

The proof of [BGV12, Lemma 4] only uses two properties of `x'`: `x' ≡ x (mod r)` and
`‖x'[j] - (p/q)·x[j]‖ ≤ r/2` for each entry. We record these as `IsScale`, so that any
rounding rule with these properties (the closest vector, or the GHS-style correction used
by later papers) is covered, and give one concrete algorithm `scale`. This file treats
integer vectors (`R = ℤ`, `d = 1` in the paper); ring elements are handled coefficient-wise.
-/

namespace FheSchemes.ModSwitch

variable {n : ℕ}

/-- **Definition** (specification of `Scale`, [BGV12, Definition 6 and Lemma 4, proof]).
`c'` is congruent to `c` modulo `r` and each entry is within `r/2` of `(p/q)·c`. -/
def IsScale (q p r : ℕ) (c c' : Fin n → ℤ) : Prop :=
  (∀ j, (r : ℤ) ∣ c' j - c j) ∧ ∀ j, |(c' j : ℝ) - p / q * c j| ≤ r / 2

/-- **Algorithm** (`Scale`, [BGV12, Definition 6]). Move each entry of `c` by the multiple of
`r` that brings it closest to `(p/q)·c`: `c'_j = c_j + r·⌊((p/q)c_j - c_j)/r⌉`. -/
noncomputable def scale (q p r : ℕ) (c : Fin n → ℤ) : Fin n → ℤ :=
  fun j => c j + r * round (((p : ℝ) / q * c j - c j) / r)

/-- **Theorem.** `scale` meets the specification. -/
theorem scale_isScale (q p r : ℕ) (hr : 0 < r) (c : Fin n → ℤ) :
    IsScale q p r c (scale q p r c) := by
  refine ⟨fun j => ⟨round (((p : ℝ) / q * c j - c j) / r), by simp [scale]⟩, fun j => ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set y : ℝ := ((p : ℝ) / q * c j - c j) / r
  have h := abs_sub_round y
  have e : ((scale q p r c j : ℤ) : ℝ) - p / q * c j = r * ((round y : ℝ) - y) := by
    simp only [scale, y]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos hr', abs_sub_comm]
  nlinarith

end FheSchemes.ModSwitch
