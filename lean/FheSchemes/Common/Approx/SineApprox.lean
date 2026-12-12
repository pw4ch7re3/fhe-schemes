/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Approximating the modular reduction by a scaled sine ([CHKKS18, §3.1])

[CHKKS18, §3.1]: for `t = qI + m` with `I ∈ ℤ`, `|m| ≪ q`, the reduction `[t]_q = m` is
approximated by `S(t) = (q/2π) sin(2πt/q)`, with
`|[t]_q − S(t)| = (q/2π)|2πm/q − sin(2πm/q)| ≤ (q/2π)·|2πm/q|³/3!`.
-/

namespace FheSchemes.Approx

open Real

/-- **Definition** (the scaled sine `S(t) = (q/2π) sin(2πt/q)`, [CHKKS18, §3.1]). -/
noncomputable def scaledSin (q t : ℝ) : ℝ := q / (2 * π) * sin (2 * π * t / q)

/-- **Lemma** ([CHKKS18, §3.1]). -/
theorem abs_scaledSin_sub_le {q : ℝ} (hq : 0 < q) (I : ℤ) (m : ℝ) :
    |scaledSin q (q * I + m) - m| ≤ q / (2 * π) * (|2 * π * m / q| ^ 3 / 6) := by
  have hq' : q ≠ 0 := hq.ne'
  have hp : 0 < q / (2 * π) := by positivity
  have harg : 2 * π * (q * I + m) / q = 2 * π * m / q + I * (2 * π) := by field_simp; ring
  have hm : m = q / (2 * π) * (2 * π * m / q) := by field_simp
  rw [scaledSin, harg, sin_add_int_mul_two_pi, hm, ← mul_sub, abs_mul, abs_of_pos hp,
    ← hm, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_sin_le _) hp.le

end FheSchemes.Approx
