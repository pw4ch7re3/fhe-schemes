/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Double-angle formula of cosine ([HK20, §4.3])

[HK20, §4.3] scale the input down by `2^r`, approximate `cos` there, and recover the value at the
original point with `r` applications of `cos 2θ = 2cos²θ − 1` (footnote 8: unlike the sine
version of [CHKKS18] this needs only `cos`). [HK20] measure the resulting error experimentally
(Table 3). Here we prove the worst-case propagation: one step maps an absolute error `e` to
`2e(2 + e)` (`abs_cosStep_sub_le`), hence `r` steps give `cosErr r e` (`abs_cosIter_sub_le`).
To first order this is `4^r e`.
-/

namespace FheSchemes.Approx

open Real

/-- **Algorithm** ([HK20, §4.3]): `r` applications of `c ↦ 2c² − 1`. -/
def cosIter : ℕ → ℝ → ℝ
  | 0, c => c
  | r + 1, c => cosIter r (2 * c ^ 2 - 1)

/-- Error after `r` double-angle steps: `e ↦ 2e(2 + e)`, iterated. -/
def cosErr : ℕ → ℝ → ℝ
  | 0, e => e
  | r + 1, e => cosErr r (2 * e * (2 + e))

/-- On exact values, `cosIter r (cos θ) = cos (2^r θ)`. -/
theorem cosIter_cos : ∀ (r : ℕ) (θ : ℝ), cosIter r (cos θ) = cos (2 ^ r * θ)
  | 0, θ => by simp [cosIter]
  | r + 1, θ => by
    rw [cosIter, show 2 * cos θ ^ 2 - 1 = cos (2 * θ) by rw [cos_two_mul],
      cosIter_cos r, pow_succ, mul_assoc]

/-- One double-angle step: `|c − cos θ| ≤ e ⇒ |2c² − 1 − cos 2θ| ≤ 2e(2 + e)`. -/
lemma abs_cosStep_sub_le {c θ e : ℝ} (h : |c - cos θ| ≤ e) :
    |(2 * c ^ 2 - 1) - cos (2 * θ)| ≤ 2 * e * (2 + e) := by
  rw [cos_two_mul, show 2 * c ^ 2 - 1 - (2 * cos θ ^ 2 - 1) = 2 * (c - cos θ) * ((c - cos θ) +
    2 * cos θ) by ring, abs_mul, abs_mul]
  have h2 : |(c - cos θ) + 2 * cos θ| ≤ e + 2 := by
    calc _ ≤ |c - cos θ| + |2 * cos θ| := abs_add_le _ _
      _ ≤ e + 2 := by
        rw [abs_mul, abs_two]
        linarith [abs_cos_le_one θ]
  have he : 0 ≤ e := (abs_nonneg _).trans h
  calc |(2 : ℝ)| * |c - cos θ| * |(c - cos θ) + 2 * cos θ| ≤ 2 * e * (e + 2) := by
        rw [abs_two, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h h2 (abs_nonneg _) he) (by norm_num)
    _ = 2 * e * (2 + e) := by ring

/-- **Theorem** (error of the double-angle stage, [HK20, §4.3]). -/
theorem abs_cosIter_sub_le (r : ℕ) {c θ e : ℝ} (h : |c - cos θ| ≤ e) :
    |cosIter r c - cos (2 ^ r * θ)| ≤ cosErr r e := by
  induction r generalizing c θ e with
  | zero => simpa [cosIter, cosErr] using h
  | succ r ih =>
    have h' := ih (abs_cosStep_sub_le h)
    have hθ : (2 : ℝ) ^ r * (2 * θ) = 2 ^ (r + 1) * θ := by ring
    simp only [cosIter, cosErr]
    rwa [hθ] at h'

/-- `cosErr r` is monotone on `[0, ∞)`. -/
lemma cosErr_mono (r : ℕ) {e e' : ℝ} (he : 0 ≤ e) (hee : e ≤ e') : cosErr r e ≤ cosErr r e' := by
  induction r generalizing e e' with
  | zero => simpa [cosErr] using hee
  | succ r ih =>
    simp only [cosErr]
    exact ih (by positivity) (by nlinarith)

end FheSchemes.Approx
