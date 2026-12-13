/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Error growth of repeated squaring ([CHKKS18, §3.2])

[CHKKS18, §3.2] evaluate `Δ·exp(iθ)` on a wide range from an approximation on a small range by
repeated squaring `P_{j+1} = Δ⁻¹·P_j²` ("double-angle formula"), and state that "the error
bound is almost doubled after each squaring" (`(exp(iθ) ± ε)² ≈ exp(2iθ) ± 2ε`).

We make this exact: with relative error `e` (`‖P − E‖ ≤ eΔ`, `‖E‖ = Δ`), one squaring gives
relative error `(1 + e)² − 1 = 2e + e²`, so after `r` squarings the relative error is at most
`(1 + e)^{2^r} − 1` (`norm_sqIter_sub_le`). [CHKKS18] keep only the first-order term `2^r e`.
-/

namespace FheSchemes.Approx

/-- **Algorithm** (`r` rescaled squarings `P ↦ Δ⁻¹ P²`, [CHKKS18, §3.2 step 2]). -/
noncomputable def sqIter (Δ : ℝ) : ℕ → ℂ → ℂ
  | 0, P => P
  | r + 1, P => sqIter Δ r (P ^ 2 / (Δ : ℂ))

/-- One squaring: relative error `e ↦ (1 + e)² − 1`, and `‖E²/Δ‖ = Δ`. -/
lemma norm_sq_div_sub_le {P E : ℂ} {Δ e : ℝ} (hΔ : 0 < Δ) (hE : ‖E‖ = Δ) (he : 0 ≤ e)
    (h : ‖P - E‖ ≤ e * Δ) :
    ‖P ^ 2 / (Δ : ℂ) - E ^ 2 / (Δ : ℂ)‖ ≤ ((1 + e) ^ 2 - 1) * Δ ∧ ‖E ^ 2 / (Δ : ℂ)‖ = Δ := by
  have hΔc : ‖(Δ : ℂ)‖ = Δ := by simp [abs_of_pos hΔ]
  constructor
  · rw [← sub_div, norm_div, hΔc, div_le_iff₀ hΔ,
      show P ^ 2 - E ^ 2 = (P - E) * ((P - E) + 2 * E) by ring, norm_mul]
    have h2 : ‖(P - E) + 2 * E‖ ≤ e * Δ + 2 * Δ := by
      calc _ ≤ ‖P - E‖ + ‖2 * E‖ := norm_add_le _ _
        _ ≤ e * Δ + 2 * Δ := by rw [norm_mul, hE]; norm_num; linarith
    calc ‖P - E‖ * ‖(P - E) + 2 * E‖ ≤ (e * Δ) * (e * Δ + 2 * Δ) :=
          mul_le_mul h h2 (norm_nonneg _) (by positivity)
      _ = ((1 + e) ^ 2 - 1) * Δ * Δ := by ring
  · rw [norm_div, norm_pow, hE, hΔc]; field_simp

/-- **Theorem** (error after `r` squarings, [CHKKS18, §3.2]). If `‖P − E‖ ≤ eΔ` and `‖E‖ = Δ`,
then `‖sqIter r P − sqIter r E‖ ≤ ((1 + e)^{2^r} − 1)Δ`. -/
theorem norm_sqIter_sub_le {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ (r : ℕ) {P E : ℂ} {e : ℝ}, ‖E‖ = Δ → 0 ≤ e → ‖P - E‖ ≤ e * Δ →
      ‖sqIter Δ r P - sqIter Δ r E‖ ≤ ((1 + e) ^ (2 ^ r) - 1) * Δ
  | 0, P, E, e, _, _, h => by simpa [sqIter] using h
  | r + 1, P, E, e, hE, he, h => by
    obtain ⟨h1, h2⟩ := norm_sq_div_sub_le hΔ hE he h
    have he' : 0 ≤ (1 + e) ^ 2 - 1 := by nlinarith
    have := norm_sqIter_sub_le hΔ r h2 he' h1
    simp only [sqIter]
    rwa [add_sub_cancel, ← pow_mul, ← pow_succ'] at this

/-- `sqIter` on the exact values: `Δ·exp(z) ↦ Δ·exp(2^r z)`. -/
lemma sqIter_exp {Δ : ℝ} (hΔ : Δ ≠ 0) : ∀ (r : ℕ) (z : ℂ),
    sqIter Δ r ((Δ : ℂ) * Complex.exp z) = (Δ : ℂ) * Complex.exp (2 ^ r * z)
  | 0, z => by simp [sqIter]
  | r + 1, z => by
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
    have : ((Δ : ℂ) * Complex.exp z) ^ 2 / (Δ : ℂ) = (Δ : ℂ) * Complex.exp (2 * z) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; field_simp
    simp only [sqIter, this, sqIter_exp hΔ r]
    congr 2; ring

end FheSchemes.Approx
