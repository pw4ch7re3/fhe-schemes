/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Approx.ExpTaylor
import FheSchemes.Common.Approx.DoubleAngle
import FheSchemes.Common.Approx.SineApprox

/-!
# Approximate modular reduction of CKKS bootstrapping ([CHKKS18, §3])

The decryption structure of a CKKS ciphertext after `ModRaise` is `t = qI + m` with `|I| < K`
([CHKKS18, §3.1]); bootstrapping evaluates an approximation of `[t]_q = m`. [CHKKS18, §3.2]:

1. `P₀(t) = Δ · Σ_{k≤d₀} (1/k!)(2πit/(2^r q))^k`;
2. `P_{j+1}(t) = Δ⁻¹ · P_j(t)²` for `j < r`;
3. return `P_r(t) ≈ E(t) = Δ·exp(2πit/q)`,

and the scaled sine `S(t) = (q/2π)·Im(E(t))/Δ` is extracted by conjugation
(`2i sin θ = exp(iθ) − exp(−iθ)`, [CHKKS18, §3.2, §5.1]).

This file states the algorithm on plaintext values (the slot-wise function evaluated
homomorphically) and proves its accuracy:

* `norm_evalExp_sub_le`: `‖P_r(t) − Δ·exp(2πit/q)‖ ≤ ((1 + e₀)^{2^r} − 1)Δ` with
  `e₀ = |2πt/(2^r q)|^{d₀+1}/(d₀+1)!` ([CHKKS18, §3.2]; the paper's first-order bound is
  `Δ·2^r·e₀`);
* `abs_evalModSin_sub_le`: for `t = qI + m`,
  `|(q/2πΔ)·Im P_r(t) − m| ≤ (q/2π)(|2πm/q|³/6) + (q/2π)((1 + e₀)^{2^r} − 1)`.

The homomorphic evaluation errors (rescaling, key switching) of the squaring stage are added
on top of this in `EvalModHom` (`abs_evalMod_hom_sub_le`).
-/

namespace FheSchemes.CKKS.Bootstrapping

open Complex FheSchemes.Approx

/-- **Algorithm** ([CHKKS18, §3.2 step 1]): the scaled Taylor polynomial of degree `d₀`. -/
noncomputable def evalExpInit (Δ : ℝ) (d₀ r : ℕ) (q t : ℝ) : ℂ :=
  (Δ : ℂ) * expTaylor (d₀ + 1) (((2 * Real.pi * t / (2 ^ r * q) : ℝ) : ℂ) * I)

/-- **Algorithm** ([CHKKS18, §3.2 steps 1–3]): `P_r(t)`. -/
noncomputable def evalExp (Δ : ℝ) (d₀ r : ℕ) (q t : ℝ) : ℂ :=
  sqIter Δ r (evalExpInit Δ d₀ r q t)

/-- **Algorithm** ([CHKKS18, §3.2, §5.1]): the sine part, rescaled to approximate `[t]_q`. -/
noncomputable def evalModSin (Δ : ℝ) (d₀ r : ℕ) (q t : ℝ) : ℝ :=
  q / (2 * Real.pi * Δ) * (evalExp Δ d₀ r q t).im

/-- The initial relative error `e₀ = |2πt/(2^r q)|^{d₀+1}/(d₀+1)!`. -/
noncomputable def initErr (d₀ r : ℕ) (q t : ℝ) : ℝ :=
  |2 * Real.pi * t / (2 ^ r * q)| ^ (d₀ + 1) / (d₀ + 1).factorial

/-- **Theorem** ([CHKKS18, §3.2], error of `P_r`). -/
theorem norm_evalExp_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (d₀ r : ℕ) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖evalExp Δ d₀ r q t - (Δ : ℂ) * exp (((2 * Real.pi * t / q : ℝ) : ℂ) * I)‖ ≤
      ((1 + initErr d₀ r q t) ^ (2 ^ r) - 1) * Δ := by
  set y : ℝ := 2 * Real.pi * t / (2 ^ r * q)
  have hE : ‖(Δ : ℂ) * exp ((y : ℂ) * I)‖ = Δ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp [abs_of_pos hΔ]
  have h0 : ‖evalExpInit Δ d₀ r q t - (Δ : ℂ) * exp ((y : ℂ) * I)‖ ≤ initErr d₀ r q t * Δ := by
    rw [evalExpInit, ← mul_sub, norm_mul, norm_sub_rev]
    have := norm_exp_mul_I_sub_expTaylor (d₀ + 1) y
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this hΔ.le
  have he0 : 0 ≤ initErr d₀ r q t := by unfold initErr; positivity
  have := norm_sqIter_sub_le hΔ r hE he0 h0
  rw [sqIter_exp hΔ.ne'] at this
  have hy : (2 : ℂ) ^ r * ((y : ℂ) * I) = (((2 * Real.pi * t / q : ℝ) : ℂ) * I) := by
    simp only [y]; push_cast; field_simp
  rwa [hy] at this

/-- **Theorem** ([CHKKS18, §3.1–3.2], accuracy of the approximate modular reduction). -/
theorem abs_evalModSin_sub_le {Δ : ℝ} (hΔ : 0 < Δ) (d₀ r : ℕ) {q : ℝ} (hq : 0 < q) (I' : ℤ)
    (m : ℝ) :
    |evalModSin Δ d₀ r q (q * I' + m) - m| ≤
      q / (2 * Real.pi) * (|2 * Real.pi * m / q| ^ 3 / 6) +
        q / (2 * Real.pi) * ((1 + initErr d₀ r q (q * I' + m)) ^ (2 ^ r) - 1) := by
  set t := q * I' + m
  have h1 := norm_evalExp_sub_le hΔ d₀ r hq t
  have h2 := abs_scaledSin_sub_le hq I' m
  have hc : 0 < q / (2 * Real.pi) := by positivity
  set D := evalExp Δ d₀ r q t - (Δ : ℂ) * exp (((2 * Real.pi * t / q : ℝ) : ℂ) * I)
  have him : (evalExp Δ d₀ r q t).im = Δ * Real.sin (2 * Real.pi * t / q) + D.im := by
    have : evalExp Δ d₀ r q t = (Δ : ℂ) * exp (((2 * Real.pi * t / q : ℝ) : ℂ) * I) + D := by
      simp [D]
    rw [this, add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsplit : evalModSin Δ d₀ r q t - m =
      (scaledSin q t - m) + q / (2 * Real.pi) * (D.im / Δ) := by
    rw [evalModSin, him, scaledSin]; field_simp; ring
  have hD : |D.im / Δ| ≤ (1 + initErr d₀ r q t) ^ (2 ^ r) - 1 := by
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    exact (abs_im_le_norm D).trans h1
  rw [hsplit]
  calc |scaledSin q t - m + q / (2 * Real.pi) * (D.im / Δ)|
      ≤ |scaledSin q t - m| + |q / (2 * Real.pi) * (D.im / Δ)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hc]
      exact add_le_add h2 (mul_le_mul_of_nonneg_left hD hc.le)

end FheSchemes.CKKS.Bootstrapping
