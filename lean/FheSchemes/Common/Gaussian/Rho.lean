/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.PiTsum

/-!
# The Gaussian function and one-dimensional Poisson summation

[SS11, §1 (Notation)]: "The standard `n`-dimensional Gaussian function … with center `0` and
variance `σ` … will be denoted by `ρ_σ(x)`, i.e., `ρ_σ(x) = exp(−π‖x‖²/σ²)`." For a lattice
`L`, `ρ_{σ,c}(L) = Σ_{b ∈ L} ρ_σ(b − c)` ([SS11, §2.1]).

* `rho σ x = exp(−π‖x‖²/σ²)` on `ℝ^N` and `rho1` on `ℝ`; `rho_eq_prod`: `ρ_σ` on `ℝ^N` is the
  product of the one-dimensional `ρ_σ` of the coordinates.
* `poisson_rho1` (Poisson summation for the Gaussian, from Mathlib's
  `Complex.tsum_exp_neg_quadratic`): `Σ_{k ∈ ℤ} ρ_σ(k + a) = σ·Σ_{n ∈ ℤ} ρ_{1/σ}(n)·e^{2πina}`.
  This is the one-dimensional case of the identity `ρ_{σ,c}(L) = (σⁿ/det L)·Σ_{w ∈ L̂} ρ_{1/σ}(w)
  e^{−2πi⟨w,c⟩}` on which [SS11, Lemma 2.2] ([MR04, proof of Lemma 4.4]) rests.
-/

namespace FheSchemes.Gaussian

open Real Complex

/-- **Definition** ([SS11, §1]). `ρ_σ(x) = exp(−π‖x‖²/σ²)` on `ℝ^N`, Euclidean norm. -/
noncomputable def rho {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-π * (∑ i, x i ^ 2) / σ ^ 2)

/-- **Definition.** The one-dimensional Gaussian function `ρ_σ(x) = exp(−πx²/σ²)`. -/
noncomputable def rho1 (σ x : ℝ) : ℝ := Real.exp (-π * x ^ 2 / σ ^ 2)

lemma rho1_pos (σ x : ℝ) : 0 < rho1 σ x := Real.exp_pos _

lemma rho1_nonneg (σ x : ℝ) : 0 ≤ rho1 σ x := (rho1_pos σ x).le

lemma rho1_neg (σ x : ℝ) : rho1 σ (-x) = rho1 σ x := by simp [rho1]

lemma rho1_zero (σ : ℝ) : rho1 σ 0 = 1 := by simp [rho1]

lemma rho1_le_one (σ x : ℝ) : rho1 σ x ≤ 1 := by
  rw [rho1, Real.exp_le_one_iff, neg_mul, neg_div]
  exact neg_nonpos.mpr (by positivity)

/-- `ρ_σ(x/s) = ρ_{sσ}(x)`. -/
lemma rho1_div (σ s x : ℝ) (hs : s ≠ 0) : rho1 σ (x / s) = rho1 (s * σ) x := by
  simp only [rho1]; congr 1; field_simp

/-- `ρ_σ` on `ℝ^N` is the product of the coordinate Gaussians. -/
lemma rho_eq_prod {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : rho σ x = ∏ i, rho1 σ (x i) := by
  simp only [rho, rho1]
  rw [← Real.exp_sum]; congr 1
  rw [Finset.mul_sum, Finset.sum_div]

lemma rho_pos {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : 0 < rho σ x := Real.exp_pos _

lemma rho_zero {N : ℕ} (σ : ℝ) : rho σ (0 : Fin N → ℝ) = 1 := by simp [rho]

/-- The integer translates of a Gaussian are summable. -/
lemma summable_rho1_int {σ : ℝ} (hσ : σ ≠ 0) (a : ℝ) : Summable fun k : ℤ => rho1 σ (k + a) := by
  have h := HurwitzKernelBounds.summable_f_int 0 a (t := 1 / σ ^ 2) (by positivity)
  refine h.congr fun k => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, rho1]
  congr 1; ring

lemma summable_rho1_int' {σ : ℝ} (hσ : σ ≠ 0) : Summable fun k : ℤ => rho1 σ k := by
  simpa using summable_rho1_int hσ 0

/-- **Lemma** (Poisson summation for the Gaussian, [MR04, Lemma 2.8] in dimension one):
`Σ_{k ∈ ℤ} ρ_σ(k + a) = σ·Σ_{n ∈ ℤ} ρ_{1/σ}(n)·e^{2πina}`. -/
theorem poisson_rho1 {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∑' k : ℤ, ((rho1 σ (k + a) : ℝ) : ℂ)
      = σ * ∑' n : ℤ, ((rho1 σ⁻¹ n : ℝ) : ℂ) * cexp (2 * π * I * n * a) := by
  have hA : 0 < (((σ ^ 2)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic hA (((-(a / σ ^ 2)) : ℝ) : ℂ)
  have hsq : ((((σ ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((σ⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq hσ.le]
  rw [hsq] at h
  have hl : ∀ k : ℤ, ((rho1 σ (k + a) : ℝ) : ℂ)
      = cexp (-(π * a ^ 2 / σ ^ 2 : ℝ)) * cexp (-π * (((σ ^ 2)⁻¹ : ℝ) : ℂ) * (k : ℂ) ^ 2
          + 2 * π * (((-(a / σ ^ 2)) : ℝ) : ℂ) * k) := fun k => by
    rw [rho1, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hr : ∀ n : ℤ, cexp (-(π * a ^ 2 / σ ^ 2 : ℝ))
        * cexp (-π / (((σ ^ 2)⁻¹ : ℝ) : ℂ) * ((n : ℂ) + I * (((-(a / σ ^ 2)) : ℝ) : ℂ)) ^ 2)
      = ((rho1 σ⁻¹ n : ℝ) : ℂ) * cexp (2 * π * I * n * a) := fun n => by
    rw [rho1, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  rw [tsum_congr hl, tsum_mul_left, h, ← tsum_congr hr, tsum_mul_left]
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  push_cast
  field_simp

end FheSchemes.Gaussian
