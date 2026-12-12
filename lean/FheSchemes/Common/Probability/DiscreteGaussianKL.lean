/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# KL divergence of discrete Gaussians ([LMSS22, §3.2, Definition 16, Proposition 1])

[LMSS22, Definition 16]: "the discrete Gaussian of parameters `μ, σ` (written `N_ℤ(μ, σ²)`) is
the probability distribution supported on `ℤ` with p.m.f. `p(x) ∝ exp(−(x − μ)²/2σ²)`."

[LMSS22, Proposition 1] (citing Prop. 5 of Canonne–Kamath–Steinke):
`D(N_ℤ(μ, σ²) ‖ N_ℤ(ν, σ²)) = (ν − μ)²/(2σ²)` for `μ, ν ∈ ℤ`.

Proof: the normalizing constants agree (integer shifts permute `ℤ`), so the log-ratio is
`((x−ν)² − (x−μ)²)/(2σ²)`; after the shift `x = y + μ` its mean is
`(2(μ−ν)·E[y] + (μ−ν)²)/(2σ²)` and `E[y] = 0` by the symmetry `y ↦ −y`.

[LMSS22, Definition 17, Lemma 6]: the Gaussian mechanism `M_t(x) = N_ℤ(x, t²/(2ρ))` is
`ρ`-KL differentially private (Definition 14). We prove the one-dimensional case
(`gaussianMech_kldp`); the paper's `ℤⁿ` case adds these bounds coordinatewise by sub-additivity
of KL for independent coordinates, which is not formalized here.
-/

namespace FheSchemes.DiscreteGaussian

open Real

/-- `ρ_σ(y) = exp(−y²/(2σ²))`. -/
noncomputable def rho (σ : ℝ) (y : ℤ) : ℝ := exp (-(y : ℝ) ^ 2 / (2 * σ ^ 2))

/-- The normalizing constant `Σ_{y ∈ ℤ} ρ_σ(y)`. -/
noncomputable def normConst (σ : ℝ) : ℝ := ∑' y : ℤ, rho σ y

/-- **Definition** (discrete Gaussian `N_ℤ(μ, σ²)`, [LMSS22, Definition 16]). -/
noncomputable def pmf (σ : ℝ) (μ : ℤ) (x : ℤ) : ℝ := rho σ (x - μ) / normConst σ

/-- **Definition** (KL divergence of distributions on `ℤ`, [LMSS22, Definition 3]). -/
noncomputable def klDivZ (P Q : ℤ → ℝ) : ℝ := ∑' x, P x * log (P x / Q x)

variable {σ : ℝ}

lemma summable_pow_mul_rho (hσ : σ ≠ 0) (k : ℕ) :
    Summable fun y : ℤ => (y : ℝ) ^ k * rho σ y := by
  set c : ℝ := 1 / (2 * σ ^ 2) with hc'
  have hc : 0 < c := by positivity
  have hg : Summable fun y : ℤ => |(y : ℝ)| ^ k * exp (-c * |(y : ℝ)|) := by
    apply Summable.of_nat_of_neg
    · simpa using summable_pow_mul_exp_neg_nat_mul k hc
    · simpa using summable_pow_mul_exp_neg_nat_mul k hc
  refine Summable.of_norm_bounded hg fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, rho, abs_of_pos (exp_pos _)]
  gcongr
  have h1 : |(y : ℝ)| ≤ (y : ℝ) ^ 2 := by
    have := Int.le_self_sq |y|
    rw [sq_abs] at this
    exact_mod_cast (by simpa [abs_abs] using this : |y| ≤ y ^ 2)
  rw [neg_div, neg_mul, neg_le_neg_iff, hc', div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right
    (by positivity)]
  exact h1

lemma summable_rho (hσ : σ ≠ 0) : Summable (rho σ) := by
  simpa using summable_pow_mul_rho hσ 0

lemma normConst_pos (hσ : σ ≠ 0) : 0 < normConst σ :=
  (summable_rho hσ).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

lemma tsum_mul_rho : ∑' y : ℤ, (y : ℝ) * rho σ y = 0 := by
  have h := (Equiv.neg ℤ).tsum_eq fun y : ℤ => (y : ℝ) * rho σ y
  have hodd : ∀ y : ℤ, ((-y : ℤ) : ℝ) * rho σ (-y) = -((y : ℝ) * rho σ y) := fun y => by
    simp [rho]
  simp only [Equiv.neg_apply, hodd, tsum_neg] at h
  linarith

/-- **Theorem** ([LMSS22, Proposition 1]). -/
theorem klDivZ_pmf (hσ : σ ≠ 0) (μ ν : ℤ) :
    klDivZ (pmf σ μ) (pmf σ ν) = ((ν : ℝ) - μ) ^ 2 / (2 * σ ^ 2) := by
  have hZ := normConst_pos hσ
  set d : ℝ := (μ : ℝ) - ν
  set F : ℤ → ℝ := fun y => 1 / (normConst σ * (2 * σ ^ 2)) *
    (2 * d * ((y : ℝ) * rho σ y) + d ^ 2 * rho σ y) with hF
  have hterm : ∀ x : ℤ, pmf σ μ x * log (pmf σ μ x / pmf σ ν x) = F (x - μ) := fun x => by
    have hρ : ∀ y, 0 < rho σ y := fun _ => exp_pos _
    rw [pmf, pmf, div_div_div_cancel_right₀ hZ.ne', log_div (hρ _).ne' (hρ _).ne', rho, rho,
      log_exp, log_exp, hF]
    simp only [rho, d]
    push_cast
    field_simp
    ring
  have h1 : klDivZ (pmf σ μ) (pmf σ ν) = ∑' y, F y := by
    rw [klDivZ]
    simp only [hterm]
    exact (Equiv.subRight μ).tsum_eq F
  have hs0 := summable_rho hσ
  have hs1 : Summable fun y : ℤ => (y : ℝ) * rho σ y := by
    simpa using summable_pow_mul_rho hσ 1
  rw [h1, hF, tsum_mul_left, (hs1.mul_left _).tsum_add (hs0.mul_left _), tsum_mul_left,
    tsum_mul_left, tsum_mul_rho]
  change 1 / (normConst σ * (2 * σ ^ 2)) * (2 * d * 0 + d ^ 2 * normConst σ) = _
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  simp only [d]
  field_simp
  ring

/-- **Theorem** ([LMSS22, Lemma 6], `n = 1`). With `σ = t/√(2ρ)`, `|x − x'| ≤ t` implies
`D(M_t(x) ‖ M_t(x')) ≤ ρ`. -/
theorem gaussianMech_kldp {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (x x' : ℤ)
    (h : |((x : ℝ) - x')| ≤ t) :
    klDivZ (pmf (t / √(2 * ρ)) x) (pmf (t / √(2 * ρ)) x') ≤ ρ := by
  have hσ : t / √(2 * ρ) ≠ 0 := (div_pos ht (sqrt_pos.2 (by positivity))).ne'
  rw [klDivZ_pmf hσ, div_pow, sq_sqrt (by positivity)]
  have h2 : ((x' : ℝ) - x) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

end FheSchemes.DiscreteGaussian
