/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussians of parameter `s` and their periodization

[CS15, §1, Notation]: "For a parameter `s > 0`, we let `D_s` denote the (continuous) Gaussian
distribution of parameter `s`, i.e., the law over `ℝ` with density function
`x ↦ exp(−πx²/s²)/s`."

The single analytic fact behind [CS15, Appendix A, Lemmas 10–14] is that the periodization
`Σ_{k ∈ ℤ} ρ_s(x + k)` of `ρ_s(x) = exp(−πx²/s²)` is `s·(1 + δ)` with
`|δ| ≤ θ(s) := Σ_{n ≠ 0} exp(−πs²n²)`, uniformly in `x`; this is Poisson summation
(`Complex.tsum_exp_neg_quadratic`), and it is the content of [MR07, Lemma 4.1] (smoothing
parameter of `ℤ`) used in [CS15].

## Main definitions

* `gRho s x = exp(−π x²/s²)`.
* `gaussD s`: `D_s`, as Mathlib's `gaussianReal 0 (s²/(2π))`.
* `gTheta s = Σ_{n ∈ ℤ} exp(−π s² n²) − 1`.

## Main results

* `gaussD_eq_withDensity`: `D_s` has density `ρ_s(x)/s`.
* `tsum_gRho_eq`: Poisson summation for the periodization.
* `abs_tsum_gRho_sub_le`: `|Σ_k ρ_s(x + k) − s| ≤ s·θ(s)`.
* `gTheta_le`: `θ(s) ≤ 2e^{−πs²}/(1 − e^{−πs²})`.
-/

namespace FheSchemes

open Real MeasureTheory ProbabilityTheory

/-- **Definition.** `ρ_s(x) = exp(−π x² / s²)`. -/
noncomputable def gRho (s x : ℝ) : ℝ := exp (-π * x ^ 2 / s ^ 2)

lemma gRho_pos (s x : ℝ) : 0 < gRho s x := exp_pos _

lemma gRho_le_one (s x : ℝ) : gRho s x ≤ 1 := by
  unfold gRho; rw [exp_le_one_iff]
  have : 0 ≤ π * x ^ 2 / s ^ 2 := by positivity
  linarith [show -π * x ^ 2 / s ^ 2 = -(π * x ^ 2 / s ^ 2) by ring]

lemma measurable_gRho (s : ℝ) : Measurable (gRho s) := by unfold gRho; fun_prop

/-- **Definition** (`D_s`, [CS15, §1]). -/
noncomputable def gaussD (s : ℝ) : Measure ℝ := gaussianReal 0 (s ^ 2 / (2 * π)).toNNReal

instance (s : ℝ) : IsProbabilityMeasure (gaussD s) := by unfold gaussD; infer_instance

lemma gaussianPDFReal_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    gaussianPDFReal 0 (s ^ 2 / (2 * π)).toNNReal x = gRho s x / s := by
  have hv : ((s ^ 2 / (2 * π)).toNNReal : ℝ) = s ^ 2 / (2 * π) :=
    Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, hv, gRho]
  have h1 : 2 * π * (s ^ 2 / (2 * π)) = s ^ 2 := by field_simp
  rw [h1, Real.sqrt_sq hs.le, sub_zero]
  have : -x ^ 2 / (2 * (s ^ 2 / (2 * π))) = -π * x ^ 2 / s ^ 2 := by field_simp
  rw [this, div_eq_inv_mul (exp _)]

/-- **Theorem.** `D_s` has density `x ↦ ρ_s(x)/s` ([CS15, §1]). -/
theorem gaussD_eq_withDensity {s : ℝ} (hs : 0 < s) :
    gaussD s = volume.withDensity fun x => ENNReal.ofReal (gRho s x / s) := by
  have hv : (s ^ 2 / (2 * π)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussD, gaussianReal_of_var_ne_zero _ hv]
  congr 1; ext x
  rw [gaussianPDF, gaussianPDFReal_eq hs]

theorem integral_gaussD {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussD s) = ∫ x, gRho s x / s * f x := by
  rw [gaussD, integral_gaussianReal_eq_integral_smul]
  · simp only [gaussianPDFReal_eq hs, smul_eq_mul]
  · rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity

/-! ### Summability -/

lemma summable_exp_neg_mul_abs_int {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ => exp (-c * |(k : ℝ)|) := by
  have hn : Summable fun n : ℕ => exp (-c * |((n : ℤ) : ℝ)|) := by
    have := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
    refine this.congr fun n => ?_
    simp [mul_comm]
  refine Summable.of_nat_of_neg hn ?_
  refine hn.congr fun n => ?_
  simp

lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ => exp (-c * (k : ℝ) ^ 2) := by
  refine (summable_exp_neg_mul_abs_int hc).of_nonneg_of_le (fun _ => (exp_pos _).le) fun k => ?_
  rw [exp_le_exp]
  have : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
      rw [← sq_abs]; nlinarith
  nlinarith

lemma summable_gRho_shift {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Summable fun k : ℤ => gRho s (x + k) := by
  have hc : 0 < π / (2 * s ^ 2) := by positivity
  refine ((summable_exp_neg_mul_int_sq hc).mul_left (exp (π * x ^ 2 / s ^ 2))).of_nonneg_of_le
    (fun _ => (gRho_pos _ _).le) fun k => ?_
  rw [gRho, ← exp_add, exp_le_exp]
  have h2 : (k : ℝ) ^ 2 ≤ 2 * (x + k) ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x + k + x)]
  have hs2 : 0 < s ^ 2 := by positivity
  have key : -π * (x + k) ^ 2 / s ^ 2 - (π * x ^ 2 / s ^ 2 + -(π / (2 * s ^ 2)) * k ^ 2) =
      -π * (2 * (x + k) ^ 2 + 2 * x ^ 2 - k ^ 2) / (2 * s ^ 2) := by field_simp; ring
  have : -π * (2 * (x + k) ^ 2 + 2 * x ^ 2 - k ^ 2) / (2 * s ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [pi_pos]) (by positivity)
  linarith

/-! ### Poisson summation -/

/-- **Definition.** `θ(s) = Σ_{n ∈ ℤ} exp(−π s² n²) − 1 = Σ_{n ≠ 0} exp(−π s² n²)`. -/
noncomputable def gTheta (s : ℝ) : ℝ := (∑' n : ℤ, exp (-π * s ^ 2 * (n : ℝ) ^ 2)) - 1

lemma summable_theta_term {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℤ => exp (-π * s ^ 2 * (n : ℝ) ^ 2) := by
  have := summable_exp_neg_mul_int_sq (c := π * s ^ 2) (by positivity)
  refine this.congr fun n => ?_; ring_nf

/-- **Theorem** (Poisson summation for `ρ_s`). For `s > 0` and `x ∈ ℝ`,
`Σ_k ρ_s(x + k) = s · Σ_n exp(−π s² n²) e^{2π i n x}`. -/
theorem tsum_gRho_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ((∑' k : ℤ, gRho s (x + k) : ℝ) : ℂ) =
      s * ∑' n : ℤ, (exp (-π * s ^ 2 * (n : ℝ) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * n * x) := by
  have ha : 0 < ((1 / s ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha ((-x / s ^ 2 : ℝ) : ℂ)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpow : ((1 / s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((1 / s : ℝ) : ℂ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le, one_div]
  set E : ℂ := Complex.exp (π * x ^ 2 / s ^ 2) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hL : ∀ n : ℤ, Complex.exp (-π * ((1 / s ^ 2 : ℝ) : ℂ) * n ^ 2 +
      2 * π * ((-x / s ^ 2 : ℝ) : ℂ) * n) = (gRho s (x + n) : ℂ) * E := by
    intro n
    rw [gRho, Complex.ofReal_exp, hE, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hR : ∀ n : ℤ, Complex.exp (-π / ((1 / s ^ 2 : ℝ) : ℂ) *
      (n + Complex.I * ((-x / s ^ 2 : ℝ) : ℂ)) ^ 2) =
      ((exp (-π * s ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x) * E := by
    intro n
    rw [Complex.ofReal_exp, hE, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hL, hR, tsum_mul_right, hpow] at h
  rw [Complex.ofReal_tsum]
  have h2 := mul_right_cancel₀ hE0 (h.trans (mul_assoc _ _ _).symm)
  rw [h2, show (1 : ℂ) / ((1 / s : ℝ) : ℂ) = s by push_cast; field_simp]

/-- **Theorem** (smoothing of `ℤ`, [MR07, Lemma 4.1] in the form used by [CS15, Lemma 10]).
`|Σ_k ρ_s(x + k) − s| ≤ s · θ(s)` for every `x`. -/
theorem abs_tsum_gRho_sub_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |(∑' k : ℤ, gRho s (x + k)) - s| ≤ s * gTheta s := by
  set c : ℤ → ℝ := fun n => exp (-π * s ^ 2 * (n : ℝ) ^ 2)
  have hc := summable_theta_term hs
  set e : ℤ → ℂ := fun n => Complex.exp (2 * π * Complex.I * n * x)
  have he : ∀ n, ‖e n‖ = 1 := fun n => by
    simp only [e]; rw [Complex.norm_exp]
    simp
  have hsum : Summable fun n => (c n : ℂ) * e n := by
    refine Summable.of_norm ?_
    refine hc.congr fun n => ?_
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hc0 : c 0 = 1 := by simp [c]
  -- `Σ c_n e_n − 1 = Σ c_n (e_n − [n = 0])`
  set d : ℤ → ℂ := fun n => (c n : ℂ) * (e n - if n = 0 then 1 else 0)
  have hd : Summable d := by
    have h1 : Summable fun n : ℤ => (c n : ℂ) * (if n = 0 then 1 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by simp at hn; simp [hn]
    exact (hsum.sub h1).congr fun n => by simp only [d]; ring
  have hsplit : (∑' n, (c n : ℂ) * e n) - 1 = ∑' n, d n := by
    have h1 : ∑' n : ℤ, (c n : ℂ) * (if n = 0 then 1 else 0) = 1 := by
      rw [tsum_eq_single 0 fun n hn => by simp [hn]]; simp [hc0]
    have h2 := hsum.tsum_sub (summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp at hn; simp [hn] : Summable fun n : ℤ => (c n : ℂ) * (if n = 0 then 1 else 0))
    rw [h1] at h2
    rw [← h2]; congr 1; ext n; simp only [d]; ring
  have hbound : ‖∑' n, d n‖ ≤ gTheta s := by
    have hdn : ∀ n, ‖d n‖ ≤ c n - (if n = 0 then 1 else 0) := by
      intro n
      simp only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (show 0 < c n from exp_pos _)]
      by_cases h0 : n = 0
      · subst h0; simp [e, hc0]
      · simp only [h0, ite_false, sub_zero, he, mul_one]; exact le_rfl
    have hsub : Summable fun n : ℤ => c n - (if n = 0 then 1 else 0) :=
      hc.sub (summable_of_ne_finset_zero (s := {0}) fun n hn => by simp at hn; simp [hn])
    calc ‖∑' n, d n‖ ≤ ∑' n, ‖d n‖ := norm_tsum_le_tsum_norm hd.norm
      _ ≤ ∑' n, (c n - (if n = 0 then 1 else 0)) :=
          hd.norm.tsum_le_tsum hdn hsub
      _ = gTheta s := by
          rw [hc.tsum_sub (summable_of_ne_finset_zero (s := {0}) fun n hn => by
            simp at hn; simp [hn]), tsum_ite_eq]
          rfl
  have key := tsum_gRho_eq hs x
  have hcast : (((∑' k : ℤ, gRho s (x + k)) - s : ℝ) : ℂ) = s * ∑' n, d n := by
    rw [Complex.ofReal_sub, key, ← hsplit]; ring
  have : ‖(((∑' k : ℤ, gRho s (x + k)) - s : ℝ) : ℂ)‖ ≤ s * gTheta s := by
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hbound hs.le
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

lemma gTheta_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ gTheta s := by
  have h := abs_tsum_gRho_sub_le hs 0
  have : 0 ≤ s * gTheta s := (abs_nonneg _).trans h
  exact (mul_nonneg_iff_of_pos_left hs).1 this

/-- **Theorem.** `θ(s) ≤ 2q/(1 − q)` with `q = e^{−πs²}`. -/
theorem gTheta_le {s : ℝ} (hs : 0 < s) :
    gTheta s ≤ 2 * exp (-π * s ^ 2) / (1 - exp (-π * s ^ 2)) := by
  set q := exp (-π * s ^ 2) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := pi_pos; nlinarith [sq_pos_of_pos hs]
  set c : ℤ → ℝ := fun n => exp (-π * s ^ 2 * (n : ℝ) ^ 2)
  have hc := summable_theta_term hs
  have hgeo : Summable fun n : ℕ => q ^ (n + 1) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q |>.congr fun n => by ring
  have hle : ∀ n : ℕ, c (n + 1) ≤ q ^ (n + 1) := fun n => by
    simp only [c, hq, ← exp_nat_mul]
    rw [exp_le_exp]; push_cast
    have : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hp : 0 < π * s ^ 2 := by positivity
    nlinarith
  have hle' : ∀ n : ℕ, c (-((n : ℤ) + 1)) ≤ q ^ (n + 1) := fun n => by
    have : c (-((n : ℤ) + 1)) = c ((n + 1 : ℕ) : ℤ) := by simp only [c]; push_cast; ring_nf
    rw [this]; exact hle n
  have hs1 : Summable fun n : ℕ => c (n + 1) :=
    hgeo.of_nonneg_of_le (fun _ => (exp_pos _).le) hle
  have hs2 : Summable fun n : ℕ => c (-((n : ℤ) + 1)) :=
    hgeo.of_nonneg_of_le (fun _ => (exp_pos _).le) hle'
  have hn : Summable fun n : ℕ => c n := (summable_nat_add_iff 1).1 (by simpa using hs1)
  have hsplit := tsum_of_nat_of_neg_add_one (f := c) hn (by simpa using hs2)
  have h0 := hn.tsum_eq_zero_add
  have hgsum : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
    rw [show (fun n : ℕ => q ^ (n + 1)) = fun n => q * q ^ n from funext fun n => by ring,
      tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  have hA : ∑' n : ℕ, c (n + 1) ≤ q / (1 - q) := hgsum ▸ hs1.tsum_le_tsum hle hgeo
  have hB : ∑' n : ℕ, c (-((n : ℤ) + 1)) ≤ q / (1 - q) := hgsum ▸ hs2.tsum_le_tsum hle' hgeo
  have hc0 : c 0 = 1 := by simp [c]
  unfold gTheta
  change ∑' n : ℤ, c n - 1 ≤ _
  rw [hsplit, h0]
  push_cast at hA hB ⊢
  rw [hc0]
  have : 2 * q / (1 - q) = q / (1 - q) + q / (1 - q) := by ring
  linarith

/-- **Theorem.** `θ` is antitone on `(0, ∞)`. -/
theorem gTheta_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gTheta b ≤ gTheta a := by
  unfold gTheta
  have hb : 0 < b := ha.trans_le hab
  have := (summable_theta_term hb).tsum_le_tsum (fun n => by
    rw [exp_le_exp]
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ‹a ^ 2 ≤ b ^ 2› this) pi_pos.le
    linarith) (summable_theta_term ha)
  linarith

end FheSchemes
