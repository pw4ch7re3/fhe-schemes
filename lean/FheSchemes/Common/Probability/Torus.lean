/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.MeasureClose
import FheSchemes.Common.Probability.GaussianPoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The torus `𝕋 = ℝ/ℤ` and Gaussians modulo 1

[CS15, §1, Notation]: "We let `𝕋` denote the torus `ℝ/ℤ`."  We use Mathlib's `UnitAddCircle`
with its Haar probability measure as `U(𝕋)`.

## Main results

* `integral_comp_modOne`: `∫_ℝ F(x mod 1)·g(x) dx = ∫_{(0,1]} F(x mod 1)·Σ_k g(x + k) dx`.
* `lemma_10_unif`: [CS15, Lemma 10], first statement: `D_s mod 1` is within statistical
  distance `θ(s)/2` of `U(𝕋)`.
-/

namespace FheSchemes

open MeasureTheory Real Set

/-- **Definition.** The torus `𝕋 = ℝ/ℤ`. -/
abbrev Torus := UnitAddCircle

instance : IsProbabilityMeasure (volume : Measure Torus) := ⟨UnitAddCircle.measure_univ⟩

/-- **Definition.** `x mod 1`. -/
def modOne (x : ℝ) : Torus := (x : UnitAddCircle)

@[fun_prop] lemma measurable_modOne : Measurable modOne := AddCircle.measurable_mk'

lemma modOne_add_int (x : ℝ) (n : ℤ) : modOne (x + n) = modOne x := by
  unfold modOne; rw [AddCircle.coe_add]; simp

/-- **Theorem** (periodization). For an integrable density `g ≥ 0` on `ℝ` and a bounded
measurable `F` on `𝕋`, `∫ F(x mod 1)·g(x) dx = ∫_{(0,1]} F(x mod 1)·Σ_k g(x + k) dx`. -/
theorem integral_comp_modOne {g : ℝ → ℝ} (hgi : Integrable g) {F : Torus → ℝ}
    (hFm : Measurable F) {C : ℝ} (hF : ∀ y, |F y| ≤ C) :
    ∫ x, F (modOne x) * g x = ∫ x in Ioc 0 1, F (modOne x) * ∑' k : ℤ, g (x + k) := by
  have hFb : ∀ y, ‖F y‖ ≤ C := fun y => by rw [Real.norm_eq_abs]; exact hF y
  have hFm' : Measurable fun x => F (modOne x) := hFm.comp measurable_modOne
  have hhi : Integrable fun x => F (modOne x) * g x :=
    hgi.bdd_mul hFm'.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hFb _)
  have hsum := hhi.hasSum_intervalIntegral_comp_add_int
  have habs := hhi.abs.hasSum_intervalIntegral_comp_add_int
  simp only [modOne_add_int] at hsum habs
  rw [← hsum.tsum_eq]
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at habs ⊢
  simp_rw [← tsum_mul_left]
  refine integral_tsum_of_summable_integral_norm (fun n => ?_) ?_
  · exact ((hgi.comp_add_right (n : ℝ)).bdd_mul hFm'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hFb _)).integrableOn
  · refine habs.summable.congr fun n => ?_
    simp only [Real.norm_eq_abs]

/-- The periodized density of `D_s mod 1`: `Σ_k ρ_s(x + k)/s`. -/
noncomputable def perDens (s x : ℝ) : ℝ := (∑' k : ℤ, gRho s (x + k)) / s

lemma measurable_perDens (s : ℝ) : Measurable (perDens s) := by
  unfold perDens
  exact (Measurable.tsum fun k => (measurable_gRho s).comp (measurable_id.add_const _)).div_const _

lemma abs_perDens_sub_one_le {s : ℝ} (hs : 0 < s) (x : ℝ) : |perDens s x - 1| ≤ gTheta s := by
  have h := abs_tsum_gRho_sub_le hs x
  rw [perDens, show (∑' k : ℤ, gRho s (x + k)) / s - 1 = ((∑' k : ℤ, gRho s (x + k)) - s) / s by
    field_simp, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

lemma integrable_gRho_div {s : ℝ} (hs : 0 < s) : Integrable fun x => gRho s x / s := by
  have := integrable_exp_neg_mul_sq (b := π / s ^ 2) (by positivity)
  refine (this.div_const s).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gRho]; congr 2; ring

/-- `∫ F d(D_s mod 1) = ∫_{(0,1]} F(x mod 1)·perDens(x)`. -/
theorem integral_map_gaussD {s : ℝ} (hs : 0 < s) {F : Torus → ℝ} (hFm : Measurable F) {C : ℝ}
    (hF : ∀ y, |F y| ≤ C) :
    ∫ y, F y ∂((gaussD s).map modOne) = ∫ x in Ioc 0 1, F (modOne x) * perDens s x := by
  rw [integral_map measurable_modOne.aemeasurable hFm.aestronglyMeasurable, integral_gaussD hs]
  simp_rw [mul_comm (gRho s _ / s)]
  rw [integral_comp_modOne (integrable_gRho_div hs) hFm hF]
  congr 1; ext x; rw [perDens, tsum_div_const]

/-- **Theorem** ([CS15, Lemma 10], first statement; special case of [MR07, Lemma 4.1]).
`D_s mod 1` is within statistical distance `θ(s)/2` of `U(𝕋)`, where
`θ(s) ≤ 2e^{−πs²}/(1 − e^{−πs²})` (`gTheta_le`); so `s ≥ √(ln(1/ε)/π)`-ish gives `O(ε)`. -/
theorem lemma_10_unif {s : ℝ} (hs : 0 < s) :
    SDClose ((gaussD s).map modOne) volume (gTheta s / 2) := by
  intro F hF
  have hFb : ∀ y, |F y| ≤ 1 := fun y => by rw [abs_of_nonneg (hF.2 y).1]; exact (hF.2 y).2
  rw [integral_map_gaussD hs hF.1 hFb, ← UnitAddCircle.integral_preimage 0, zero_add]
  -- `∫_{(0,1]} perDens = 1`
  have hone : ∫ x in Ioc (0 : ℝ) 1, perDens s x = 1 := by
    have h := integral_map_gaussD hs (F := fun _ => (1 : ℝ)) measurable_const
      (C := 1) (fun _ => by simp)
    simp only [integral_const, one_mul, smul_eq_mul, mul_one] at h
    rw [← h]; simp
  have hPm := measurable_perDens s
  have hPi : IntegrableOn (perDens s) (Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 + gTheta s) (by simp) hPm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have := abs_perDens_sub_one_le hs x
    have := abs_sub_abs_le_abs_sub (perDens s x) 1
    simp at this; linarith
  have hFm' : Measurable fun x => F (modOne x) := hF.1.comp measurable_modOne
  change |_ - ∫ x in Ioc (0 : ℝ) 1, F (modOne x)| ≤ _
  have h := abs_integral_mul_sub_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (p := perDens s)
    (q := fun _ => 1) hFm' (fun x => hF.2 _) hPi (integrable_const _) (by rw [hone]; simp)
    (θ := gTheta s) (fun x => by rw [mul_one]; exact abs_perDens_sub_one_le hs x)
  simpa using h

end FheSchemes
