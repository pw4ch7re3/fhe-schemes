/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.GaussianSmoothing

/-!
# Statistical distance between a Gaussian and its shift

For `D_s` (density `ρ_s(x)/s`, `ρ_s(x) = exp(−πx²/s²)`) and a shift `t`,
`∫ |ρ_s(x − t) − ρ_s(x)| dx ≤ 2|t|` (the difference is `2∫_{−|t|/2}^{|t|/2} ρ_s ≤ 2|t|` since `ρ_s`
is symmetric, unimodal and `≤ 1`), hence `Δ(D_s, D_s + t) ≤ |t|/s`.

This is the elementary estimate used to bound the statistical distance between `D_s` and `D_s`
plus an independent bounded perturbation (e.g. in the corrected proof of [CS15, Lemma 2]).
-/

namespace FheSchemes

open MeasureTheory Real Set

lemma gRho_le_of_sq_le (s : ℝ) {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : gRho s y ≤ gRho s x := by
  unfold gRho
  apply exp_le_exp.2
  rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
  gcongr

lemma gRho_neg (s x : ℝ) : gRho s (-x) = gRho s x := by simp [gRho]

/-- `∫ 1_{Iic c}(x)·f(x − t) dx = ∫ 1_{Iic (c − t)}(x)·f(x) dx`. -/
lemma integral_indicator_Iic_shift (f : ℝ → ℝ) (c t : ℝ) :
    ∫ x, (Iic c).indicator (fun x => f (x - t)) x = ∫ x, (Iic (c - t)).indicator f x := by
  rw [← integral_sub_right_eq_self (fun x => (Iic (c - t)).indicator f x) t]
  congr 1; ext x
  by_cases h : x ≤ c
  · rw [indicator_of_mem (show x ∈ Iic c from h),
      indicator_of_mem (show x - t ∈ Iic (c - t) by simp; linarith)]
  · rw [indicator_of_notMem (show x ∉ Iic c from h),
      indicator_of_notMem (show x - t ∉ Iic (c - t) by simp; linarith)]

/-- `∫ 1_{Ioi c}(x)·f(x − t) dx = ∫ 1_{Ioi (c − t)}(x)·f(x) dx`. -/
lemma integral_indicator_Ioi_shift (f : ℝ → ℝ) (c t : ℝ) :
    ∫ x, (Ioi c).indicator (fun x => f (x - t)) x = ∫ x, (Ioi (c - t)).indicator f x := by
  rw [← integral_sub_right_eq_self (fun x => (Ioi (c - t)).indicator f x) t]
  congr 1; ext x
  by_cases h : c < x
  · rw [indicator_of_mem (show x ∈ Ioi c from h),
      indicator_of_mem (show x - t ∈ Ioi (c - t) by simp; linarith)]
  · rw [indicator_of_notMem (show x ∉ Ioi c from h),
      indicator_of_notMem (show x - t ∉ Ioi (c - t) by simp; linarith)]

lemma integral_abs_gRho_shift_le_of_nonneg {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, |gRho s (x - t) - gRho s x| ≤ 2 * t := by
  set ρ := gRho s with hρ
  have hi : Integrable ρ := integrable_gRho hs
  have hit : Integrable fun x => ρ (x - t) := hi.comp_sub_right t
  have iI : ∀ c, Integrable ((Iic c).indicator ρ) := fun c => hi.indicator measurableSet_Iic
  have iO : ∀ c, Integrable ((Ioi c).indicator ρ) := fun c => hi.indicator measurableSet_Ioi
  have iIt : Integrable ((Iic (t / 2)).indicator fun x => ρ (x - t)) :=
    hit.indicator measurableSet_Iic
  have iOt : Integrable ((Ioi (t / 2)).indicator fun x => ρ (x - t)) :=
    hit.indicator measurableSet_Ioi
  -- pointwise splitting according to the sign of `ρ(x − t) − ρ(x)`
  have hpt : ∀ x, |ρ (x - t) - ρ x| =
      ((Iic (t / 2)).indicator ρ x - (Iic (t / 2)).indicator (fun x => ρ (x - t)) x) +
      ((Ioi (t / 2)).indicator (fun x => ρ (x - t)) x - (Ioi (t / 2)).indicator ρ x) := by
    intro x
    by_cases h : x ≤ t / 2
    · have hle : ρ (x - t) ≤ ρ x := gRho_le_of_sq_le s (by nlinarith)
      rw [indicator_of_mem (show x ∈ Iic (t / 2) from h),
        indicator_of_mem (show x ∈ Iic (t / 2) from h),
        indicator_of_notMem (show x ∉ Ioi (t / 2) by simpa using h),
        indicator_of_notMem (show x ∉ Ioi (t / 2) by simpa using h), abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
    · have hle : ρ x ≤ ρ (x - t) := gRho_le_of_sq_le s (by nlinarith)
      rw [indicator_of_notMem (show x ∉ Iic (t / 2) from h),
        indicator_of_notMem (show x ∉ Iic (t / 2) from h),
        indicator_of_mem (show x ∈ Ioi (t / 2) by simpa using h),
        indicator_of_mem (show x ∈ Ioi (t / 2) by simpa using h),
        abs_of_nonneg (by linarith)]
      ring
  have hIoc : ∀ x, (Iic (t / 2)).indicator ρ x - (Iic (-t / 2)).indicator ρ x =
      (Ioc (-t / 2) (t / 2)).indicator ρ x := by
    intro x
    by_cases h1 : x ≤ -t / 2
    · rw [indicator_of_mem (show x ∈ Iic (t / 2) by simp; linarith),
        indicator_of_mem (show x ∈ Iic (-t / 2) from h1),
        indicator_of_notMem (show x ∉ Ioc (-t / 2) (t / 2) by simp; intro h; linarith)]
      ring
    · by_cases h2 : x ≤ t / 2
      · rw [indicator_of_mem (show x ∈ Iic (t / 2) from h2),
          indicator_of_notMem (show x ∉ Iic (-t / 2) from h1),
          indicator_of_mem (show x ∈ Ioc (-t / 2) (t / 2) from ⟨by linarith, h2⟩)]
        ring
      · rw [indicator_of_notMem (show x ∉ Iic (t / 2) from h2),
          indicator_of_notMem (show x ∉ Iic (-t / 2) from h1),
          indicator_of_notMem (show x ∉ Ioc (-t / 2) (t / 2) by simp; intro _; linarith)]
        ring
  have hIoc' : ∀ x, (Ioi (-t / 2)).indicator ρ x - (Ioi (t / 2)).indicator ρ x =
      (Ioc (-t / 2) (t / 2)).indicator ρ x := by
    intro x
    by_cases h1 : x ≤ -t / 2
    · rw [indicator_of_notMem (show x ∉ Ioi (-t / 2) by simpa using h1),
        indicator_of_notMem (show x ∉ Ioi (t / 2) by simp; linarith),
        indicator_of_notMem (show x ∉ Ioc (-t / 2) (t / 2) by simp; intro h; linarith)]
      ring
    · by_cases h2 : x ≤ t / 2
      · rw [indicator_of_mem (show x ∈ Ioi (-t / 2) by simp; linarith),
          indicator_of_notMem (show x ∉ Ioi (t / 2) by simpa using h2),
          indicator_of_mem (show x ∈ Ioc (-t / 2) (t / 2) from ⟨by linarith, h2⟩)]
        ring
      · rw [indicator_of_mem (show x ∈ Ioi (-t / 2) by simp; linarith),
          indicator_of_mem (show x ∈ Ioi (t / 2) by simp; linarith),
          indicator_of_notMem (show x ∉ Ioc (-t / 2) (t / 2) by simp; intro _; linarith)]
        ring
  have e1 : ∫ x, |ρ (x - t) - ρ x| =
      ((∫ x, (Iic (t / 2)).indicator ρ x) - ∫ x, (Iic (t / 2)).indicator (fun x => ρ (x - t)) x) +
      ((∫ x, (Ioi (t / 2)).indicator (fun x => ρ (x - t)) x) - ∫ x, (Ioi (t / 2)).indicator ρ x) := by
    simp_rw [hpt]
    have h1 := integral_add ((iI (t / 2)).sub iIt) (iOt.sub (iO (t / 2)))
    simp only [Pi.sub_apply] at h1
    rw [h1, integral_sub (iI _) iIt, integral_sub iOt (iO _)]
  rw [e1, integral_indicator_Iic_shift ρ (t / 2) t, integral_indicator_Ioi_shift ρ (t / 2) t,
    show t / 2 - t = -t / 2 by ring, ← integral_sub (iI _) (iI _),
    ← integral_sub (iO _) (iO _)]
  simp_rw [hIoc, hIoc']
  have hb : ∫ x, (Ioc (-t / 2) (t / 2)).indicator ρ x ≤ t := by
    rw [integral_indicator measurableSet_Ioc]
    calc ∫ x in Ioc (-t / 2) (t / 2), ρ x ≤ ∫ _ in Ioc (-t / 2) (t / 2), (1 : ℝ) := by
          refine setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp))
            measurableSet_Ioc fun x _ => gRho_le_one s x
      _ = t := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul, mul_one,
            ENNReal.toReal_ofReal (by linarith)]
          ring
  linarith

/-- **Theorem.** `∫ |ρ_s(x − t) − ρ_s(x)| dx ≤ 2|t|`. -/
theorem integral_abs_gRho_shift_le {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x, |gRho s (x - t) - gRho s x| ≤ 2 * |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact integral_abs_gRho_shift_le_of_nonneg hs ht
  · rw [← integral_neg_eq_self]
    have e : (fun x => |gRho s (-x - t) - gRho s (-x)|) =
        fun x => |gRho s (x - -t) - gRho s x| := by
      ext x
      rw [show -x - t = -(x - -t) by ring, gRho_neg, gRho_neg]
    rw [e, abs_of_nonpos ht]
    exact integral_abs_gRho_shift_le_of_nonneg hs (by linarith)

/-- **Theorem** (shifting a Gaussian). For every test `f`,
`|∫ f(x + t) dD_s − ∫ f dD_s| ≤ |t|/s`. -/
theorem abs_integral_gaussD_shift_le {s : ℝ} (hs : 0 < s) (t : ℝ) {f : ℝ → ℝ} (hf : IsTest f) :
    |∫ x, f (x + t) ∂(gaussD s) - ∫ x, f x ∂(gaussD s)| ≤ |t| / s := by
  set ρ := gRho s
  have hi : Integrable ρ := integrable_gRho hs
  have hc01 := hf.2
  rw [integral_gaussD hs, integral_gaussD hs]
  have e : ∫ x, ρ x / s * f (x + t) = ∫ x, f x * (ρ (x - t) / s) := by
    rw [← integral_sub_right_eq_self (fun x => ρ x / s * f (x + t)) t]
    congr 1; ext x; simp only [sub_add_cancel]; ring
  have e2 : ∫ x, ρ x / s * f x = ∫ x, f x * (ρ x / s) := by congr 1; ext x; ring
  rw [e, e2]
  have hdi : Integrable fun x => ρ (x - t) / s - ρ x / s :=
    ((hi.comp_sub_right t).div_const s).sub (hi.div_const s)
  have hbd : ∀ᵐ x ∂(volume : Measure ℝ), ‖f x - 1 / 2‖ ≤ 1 / 2 :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hc01 x).1], by linarith [(hc01 x).2]⟩
  have hfb : ∀ᵐ x ∂(volume : Measure ℝ), ‖f x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc01 x).1]; exact (hc01 x).2
  have i1 : Integrable fun x => f x * (ρ (x - t) / s) :=
    ((hi.comp_sub_right t).div_const s).bdd_mul hf.1.aestronglyMeasurable hfb
  have i2 : Integrable fun x => f x * (ρ x / s) :=
    (hi.div_const s).bdd_mul hf.1.aestronglyMeasurable hfb
  have hz : ∫ x, (ρ (x - t) / s - ρ x / s) = 0 := by
    rw [integral_sub ((hi.comp_sub_right t).div_const s) (hi.div_const s), integral_div,
      integral_div, integral_sub_right_eq_self (fun x => ρ x) t, sub_self]
  have e3 : (∫ x, f x * (ρ (x - t) / s)) - ∫ x, f x * (ρ x / s) =
      ∫ x, (f x - 1 / 2) * (ρ (x - t) / s - ρ x / s) := by
    have : ∫ x, (f x - 1 / 2) * (ρ (x - t) / s - ρ x / s) =
        ∫ x, ((f x * (ρ (x - t) / s) - f x * (ρ x / s)) -
          (ρ (x - t) / s - ρ x / s) / 2) := by
      congr 1; ext x; ring
    have a1 : ∫ x, ((f x * (ρ (x - t) / s) - f x * (ρ x / s)) -
          (ρ (x - t) / s - ρ x / s) / 2) =
        (∫ x, (f x * (ρ (x - t) / s) - f x * (ρ x / s))) -
          ∫ x, (ρ (x - t) / s - ρ x / s) / 2 :=
      integral_sub (i1.sub i2) (hdi.div_const 2)
    rw [this, a1, integral_div, hz, integral_sub i1 i2]
    ring
  rw [e3]
  calc |∫ x, (f x - 1 / 2) * (ρ (x - t) / s - ρ x / s)|
      ≤ ∫ x, |(f x - 1 / 2) * (ρ (x - t) / s - ρ x / s)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, |ρ (x - t) - ρ x| / (2 * s) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          ((((hi.comp_sub_right t).sub hi).abs).div_const _)
          (Filter.Eventually.of_forall fun x => ?_)
        show |(f x - 1 / 2) * (ρ (x - t) / s - ρ x / s)| ≤ |ρ (x - t) - ρ x| / (2 * s)
        rw [abs_mul, show ρ (x - t) / s - ρ x / s = (ρ (x - t) - ρ x) / s by ring, abs_div,
          abs_of_pos hs]
        have h1 : |f x - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [(hc01 x).1], by linarith [(hc01 x).2]⟩
        calc |f x - 1 / 2| * (|ρ (x - t) - ρ x| / s) ≤ 1 / 2 * (|ρ (x - t) - ρ x| / s) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = |ρ (x - t) - ρ x| / (2 * s) := by ring
    _ = (∫ x, |ρ (x - t) - ρ x|) / (2 * s) := integral_div _ _
    _ ≤ 2 * |t| / (2 * s) := by
        gcongr; exact integral_abs_gRho_shift_le hs t
    _ = |t| / s := by field_simp

/-- `D_s` is symmetric. -/
lemma gaussD_map_neg (s : ℝ) : (gaussD s).map (fun x => -x) = gaussD s := by
  unfold gaussD; rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]

/-- **Theorem** (Gaussian plus a bounded independent perturbation). If `|h u| ≤ W` for all `u`,
then the law of `e + h(u)` for `e ← D_s`, `u ← ν` independent is within statistical distance
`W/s` of `D_s`. -/
theorem sdClose_gaussD_add {Ω : Type*} [MeasurableSpace Ω] {s : ℝ} (hs : 0 < s) (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : Measurable h) {W : ℝ} (hW : ∀ u, |h u| ≤ W) :
    SDClose (((gaussD s).prod ν).map fun p => p.1 + h p.2) (gaussD s) (W / s) := by
  intro f hf
  have hm : Measurable fun p : ℝ × Ω => p.1 + h p.2 := measurable_fst.add (hh.comp measurable_snd)
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]; exact (hf.2 x).2
  rw [integral_map hm.aemeasurable hf.1.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × Ω => f (p.1 + h p.2)) ((gaussD s).prod ν) :=
    Integrable.of_bound (hf.1.comp hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hfb _)
  rw [integral_prod_symm _ hint]
  have hI : ∀ u, Integrable (fun e => f (e + h u)) (gaussD s) := fun u =>
    Integrable.of_bound (hf.1.comp (measurable_id.add_const _)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hfb _)
  have hout : Integrable (fun u => ∫ e, f (e + h u) ∂(gaussD s)) ν :=
    (hint.swap).integral_prod_left
  have e0 : ∫ x, f x ∂(gaussD s) = ∫ _u, ∫ x, f x ∂(gaussD s) ∂ν := by simp
  rw [e0, ← integral_sub hout (integrable_const _)]
  calc |∫ u, ((∫ e, f (e + h u) ∂(gaussD s)) - ∫ x, f x ∂(gaussD s)) ∂ν|
      ≤ ∫ u, |(∫ e, f (e + h u) ∂(gaussD s)) - ∫ x, f x ∂(gaussD s)| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _u, W / s ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
        exact (abs_integral_gaussD_shift_le hs (h u) hf).trans
          (div_le_div_of_nonneg_right (hW u) hs.le)
    _ = W / s := by simp

end FheSchemes
