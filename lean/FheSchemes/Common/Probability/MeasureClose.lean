/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statistical distance between measures

[CS15, §1, Notation]: "the statistical distance between two distributions `D₁` and `D₂` with
supports contained in a common measurable set is half the `ℓ₁`-norm of their difference."
For probability measures this is the largest advantage of a measurable test with values in
`[0, 1]`; we use that form, as every reduction of [CS15, §2] only needs it through such tests.

## Main definitions

* `IsTest f`: `f` is measurable with values in `[0, 1]` (a distinguisher's acceptance
  probability).
* `SDClose P Q ε`: every test distinguishes `P` from `Q` with advantage at most `ε`.

## Main results

* `SDClose.trans`, `SDClose.map`: triangle inequality and data processing.
* `SDClose.prod`: `P ⊗ R` versus `Q ⊗ S`, with the two distances added.
* `SDClose.pi`: `m` independent samples (the hybrid argument).
* `sdClose_withDensity`: densities `p, q` give `SDClose (½ ∫ |p - q|)`.
-/

namespace FheSchemes

open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Definition.** A test: a measurable map with values in `[0, 1]`. -/
def IsTest (f : α → ℝ) : Prop := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- **Definition** (statistical distance at most `ε`). -/
def SDClose (P Q : Measure α) (ε : ℝ) : Prop :=
  ∀ f : α → ℝ, IsTest f → |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ε

lemma IsTest.comp {f : β → ℝ} (hf : IsTest f) {g : α → β} (hg : Measurable g) :
    IsTest (f ∘ g) := ⟨hf.1.comp hg, fun x => hf.2 (g x)⟩

lemma IsTest.integrable {f : α → ℝ} (hf : IsTest f) (P : Measure α) [IsFiniteMeasure P] :
    Integrable f P :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]; exact (hf.2 x).2)

lemma IsTest.integral_mem {f : α → ℝ} (hf : IsTest f) (P : Measure α) [IsProbabilityMeasure P] :
    0 ≤ ∫ x, f x ∂P ∧ ∫ x, f x ∂P ≤ 1 := by
  refine ⟨integral_nonneg fun x => (hf.2 x).1, ?_⟩
  calc ∫ x, f x ∂P ≤ ∫ _x, (1 : ℝ) ∂P :=
        integral_mono (hf.integrable P) (integrable_const _) fun x => (hf.2 x).2
    _ = 1 := by simp

namespace SDClose

variable {P Q R S : Measure α} {ε δ : ℝ}

lemma refl {ε : ℝ} (hε : 0 ≤ ε) (P : Measure α) : SDClose P P ε := fun f _ => by simpa using hε

lemma symm (h : SDClose P Q ε) : SDClose Q P ε := fun f hf => by
  rw [abs_sub_comm]; exact h f hf

lemma mono (h : SDClose P Q ε) (hle : ε ≤ δ) : SDClose P Q δ := fun f hf => (h f hf).trans hle

lemma trans (h1 : SDClose P Q ε) (h2 : SDClose Q R δ) : SDClose P R (ε + δ) := fun f hf =>
  (abs_sub_le _ _ _).trans (add_le_add (h1 f hf) (h2 f hf))

lemma of_eq (h : P = Q) {ε : ℝ} (hε : 0 ≤ ε) : SDClose P Q ε := h ▸ refl hε P

/-- **Theorem** (data processing). -/
lemma map (h : SDClose P Q ε) {g : α → β} (hg : Measurable g) :
    SDClose (P.map g) (Q.map g) ε := fun f hf => by
  rw [integral_map hg.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hg.aemeasurable hf.1.aestronglyMeasurable]
  exact h _ (hf.comp hg)

/-- Averaging a test over an independent second coordinate gives a test. -/
lemma isTest_integral_right {f : α × β → ℝ} (hf : IsTest f) (R : Measure β)
    [IsProbabilityMeasure R] : IsTest (fun x => ∫ y, f (x, y) ∂R) := by
  refine ⟨(hf.1.stronglyMeasurable.integral_prod_right' (ν := R)).measurable, fun x => ?_⟩
  exact (IsTest.integral_mem (f := fun y => f (x, y)) ⟨hf.1.comp measurable_prodMk_left,
    fun y => hf.2 _⟩ R)

lemma prod_left [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : SDClose P Q ε)
    (R : Measure β) [IsProbabilityMeasure R] : SDClose (P.prod R) (Q.prod R) ε := fun f hf => by
  rw [integral_prod f (hf.integrable _), integral_prod f (hf.integrable _)]
  exact h _ (isTest_integral_right hf R)

lemma prod_right {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : SDClose P Q ε) (R : Measure α) [IsProbabilityMeasure R] :
    SDClose (R.prod P) (R.prod Q) ε := by
  have := (h.prod_left R).map measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at this

/-- **Theorem** (two independent coordinates). -/
lemma prod [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R S : Measure β}
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] (h1 : SDClose P Q ε) (h2 : SDClose R S δ) :
    SDClose (P.prod R) (Q.prod S) (ε + δ) :=
  (h1.prod_left R).trans (h2.prod_right Q)

end SDClose

/-- **Theorem** (hybrid argument over `m` independent coordinates). -/
theorem SDClose.pi_family : ∀ (m : ℕ) (P Q : Fin m → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (ε : Fin m → ℝ), (∀ i, 0 ≤ ε i) →
    (∀ i, SDClose (P i) (Q i) (ε i)) →
    SDClose (Measure.pi P) (Measure.pi Q) (∑ i, ε i)
  | 0, P, Q, _, _, ε, _, _ => by
    refine SDClose.of_eq ?_ (by simp)
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | m + 1, P, Q, _, _, ε, hε, h => by
    have ih := SDClose.pi_family m (fun j => P (Fin.succAbove 0 j)) (fun j => Q (Fin.succAbove 0 j))
      (fun j => ε (Fin.succAbove 0 j)) (fun j => hε _) (fun j => h _)
    have e1 := measurePreserving_piFinSuccAbove P 0
    have e2 := measurePreserving_piFinSuccAbove Q 0
    have hP : Measure.pi P = ((P 0).prod (Measure.pi fun j => P (Fin.succAbove 0 j))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm := by
      rw [← e1.map_eq, Measure.map_map (MeasurableEquiv.measurable _)
        (MeasurableEquiv.measurable _)]
      simp
    have hQ : Measure.pi Q = ((Q 0).prod (Measure.pi fun j => Q (Fin.succAbove 0 j))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm := by
      rw [← e2.map_eq, Measure.map_map (MeasurableEquiv.measurable _)
        (MeasurableEquiv.measurable _)]
      simp
    rw [hP, hQ, Fin.sum_univ_succAbove _ 0]
    exact ((h 0).prod ih).map (MeasurableEquiv.measurable _)

/-- **Theorem** (`m` samples). -/
theorem SDClose.pi {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hε : 0 ≤ ε) (h : SDClose P Q ε) (m : ℕ) :
    SDClose (Measure.pi fun _ : Fin m => P) (Measure.pi fun _ : Fin m => Q) (m * ε) := by
  have := SDClose.pi_family m (fun _ => P) (fun _ => Q) (fun _ => ε) (fun _ => hε) (fun _ => h)
  simpa using this

/-- **Theorem** (statistical distance from densities). If `P = p·μ` and `Q = q·μ` are
probability measures, then `SDClose P Q (½ ∫ |p - q| dμ)`. -/
theorem sdClose_withDensity {μ : Measure α} {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hP : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (p x)))
    (hQ : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (q x))) :
    SDClose (μ.withDensity fun x => ENNReal.ofReal (p x))
      (μ.withDensity fun x => ENNReal.ofReal (q x)) ((∫ x, |p x - q x| ∂μ) / 2) := by
  intro f hf
  have key : ∀ {r : α → ℝ}, Measurable r → (∀ x, 0 ≤ r x) →
      ∀ g : α → ℝ, ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (r x)) = ∫ x, r x * g x ∂μ :=
    fun {r} hr hr0 g => by
      rw [integral_withDensity_eq_integral_toReal_smul (hr.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x; simp [ENNReal.toReal_ofReal (hr0 x), smul_eq_mul]
  have h1p : ∫ x, p x ∂μ = 1 := by
    have := key hp hp0 (fun _ => 1); simpa using this.symm
  have h1q : ∫ x, q x ∂μ = 1 := by
    have := key hq hq0 (fun _ => 1); simpa using this.symm
  rw [key hp hp0, key hq hq0]
  have hfi : ∀ {r : α → ℝ}, Integrable r μ → Integrable (fun x => r x * f x) μ := fun hr =>
    hr.mul_bdd hf.1.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]; exact (hf.2 x).2)
  have hd : Integrable (fun x => p x - q x) μ := hpi.sub hqi
  have e : ∫ x, p x * f x ∂μ - ∫ x, q x * f x ∂μ =
      ∫ x, (p x - q x) * (f x - 1 / 2) ∂μ := by
    have h3 : ∫ x, (p x - q x) * (f x - 1 / 2) ∂μ =
        ∫ x, (p x * f x - q x * f x) - (p x - q x) / 2 ∂μ := by
      congr 1; ext x; ring
    have a1 : ∫ x, (p x * f x - q x * f x) - (p x - q x) / 2 ∂μ =
        ∫ x, (p x * f x - q x * f x) ∂μ - ∫ x, (p x - q x) / 2 ∂μ :=
      integral_sub ((hfi hpi).sub (hfi hqi)) (hd.div_const 2)
    have a2 : ∫ x, (p x * f x - q x * f x) ∂μ = ∫ x, p x * f x ∂μ - ∫ x, q x * f x ∂μ :=
      integral_sub (hfi hpi) (hfi hqi)
    have a3 : ∫ x, (p x - q x) ∂μ = ∫ x, p x ∂μ - ∫ x, q x ∂μ := integral_sub hpi hqi
    rw [h3, a1, a2, integral_div, a3, h1p, h1q]
    ring
  rw [e]
  calc |∫ x, (p x - q x) * (f x - 1 / 2) ∂μ| ≤ ∫ x, |(p x - q x) * (f x - 1 / 2)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, |p x - q x| / 2 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hd.abs.div_const 2) (Filter.Eventually.of_forall fun x => ?_)
        show |(p x - q x) * (f x - 1 / 2)| ≤ |p x - q x| / 2
        rw [abs_mul]
        have : |f x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(hf.2 x).1], by linarith [(hf.2 x).2]⟩
        calc |p x - q x| * |f x - 1 / 2| ≤ |p x - q x| * (1 / 2) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |p x - q x| / 2 := by ring
    _ = (∫ x, |p x - q x| ∂μ) / 2 := integral_div _ _

/-- **Theorem** (relative density bound). If `∫ p = ∫ q` and `|p − q| ≤ θ·q` pointwise, then for
every measurable `c` with values in `[0, 1]`, `|∫ c·p − ∫ c·q| ≤ (θ/2)·∫ q`. -/
theorem abs_integral_mul_sub_le {μ : Measure α} {c p q : α → ℝ} (hc : Measurable c)
    (hc01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1) (hp : Integrable p μ) (hq : Integrable q μ)
    (hpq : ∫ x, p x ∂μ = ∫ x, q x ∂μ) {θ : ℝ} (hθ : ∀ x, |p x - q x| ≤ θ * q x) :
    |∫ x, c x * p x ∂μ - ∫ x, c x * q x ∂μ| ≤ θ / 2 * ∫ x, q x ∂μ := by
  have hcb : ∀ᵐ x ∂μ, ‖c x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hc01 x).1]; exact (hc01 x).2
  have hcp : Integrable (fun x => c x * p x) μ := hp.bdd_mul hc.aestronglyMeasurable hcb
  have hcq : Integrable (fun x => c x * q x) μ := hq.bdd_mul hc.aestronglyMeasurable hcb
  have hd : Integrable (fun x => p x - q x) μ := hp.sub hq
  have e : ∫ x, c x * p x ∂μ - ∫ x, c x * q x ∂μ = ∫ x, (c x - 1 / 2) * (p x - q x) ∂μ := by
    have h1 : ∫ x, (c x - 1 / 2) * (p x - q x) ∂μ =
        ∫ x, ((c x * p x - c x * q x) - (p x - q x) / 2) ∂μ := by
      congr 1; ext x; ring
    have a1 : ∫ x, ((c x * p x - c x * q x) - (p x - q x) / 2) ∂μ =
        ∫ x, (c x * p x - c x * q x) ∂μ - ∫ x, (p x - q x) / 2 ∂μ :=
      integral_sub (hcp.sub hcq) (hd.div_const 2)
    have a2 : ∫ x, (c x * p x - c x * q x) ∂μ = ∫ x, c x * p x ∂μ - ∫ x, c x * q x ∂μ :=
      integral_sub hcp hcq
    have a3 : ∫ x, (p x - q x) ∂μ = ∫ x, p x ∂μ - ∫ x, q x ∂μ := integral_sub hp hq
    rw [h1, a1, a2, integral_div, a3, hpq]; ring
  rw [e]
  calc |∫ x, (c x - 1 / 2) * (p x - q x) ∂μ| ≤ ∫ x, |(c x - 1 / 2) * (p x - q x)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, θ / 2 * q x ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hq.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        show |(c x - 1 / 2) * (p x - q x)| ≤ θ / 2 * q x
        rw [abs_mul]
        have h1 : |c x - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [(hc01 x).1], by linarith [(hc01 x).2]⟩
        calc |c x - 1 / 2| * |p x - q x| ≤ 1 / 2 * (θ * q x) :=
              mul_le_mul h1 (hθ x) (abs_nonneg _) (by norm_num)
          _ = θ / 2 * q x := by ring
    _ = θ / 2 * ∫ x, q x ∂μ := integral_const_mul _ _

end FheSchemes
