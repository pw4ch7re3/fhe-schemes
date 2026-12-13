/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWEtoAGCD.Lemma1
import FheSchemes.Common.Probability.TorusLift
import FheSchemes.Common.Probability.GaussianShift
import FheSchemes.Common.Probability.Advantage

/-!
# From SILWE to ZDLWE ([CS15, §2.2, Lemma 2])

"The reduction produces a guess `s'` of the SILWE secret `s` …; then it maps any input sample
`(a, b)` for `SILWE_{1,D≤β}` to an input sample `y` for `ZDLWE_{D≤α}`, by setting
`y = [a − b/s']₁`." ([CS15, proof of Lemma 2])

## The gap in the paper's proof

`b ∈ 𝕋` has no real value, so `b/s'` needs a lift `b̃ ∈ ℝ` of `b`; the paper silently uses
`b̃ = f + e` (with `s·a = k + f` from Lemma 10), which the reduction does not know. With the lift
`b̃ = liftT b ∈ (0, 1]` that the reduction can compute, `lemma2_law` shows that the output is
**exactly** `A^{ZDLWE}_{φ'}(s)` where `φ'` is the law of `(1 − s/s')·v − e` with `v ← U(0, 1]`
independent of `e ← φ`: the noise is a Gaussian plus an independent *uniform* term of width
`|1 − s/s'|`, not the Gaussian `D_{α'}` claimed in the paper (and Lemma 10 is not needed at all).
Consequently the approximation `|1 − s/s'| ≤ O(δ'/δ)` of the paper does not suffice for an
`O(ε₁/m)` statistical distance unless `δ'/δ ≤ O(αε₁/m)`.

## The corrected lemma

The reduction `lemma2Red` adds its own noise `f ← D_γ` to `b` (so that the total Gaussian
parameter `√(σ² + γ²)` is at least `γ` for every SILWE parameter `σ ≤ β`), then maps
`(a, b + f) ↦ a − liftT(b + f)/s'`. By `sdClose_gaussD_add` the uniform term costs statistical
distance `≤ |1 − s/s'|/γ` per sample. `lemma_2` proves: if `A` is an `(ε₁, ε₂)`-distinguisher for
`ZDLWE^m_{D≤α}(D)`, `D` is `(B, δ, ε₂/2)`-contained, `β² + γ² ≤ α²`, and the guess `s' ← G`
satisfies `Pr[|1 − s/s'| ≤ κ] ≥ q` for every `s` with `|s| ∈ [δB, B]`, then the reduction is an
`(ε₁ − mκ/γ, q·ε₂/2)`-distinguisher for `SILWE^m_{1,D≤β}(D)`. The paper's guess
`s' ← Bδ'·(ℤ ∩ [0, ⌈1/δ'⌉))` (with a random sign, needed for `s < 0`) gives
`κ = δ'/(δ − δ')`, `q ≈ δ'/2` (`guessGrid_good`); taking `γ = α/√2` and `δ' = Θ(δαε₁/m)` yields an
`(Ω(ε₁), Ω(ε₂δαε₁/m))`-distinguisher, instead of the paper's `Ω(ε₂δα/√(ln(m/ε₁)))`.
-/

namespace FheSchemes.LWEtoAGCD

open MeasureTheory

/-- Bounded measurable test functions determine a finite measure. -/
lemma measure_eq_of_integral {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : α → ℝ, Measurable g → (∀ y, |g y| ≤ 1) → ∫ y, g y ∂μ = ∫ y, g y ∂ν) : μ = ν := by
  ext S hS
  have := h (S.indicator 1) (measurable_one.indicator hS) (fun y => by
    by_cases hy : y ∈ S <;> simp [hy])
  rw [integral_indicator_one hS, integral_indicator_one hS, measureReal_def,
    measureReal_def] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

lemma map_prod_right {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) [SFinite μ] (ν : Measure γ)
    [SFinite ν] {f : γ → β} (hf : Measurable f) {g : α × β → δ} (hg : Measurable g) :
    (μ.prod (ν.map f)).map g = (μ.prod ν).map fun p => g (p.1, f p.2) := by
  conv_lhs => rw [← Measure.map_id (μ := μ)]
  rw [Measure.map_prod_map _ _ measurable_id hf, Measure.map_map hg (measurable_id.prodMap hf)]
  rfl

/-- `U(𝕋)` plus anything independent is `U(𝕋)`. -/
theorem torus_add_indep {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {K : Ω → Torus} (hK : Measurable K) :
    ((volume : Measure Torus).prod ν).map (fun p => p.1 + K p.2) = volume := by
  have hm : Measurable fun p : Torus × Ω => p.1 + K p.2 :=
    measurable_fst.add (hK.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS)]
  have : ∀ y, (volume : Measure Torus) ((fun x => (x, y)) ⁻¹' ((fun p : Torus × Ω =>
      p.1 + K p.2) ⁻¹' S)) = volume S := fun y =>
    measure_preimage_add_right (volume : Measure Torus) (K y) S
  simp only [this, lintegral_const, measure_univ, mul_one]

/-! ### The exact law of `a − liftT(b)/s'` -/

/-- **Definition.** The law of `w·v − e` for `e ← φ`, `v ← U(0, 1]` (as `liftT u`, `u ← U(𝕋)`). -/
noncomputable def liftNoise (φ : Measure ℝ) (w : ℝ) : Measure ℝ :=
  (φ.prod (volume : Measure Torus)).map fun p => w * liftT p.2 - p.1

lemma measurable_liftNoiseMap (w : ℝ) : Measurable fun p : ℝ × Torus => w * liftT p.2 - p.1 :=
  (measurable_const.mul (measurable_liftT.comp measurable_snd)).sub measurable_fst

instance (φ : Measure ℝ) [IsProbabilityMeasure φ] (w : ℝ) : IsProbabilityMeasure (liftNoise φ w) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_liftNoiseMap w).aemeasurable).2 inferInstance

/-- **Definition** (the per-sample map of [CS15, Lemma 2], with the lift made explicit):
`(a, b) ↦ a − liftT(b)/s' mod 1`. -/
noncomputable def lemma2Map (s' : ℝ) (p : (Fin 1 → Torus) × Torus) : Torus :=
  p.1 0 - modOne (liftT p.2 / s')

lemma measurable_lemma2Map (s' : ℝ) : Measurable (lemma2Map s') :=
  ((measurable_pi_apply 0).comp measurable_fst).sub
    (measurable_modOne.comp ((measurable_liftT.comp measurable_snd).div_const _))

lemma isProbabilityMeasure_zdlweDist (φ : Measure ℝ) [IsProbabilityMeasure φ] {s : ℤ}
    (hs : s ≠ 0) : IsProbabilityMeasure (zdlweDist φ s) := by
  have : NeZero s.natAbs := ⟨by simpa using hs⟩
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- **Theorem** (the gap in [CS15, Lemma 2], made exact). For `s ≠ 0`, `s' ≠ 0` and any noise law
`φ`, the map `(a, b) ↦ a − liftT(b)/s'` sends `A^{SILWE}_φ(s)` exactly to `A^{ZDLWE}_{φ'}(s)`,
where `φ'` is the law of `(1 − s/s')·v − e`, `v ← U(0, 1]`, `e ← φ` independent. -/
theorem lemma2_law (φ : Measure ℝ) [IsProbabilityMeasure φ] {s : ℤ} (hs : s ≠ 0) {s' : ℝ}
    (hs' : s' ≠ 0) :
    (silweDist 1 φ (fun _ => s)).map (lemma2Map s') =
      zdlweDist (liftNoise φ (1 - s / s')) s := by
  have : NeZero s.natAbs := ⟨by simpa using hs⟩
  set w : ℝ := 1 - (s : ℝ) / s' with hw
  have hψ : Measurable fun p : Torus × ℝ =>
      ((fun _ => p.1 : Fin 1 → Torus), (fun _ => s : Fin 1 → ℤ) 0 • p.1 + modOne p.2) :=
    (measurable_const_fin1.comp measurable_fst).prodMk
      ((continuous_zsmul s).measurable.comp measurable_fst |>.add
        (measurable_modOne.comp measurable_snd))
  haveI : IsProbabilityMeasure (zdlweDist (liftNoise φ w) s) :=
    isProbabilityMeasure_zdlweDist _ hs
  haveI : IsProbabilityMeasure ((silweDist 1 φ (fun _ => s)).map (lemma2Map s')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lemma2Map s').aemeasurable).2 inferInstance
  refine measure_eq_of_integral fun g hg hg1 => ?_
  have hgb : ∀ y, ‖g y‖ ≤ 1 := fun y => by rw [Real.norm_eq_abs]; exact hg1 y
  have hM : Measurable fun z : Torus × ℝ => z.1 - modOne (liftT (s • z.1 + modOne z.2) / s') :=
    measurable_fst.sub (measurable_modOne.comp ((measurable_liftT.comp
      (((continuous_zsmul s).measurable.comp measurable_fst).add
        (measurable_modOne.comp measurable_snd))).div_const _))
  rw [silweDist_one, Measure.map_map (measurable_lemma2Map s') hψ,
    integral_map ((measurable_lemma2Map s').comp hψ).aemeasurable hg.aestronglyMeasurable]
  simp only [Function.comp_apply, lemma2Map]
  rw [integral_prod_symm (fun z : Torus × ℝ => g (z.1 - modOne (liftT (s • z.1 + modOne z.2) / s')))
    (Integrable.of_bound (hg.comp hM).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hgb _))]
  simp_rw [integral_torus_sub_lift hg hg1 hs hs']
  have hz : Measurable fun p : ℝ × ℝ => modOne ((p.1 + p.2) / s) := by fun_prop
  rw [zdlweDist, integral_map hz.aemeasurable hg.aestronglyMeasurable,
    integral_prod (fun x : ℝ × ℝ => g (modOne ((x.1 + x.2) / s)))
      (Integrable.of_bound (hg.comp hz).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hgb _)), integral_unifRange]
  have hFi : ∀ k : ℕ, Integrable (fun p : ℝ × Torus =>
      g (modOne ((k + (w * liftT p.2 - p.1)) / s))) (φ.prod volume) := fun k =>
    Integrable.of_bound (hg.comp (measurable_modOne.comp
      (((measurable_liftNoiseMap w).const_add _).div_const _))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => hgb _)
  have hF : ∀ k : ℕ, ∫ x, g (modOne ((k + x) / s)) ∂(liftNoise φ w) =
      ∫ e, ∫ u, g (modOne ((k + (w * liftT u - e)) / s)) ∂volume ∂φ := by
    intro k
    have hk : Measurable fun x : ℝ => modOne ((k + x) / s) := by fun_prop
    rw [liftNoise, integral_map (f := fun x => g (modOne ((k + x) / s)))
      (measurable_liftNoiseMap w).aemeasurable (hg.comp hk).aestronglyMeasurable,
      integral_prod _ (hFi k)]
  simp_rw [hF]
  rw [integral_div, integral_finsetSum _ (fun k _ => (hFi k).integral_prod_left)]

/-- **Theorem.** The map sends `U(𝕋 × 𝕋)`, with any independent noise added to `b`, to `U(𝕋)`. -/
theorem lemma2_unif {Ω : Type*} [MeasurableSpace Ω] (ψ : Measure Ω) [IsProbabilityMeasure ψ]
    {K : Ω → Torus} (hK : Measurable K) (s' : ℝ) :
    ((silweUnif 1).prod ψ).map (fun p => lemma2Map s' (p.1.1, p.1.2 + K p.2)) = volume := by
  have hc : Measurable fun p : Torus × Torus => ((fun _ => p.1 : Fin 1 → Torus), p.2) :=
    (measurable_const_fin1.comp measurable_fst).prodMk measurable_snd
  have hL : Measurable fun p : ((Fin 1 → Torus) × Torus) × Ω => lemma2Map s' (p.1.1, p.1.2 + K p.2) :=
    (measurable_lemma2Map s').comp (measurable_fst.comp measurable_fst |>.prodMk
      ((measurable_snd.comp measurable_fst).add (hK.comp measurable_snd)))
  rw [silweUnif_one, map_prod_left _ _ hc hL,
    ← (measurePreserving_prodAssoc (volume : Measure Torus) (volume : Measure Torus) ψ).symm.map_eq,
    Measure.map_map _ (MeasurableEquiv.measurable _)]
  rotate_left
  · exact hL.comp (hc.prodMap measurable_id)
  have hK' : Measurable fun q : Torus × Ω => -modOne (liftT (q.1 + K q.2) / s') :=
    (measurable_modOne.comp ((measurable_liftT.comp (measurable_fst.add
      (hK.comp measurable_snd))).div_const _)).neg
  refine (congrArg (fun f => Measure.map f _) ?_).trans (torus_add_indep (volume.prod ψ) hK')
  funext p
  simp [lemma2Map, MeasurableEquiv.prodAssoc, sub_eq_add_neg]

/-! ### Adding Gaussian noise to `b` -/

/-- `b ↦ b + f mod 1`. -/
def addNoiseB (p : ((Fin 1 → Torus) × Torus) × ℝ) : (Fin 1 → Torus) × Torus :=
  (p.1.1, p.1.2 + modOne p.2)

lemma measurable_addNoiseB : Measurable addNoiseB :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add (measurable_modOne.comp measurable_snd))

/-- **Theorem.** Adding independent noise `f ← ψ` to `b` turns `A^{SILWE}_φ(s)` into
`A^{SILWE}_{φ ∗ ψ}(s)`. -/
theorem silwe_addNoise (φ ψ : Measure ℝ) [IsProbabilityMeasure φ] [IsProbabilityMeasure ψ]
    (s : Fin 1 → ℤ) :
    ((silweDist 1 φ s).prod ψ).map addNoiseB =
      silweDist 1 ((φ.prod ψ).map fun p => p.1 + p.2) s := by
  have hψ : Measurable fun p : Torus × ℝ => ((fun _ => p.1 : Fin 1 → Torus), s 0 • p.1 + modOne p.2) :=
    (measurable_const_fin1.comp measurable_fst).prodMk
      ((continuous_zsmul (s 0)).measurable.comp measurable_fst |>.add
        (measurable_modOne.comp measurable_snd))
  rw [silweDist_one, silweDist_one, map_prod_left _ _ hψ measurable_addNoiseB,
    map_prod_right _ _ (by fun_prop) hψ,
    ← (measurePreserving_prodAssoc (volume : Measure Torus) φ ψ).symm.map_eq,
    Measure.map_map _ (MeasurableEquiv.measurable _)]
  rotate_left
  · exact measurable_addNoiseB.comp (hψ.prodMap measurable_id)
  congr 1
  funext p
  simp [addNoiseB, MeasurableEquiv.prodAssoc, add_assoc, modOne_add]

/-- **Theorem** ([CS15, §1]: sums of independent Gaussians). `D_σ ∗ D_γ = D_{√(σ² + γ²)}`. -/
theorem gaussD_add (σ γ : ℝ) :
    ((gaussD σ).prod (gaussD γ)).map (fun p => p.1 + p.2) = gaussD √(σ ^ 2 + γ ^ 2) := by
  have h := ProbabilityTheory.gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := (σ ^ 2 / (2 * Real.pi)).toNNReal) (v₂ := (γ ^ 2 / (2 * Real.pi)).toNNReal)
  rw [Measure.conv] at h
  rw [gaussD, gaussD, h, gaussD, add_zero, Real.sq_sqrt (by positivity), add_div,
    Real.toNNReal_add (by positivity) (by positivity)]

/-! ### The uniform term costs `|1 − s/s'|/τ` -/

/-- **Theorem.** `A^{ZDLWE}_{φ'}(s)` with `φ'` the law of `w·v − e`, `e ← D_τ`, is within
statistical distance `|w|/τ` of `A^{ZDLWE}_{D_τ}(s)`. -/
theorem lemma2_close {τ : ℝ} (hτ : 0 < τ) {s : ℤ} (hs : s ≠ 0) (w : ℝ) :
    SDClose (zdlweDist (liftNoise (gaussD τ) w) s) (zdlweDist (gaussD τ) s) (|w| / τ) := by
  have : NeZero s.natAbs := ⟨by simpa using hs⟩
  have hh : Measurable fun u : Torus => w * liftT u := measurable_const.mul measurable_liftT
  have e : liftNoise (gaussD τ) w =
      ((gaussD τ).prod (volume : Measure Torus)).map fun p => p.1 + w * liftT p.2 := by
    rw [liftNoise]
    conv_lhs => rw [← gaussD_map_neg τ]
    rw [map_prod_left _ _ measurable_neg (measurable_liftNoiseMap w)]
    congr 1; funext p; ring
  have h1 := sdClose_gaussD_add hτ (volume : Measure Torus) hh (W := |w|) fun u => by
    rw [abs_mul]
    calc |w| * |liftT u| ≤ |w| * 1 := mul_le_mul_of_nonneg_left (abs_liftT_le u) (abs_nonneg _)
      _ = |w| := mul_one _
  rw [← e] at h1
  exact (h1.prod_right (unifRange s.natAbs)).map (by fun_prop)

/-! ### The guess -/

/-- **Theorem** (keeping an independent good guess). If every `(s, c) ∈ E` has
`Pr_{g ← G}[g ∈ H s] ≥ q` (when `s` has positive probability), then `Pr_{(s, c, g)}[(s, c) ∈ E ∧ g ∈ H s] ≥ q·Pr[(s, c) ∈ E]`. -/
theorem prob_joint_guess {S Γ Ω : Type*} (D : PMF S) (C : PMF Γ) (G : PMF Ω) (E : Set (S × Γ))
    (H : S → Set Ω) {q : ℝ} (hq : 0 ≤ q) (hH : ∀ sc ∈ E, D sc.1 ≠ 0 → q ≤ prob G (H sc.1)) :
    q * prob (joint D C) E ≤
      prob (joint D (joint C G)) {x | (x.1, x.2.1) ∈ E ∧ x.2.2 ∈ H x.1} := by
  have hj : joint D (joint C G) =
      (joint D C).bind fun sc => G.map fun g => (sc.1, (sc.2, g)) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map]
    rfl
  unfold prob
  rw [← ENNReal.toReal_ofReal hq, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
  rw [hj, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply (joint D C),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun sc => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hz : joint D C sc = 0
  · classical
    rw [Set.indicator_apply]; split_ifs <;> simp [hz]
  have hDs : D sc.1 ≠ 0 := by
    have hmem : sc ∈ (joint D C).support := hz
    rw [joint, PMF.mem_support_bind_iff] at hmem
    obtain ⟨s, hs, hsc⟩ := hmem
    rw [PMF.mem_support_map_iff] at hsc
    obtain ⟨c, _, rfl⟩ := hsc
    exact hs
  by_cases hsc : sc ∈ E
  · rw [Set.indicator_of_mem hsc, mul_comm]
    have hpre : (fun g => (sc.1, (sc.2, g))) ⁻¹'
        {x : S × Γ × Ω | (x.1, x.2.1) ∈ E ∧ x.2.2 ∈ H x.1} = H sc.1 := by
      ext g; simp [hsc]
    rw [hpre]
    gcongr
    exact (ENNReal.ofReal_le_iff_le_toReal (toOuterMeasure_ne_top _ _)).2 (hH sc hsc hDs)
  · rw [Set.indicator_of_notMem hsc, mul_zero]; exact zero_le

/-! ### The corrected Lemma 2 -/

/-- `((a, b), f) ↦ a − liftT(b + f)/s' mod 1`. -/
noncomputable def lemma2Full (s' : ℝ) (p : ((Fin 1 → Torus) × Torus) × ℝ) : Torus :=
  lemma2Map s' (p.1.1, p.1.2 + modOne p.2)

lemma measurable_lemma2Full (s' : ℝ) : Measurable (lemma2Full s') :=
  (measurable_lemma2Map s').comp measurable_addNoiseB

/-- **Definition** (the corrected reduction of [CS15, Lemma 2]). With persistent coins `(c, s')`
(the ZDLWE distinguisher's coins and the guess), add fresh `f ← D_γ` to each `b` and run `A c`
on the samples `a − liftT(b + f)/s'`. -/
noncomputable def lemma2Red {Γ : Type*} (m : ℕ) (γ : ℝ) (A : Γ → (Fin m → Torus) → ℝ)
    (cs : Γ × ℝ) : (Fin m → (Fin 1 → Torus) × Torus) → ℝ :=
  postAvg m (gaussD γ) (lemma2Full cs.2) (A cs.1)

/-- **Theorem** ([CS15, Lemma 2], corrected). Let `A` be an `(ε₁, ε₂)`-distinguisher for
`ZDLWE^m_{D_σ}(D)` for all `σ ∈ [γ, α]` (with persistent coins `C`; only these parameters
occur, since the reduction's own noise makes the total parameter `≥ γ`), `D` be `(B, δ, ε₂/2)`-contained with `δB > 0`,
`γ > 0` with `β² + γ² ≤ α²`, and let the guess distribution `G` satisfy
`Pr_{s' ← G}[s' ≠ 0 ∧ |1 − s/s'| ≤ κ] ≥ q` whenever `|s| ∈ [δB, B]` and `D(s) > 0`. Then `lemma2Red m γ A` is an
`(ε₁ − mκ/γ, q·ε₂/2)`-distinguisher for `SILWE^m_{1,D≤β}(D)` with coins `C ⊗ G`. -/
theorem lemma_2 {α β γ B δ κ q : ℝ} (hα0 : 0 ≤ α) (hγ : 0 < γ) (hαβγ : β ^ 2 + γ ^ 2 ≤ α ^ 2)
    (hδB : 0 < δ * B) {Γ : Type*} {D : PMF ℤ} {C : PMF Γ} {G : PMF ℝ} {m : ℕ}
    {A : Γ → (Fin m → Torus) → ℝ} {ε₁ ε₂ : ℝ}
    (hA : IsDistC D C (fun s σ => zdlweDist (gaussD σ) s) volume γ α m A ε₁ ε₂)
    (hD : IsContained D B δ (ε₂ / 2)) (hq : 0 ≤ q)
    (hG : ∀ s : ℤ, D s ≠ 0 → δ * B ≤ |(s : ℝ)| → |(s : ℝ)| ≤ B →
      q ≤ prob G {s' | s' ≠ 0 ∧ |1 - s / s'| ≤ κ}) :
    IsDistC D (joint C G) (fun s σ => silweDist 1 (gaussD σ) (fun _ => s)) (silweUnif 1) 0 β m
      (lemma2Red m γ A) (ε₁ - m * (κ / γ)) (q * (ε₂ / 2)) := by
  refine ⟨fun cs => isTest_postAvg _ (measurable_lemma2Full cs.2) (hA.1 cs.1), ?_⟩
  set T : Set ℤ := {x | δ * B ≤ |(x : ℝ)| ∧ |(x : ℝ)| ≤ B}
  set E₀ : Set (ℤ × Γ) := {sc | ∀ σ, 0 < σ → γ ≤ σ → σ ≤ α →
    ε₁ ≤ advM m (A sc.2) (zdlweDist (gaussD σ) sc.1) volume}
  have hE : ε₂ - ε₂ / 2 ≤ prob (joint D C) (E₀ ∩ {sc | sc.1 ∈ T}) :=
    prob_joint_ge D C hA.2 hD fun sc h1 h2 => ⟨h1, h2⟩
  have hguess := prob_joint_guess D C G (E₀ ∩ {sc | sc.1 ∈ T})
    (fun s => {s' : ℝ | s' ≠ 0 ∧ |1 - s / s'| ≤ κ}) hq fun sc hsc hD0 => hG sc.1 hD0 hsc.2.1 hsc.2.2
  refine le_trans ?_ (hguess.trans (prob_mono _ ?_))
  · have : ε₂ - ε₂ / 2 = ε₂ / 2 := by ring
    rw [this] at hE
    exact mul_le_mul_of_nonneg_left hE hq
  rintro ⟨s, c, s'⟩ ⟨⟨hsc, hsT⟩, hs'0, hw⟩ σ hσ _ hσβ
  have hs : s ≠ 0 := by
    rintro rfl
    have h := hsT.1
    simp only [Int.cast_zero, abs_zero] at h
    linarith
  set τ := √(σ ^ 2 + γ ^ 2) with hτdef
  have hτ : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hγτ : γ ≤ τ := by
    rw [hτdef]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hτα : τ ≤ α := by
    rw [hτdef, show α = √(α ^ 2) from (Real.sqrt_sq hα0).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hadv := hsc τ hτ hγτ hτα
  have : IsProbabilityMeasure (zdlweDist (gaussD τ) s) := isProbabilityMeasure_zdlweDist _ hs
  have : IsProbabilityMeasure (zdlweDist (liftNoise (gaussD τ) (1 - s / s')) s) :=
    isProbabilityMeasure_zdlweDist _ hs
  have hP : ((silweDist 1 (gaussD σ) (fun _ => s)).prod (gaussD γ)).map (lemma2Full s') =
      zdlweDist (liftNoise (gaussD τ) (1 - s / s')) s := by
    rw [show lemma2Full s' = lemma2Map s' ∘ addNoiseB from rfl,
      ← Measure.map_map (measurable_lemma2Map s') measurable_addNoiseB, silwe_addNoise,
      gaussD_add, lemma2_law _ hs hs'0]
  have hQ : ((silweUnif 1).prod (gaussD γ)).map (lemma2Full s') = volume :=
    lemma2_unif (gaussD γ) measurable_modOne s'
  have hcl := lemma2_close hτ hs (1 - s / s')
  have key := advM_ge_of_sdClose (hA.1 c) (by positivity) le_rfl hcl (SDClose.refl le_rfl volume)
  show ε₁ - m * (κ / γ) ≤ advM m (postAvg m (gaussD γ) (lemma2Full s') (A c)) _ _
  rw [advM_postAvg _ _ _ (measurable_lemma2Full s') (hA.1 c), hP, hQ]
  have hκ : |1 - (s : ℝ) / s'| / τ ≤ κ / γ :=
    div_le_div₀ ((abs_nonneg _).trans hw) hw hγ hγτ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left hκ hm]

/-! ### The paper's guess -/

/-- **Definition** (the guess of [CS15, proof of Lemma 2]: `s' ← h·(ℤ ∩ [0, K))`, here with a
uniform random sign, which the paper omits but needs for `s < 0`). -/
noncomputable def guessGrid (K : ℕ) [NeZero K] (h : ℝ) : PMF ℝ :=
  (uniform (Fin K × Bool)).map fun jb => (if jb.2 then 1 else -1) * (jb.1 : ℝ) * h

/-- **Theorem** (the guess is good with probability `1/(2K)`). If `0 < h < δB` and `B < K·h`,
then for every `s` with `|s| ∈ [δB, B]`, `Pr_{s' ← guessGrid K h}[s' ≠ 0 ∧ |1 − s/s'| ≤
h/(δB − h)] ≥ 1/(2K)`. With `h = Bδ'` and `K = ⌊1/δ'⌋ + 1` this is the paper's
`|s − s'| ≤ Bδ'`, `|1 − s/s'| ≤ O(δ'/δ)`, with probability `Ω(δ')`. -/
theorem guessGrid_good (K : ℕ) [NeZero K] {h δB B : ℝ} (hh : 0 < h) (hhd : h < δB)
    (hK : B < K * h) (s : ℤ) (h1 : δB ≤ |(s : ℝ)|) (h2 : |(s : ℝ)| ≤ B) :
    1 / (2 * K) ≤ prob (guessGrid K h) {s' | s' ≠ 0 ∧ |1 - s / s'| ≤ h / (δB - h)} := by
  set a : ℝ := |(s : ℝ)| with ha
  set j : ℕ := ⌊a / h⌋₊ with hj
  have ha0 : 0 ≤ a := abs_nonneg _
  have hjle : (j : ℝ) * h ≤ a := by
    have := Nat.floor_le (div_nonneg ha0 hh.le)
    rw [← hj] at this
    calc (j : ℝ) * h ≤ a / h * h := mul_le_mul_of_nonneg_right this hh.le
      _ = a := by field_simp
  have hjlt : a < ((j : ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one (a / h)
    rw [← hj] at this
    calc a = a / h * h := by field_simp
      _ < ((j : ℝ) + 1) * h := mul_lt_mul_of_pos_right this hh
  have hjK : j < K := by
    have : (j : ℝ) < K := by
      have : (j : ℝ) * h < K * h := by linarith
      exact lt_of_mul_lt_mul_right this hh.le
    exact_mod_cast this
  have hjh : δB - h < (j : ℝ) * h := by linarith
  have hjh0 : 0 < (j : ℝ) * h := by linarith
  set b : Bool := decide (0 ≤ s) with hb
  set sg : ℝ := if b then 1 else -1 with hsg
  have hsg_s : sg * a = s := by
    rw [hsg, ha, hb]
    by_cases h0 : 0 ≤ s
    · have : (0 : ℝ) ≤ s := by exact_mod_cast h0
      simp [h0, abs_of_nonneg this]
    · have : (s : ℝ) < 0 := by exact_mod_cast (not_le.1 h0)
      simp [h0, abs_of_neg this]
  have hsg0 : sg ≠ 0 := by rw [hsg]; split_ifs <;> norm_num
  let x0 : Fin K × Bool := (⟨j, hjK⟩, b)
  have hx0 : (if x0.2 then (1 : ℝ) else -1) * (x0.1 : ℝ) * h = sg * ((j : ℝ) * h) := by
    simp only [x0, hsg]; ring
  have hmem : x0 ∈ (fun jb : Fin K × Bool => (if jb.2 then (1 : ℝ) else -1) * (jb.1 : ℝ) * h) ⁻¹'
      {s' | s' ≠ 0 ∧ |1 - s / s'| ≤ h / (δB - h)} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hx0]
    refine ⟨mul_ne_zero hsg0 hjh0.ne', ?_⟩
    have hjne : (j : ℝ) ≠ 0 := by
      rintro h0; rw [h0, zero_mul] at hjh0; exact lt_irrefl _ hjh0
    rw [← hsg_s, show sg * a / (sg * ((j : ℝ) * h)) = a / ((j : ℝ) * h) by
      field_simp, show 1 - a / ((j : ℝ) * h) = -((a - (j : ℝ) * h) / ((j : ℝ) * h)) by
      field_simp; ring, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hjh0.le)]
    exact div_le_div₀ hh.le (by linarith) (by linarith) hjh.le
  unfold prob guessGrid
  rw [PMF.toOuterMeasure_map_apply]
  calc 1 / (2 * (K : ℝ)) = ((uniform (Fin K × Bool)).toOuterMeasure {x0}).toReal := by
        rw [PMF.toOuterMeasure_apply_singleton, uniform_apply]
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    _ ≤ _ := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (measure_mono (Set.singleton_subset_iff.2 hmem))

end FheSchemes.LWEtoAGCD
