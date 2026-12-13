/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.GaussianSmoothing
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import FheSchemes.Common.Probability.Event

/-!
# LWE, scale-invariant LWE and zero-dimensional LWE over the torus ([CS15, §2])

* [CS15, Definition 2] (LWE, the variant of [BLPRS13]): `A^{LWE}_{q,φ}(s)` is the law of
  `(a, ⟨a, s⟩ + e)` over `𝕋_qⁿ × 𝕋` for `a ← 𝕋_qⁿ`, `e ← φ`.
* [CS15, Definition 3] (SILWE): the same with `a ← 𝕋ⁿ`.
* [CS15, Definition 4] (ZDLWE): `A^{ZDLWE}_φ(s)` is the law of `[(k + e)/s]₁` for
  `k ← ℤ ∩ [0, s)` and `e ← φ`.

The decision problems ask to distinguish `m` samples of these from `m` uniform samples, for a
secret `s ← D` fixed once. "`D_{≤α}`" ([CS15, §1]) is a Gaussian `D_σ` of some parameter
`σ ≤ α`; a distinguisher for a `D_{≤α}`-problem is required to work for every such `σ`
(`IsDistC … 0 α …`). The paper's notion of `(ε₁, ε₂)`-distinguisher ("with probability `≥ ε₂`
over the randomness of `s ← D`, its distinguishing advantage is `≥ ε₁`") is `IsDistC` with a
trivial coin space; the coins `c ← C` model randomness that a reduction draws once and keeps for
all samples (the guess `s'` in the proof of [CS15, Lemma 2]), which the paper counts in `ε₂`.

`𝕋_q = {0, 1/q, …, (q−1)/q}` is embedded in `𝕋`, so every sample lives in `𝕋ⁿ × 𝕋`.
-/

namespace FheSchemes.LWEtoAGCD

open MeasureTheory

/-- **Definition** (`U(𝕋_q)`, as a measure on `𝕋`). -/
noncomputable def unifTq (q : ℕ) : Measure Torus := (unifRange q).map fun x => modOne (x / q)

instance (q : ℕ) [NeZero q] : IsProbabilityMeasure (unifTq q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_modOne.comp (by fun_prop)).aemeasurable).2
    inferInstance

/-- **Definition** (`⟨a, s⟩` for `a ∈ 𝕋ⁿ`, `s ∈ ℤⁿ`). -/
def dotT {n : ℕ} (a : Fin n → Torus) (s : Fin n → ℤ) : Torus := ∑ i, s i • a i

lemma continuous_dotT {n : ℕ} (s : Fin n → ℤ) : Continuous fun a : Fin n → Torus => dotT a s := by
  unfold dotT; fun_prop

/-- `(a, e) ↦ (a, ⟨a, s⟩ + e mod 1)`. -/
def lweMap {n : ℕ} (s : Fin n → ℤ) (p : (Fin n → Torus) × ℝ) : (Fin n → Torus) × Torus :=
  (p.1, dotT p.1 s + modOne p.2)

lemma measurable_lweMap {n : ℕ} (s : Fin n → ℤ) : Measurable (lweMap s) :=
  measurable_fst.prodMk (((continuous_dotT s).measurable.comp measurable_fst).add
    (measurable_modOne.comp measurable_snd))

/-- **Definition** (`A^{LWE}_{q,φ}(s)`, [CS15, Definition 2]). -/
noncomputable def lweDist (n q : ℕ) (φ : Measure ℝ) (s : Fin n → ℤ) :
    Measure ((Fin n → Torus) × Torus) :=
  ((Measure.pi fun _ : Fin n => unifTq q).prod φ).map (lweMap s)

/-- **Definition** (`U(𝕋_qⁿ × 𝕋)`). -/
noncomputable def lweUnif (n q : ℕ) : Measure ((Fin n → Torus) × Torus) :=
  (Measure.pi fun _ : Fin n => unifTq q).prod volume

/-- **Definition** (`A^{SILWE}_φ(s)`, [CS15, Definition 3]). -/
noncomputable def silweDist (n : ℕ) (φ : Measure ℝ) (s : Fin n → ℤ) :
    Measure ((Fin n → Torus) × Torus) :=
  ((Measure.pi fun _ : Fin n => (volume : Measure Torus)).prod φ).map (lweMap s)

/-- **Definition** (`U(𝕋ⁿ × 𝕋)`). -/
noncomputable def silweUnif (n : ℕ) : Measure ((Fin n → Torus) × Torus) :=
  (Measure.pi fun _ : Fin n => (volume : Measure Torus)).prod volume

/-- **Definition** (`A^{ZDLWE}_φ(s)`, [CS15, Definition 4]): `[(k + e)/s]₁` with
`k ← ℤ ∩ [0, |s|)` (the paper writes `[0, s)`, which is empty for `s < 0`; for `s > 0` the two
agree). -/
noncomputable def zdlweDist (φ : Measure ℝ) (s : ℤ) : Measure Torus :=
  ((unifRange s.natAbs).prod φ).map fun p => modOne ((p.1 + p.2) / s)

instance (n q : ℕ) [NeZero q] (φ : Measure ℝ) [IsProbabilityMeasure φ] (s : Fin n → ℤ) :
    IsProbabilityMeasure (lweDist n q φ s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_lweMap s).aemeasurable).2 inferInstance

instance (n q : ℕ) [NeZero q] : IsProbabilityMeasure (lweUnif n q) := by
  unfold lweUnif; infer_instance

instance (n : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ] (s : Fin n → ℤ) :
    IsProbabilityMeasure (silweDist n φ s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_lweMap s).aemeasurable).2 inferInstance

instance (n : ℕ) : IsProbabilityMeasure (silweUnif n) := by unfold silweUnif; infer_instance

/-- **Definition.** The secret and the persistent coins, drawn independently. -/
noncomputable def joint {S Γ : Type*} (D : PMF S) (C : PMF Γ) : PMF (S × Γ) :=
  D.bind fun s => C.map fun c => (s, c)

lemma prob_add_compl {S : Type*} (P : PMF S) (E : Set S) : prob P E + prob P Eᶜ = 1 := by
  unfold prob
  rw [← ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  simp_rw [Set.indicator_self_add_compl_apply]
  simp [PMF.tsum_coe]

lemma prob_joint_fst {S Γ : Type*} (D : PMF S) (C : PMF Γ) (E : Set S) :
    prob (joint D C) {sc | sc.1 ∈ E} = prob D E := by
  unfold prob joint
  congr 1
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun s => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hs : s ∈ E
  · have : (fun c => (s, c)) ⁻¹' {sc : S × Γ | sc.1 ∈ E} = Set.univ := by ext; simp [hs]
    rw [this, PMF.toOuterMeasure_apply_eq_one_iff _ _ |>.2 (Set.subset_univ _),
      Set.indicator_of_mem hs, mul_one]
  · have : (fun c => (s, c)) ⁻¹' {sc : S × Γ | sc.1 ∈ E} = ∅ := by ext; simp [hs]
    rw [this, measure_empty, Set.indicator_of_notMem hs, mul_zero]

/-- **Theorem** (event transfer). If `E` has probability `≥ ε₂` under `D ⊗ C`, `Pr_D[S] ≥ 1 − δ`,
and `E ∩ {s ∈ S} ⊆ F`, then `F` has probability `≥ ε₂ − δ`. -/
theorem prob_joint_ge {S Γ : Type*} (D : PMF S) (C : PMF Γ) {E F : Set (S × Γ)} {T : Set S}
    {ε₂ δ : ℝ} (hE : ε₂ ≤ prob (joint D C) E) (hT : 1 - δ ≤ prob D T)
    (hEF : ∀ sc ∈ E, sc.1 ∈ T → sc ∈ F) : ε₂ - δ ≤ prob (joint D C) F := by
  have h1 : E ⊆ F ∪ {sc | sc.1 ∈ T}ᶜ := fun sc h => by
    by_cases hs : sc.1 ∈ T
    · exact Or.inl (hEF sc h hs)
    · exact Or.inr hs
  have h2 := (prob_mono (joint D C) h1).trans (prob_union_le (joint D C) _ _)
  have h3 := prob_add_compl (joint D C) {sc | sc.1 ∈ T}
  rw [prob_joint_fst] at h3
  linarith

/-- **Definition** (`(ε₁, ε₂)`-distinguisher with persistent coins). `P s σ` is the "real"
distribution for secret `s` and Gaussian parameter `σ`, `U` the uniform one; the distinguisher
`A c` (for coins `c`) must have advantage `≥ ε₁` for every `σ ∈ [lo, hi]`, `σ > 0`, on an event
of probability `≥ ε₂` over `(s, c) ← D ⊗ C`. -/
def IsDistC {S Γ Ω : Type*} [MeasurableSpace Ω] (D : PMF S) (C : PMF Γ)
    (P : S → ℝ → Measure Ω) (U : Measure Ω) (lo hi : ℝ) (m : ℕ)
    (A : Γ → (Fin m → Ω) → ℝ) (ε₁ ε₂ : ℝ) : Prop :=
  (∀ c, IsTest (A c)) ∧
    ε₂ ≤ prob (joint D C) {sc | ∀ σ, 0 < σ → lo ≤ σ → σ ≤ hi → ε₁ ≤ advM m (A sc.2) (P sc.1 σ) U}

/-- **Definition** ([CS15, §1]). `D` over `ℤⁿ` is `(B, ε)`-bounded if `Pr[‖x‖ ≤ B] ≥ 1 − ε`. -/
def IsBounded {n : ℕ} (D : PMF (Fin n → ℤ)) (B ε : ℝ) : Prop :=
  1 - ε ≤ (D.toOuterMeasure {x | √(∑ i, ((x i : ℤ) : ℝ) ^ 2) ≤ B}).toReal

/-- **Definition** ([CS15, §1]). `D` over `ℤ` is `(B, δ, ε)`-contained if
`Pr[|x| ∈ [δB, B]] ≥ 1 − ε`. -/
def IsContained (D : PMF ℤ) (B δ ε : ℝ) : Prop :=
  1 - ε ≤ (D.toOuterMeasure {x | δ * B ≤ |(x : ℝ)| ∧ |(x : ℝ)| ≤ B}).toReal

end FheSchemes.LWEtoAGCD
