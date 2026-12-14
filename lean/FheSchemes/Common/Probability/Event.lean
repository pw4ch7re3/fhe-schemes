/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probabilities of events

`prob P E = Pr_{x ← P}[x ∈ E]` as a real number, with the few rules that decryption-failure
bounds need: monotonicity, the union bound, and conditioning on the first step of a
two-step experiment (`prob_bind_le_add`), which is how "except with probability `δ` the
coins are small, and then decryption is correct" is turned into "decryption fails with
probability at most `δ`".
-/

namespace FheSchemes

open PMF MeasureTheory

variable {α β : Type*}

/-- **Definition.** `Pr_{x ← P}[x ∈ E]`. -/
noncomputable def prob (P : PMF α) (E : Set α) : ℝ := (P.toOuterMeasure E).toReal

lemma toOuterMeasure_le_one (P : PMF α) (E : Set α) : P.toOuterMeasure E ≤ 1 := by
  have h : P.toOuterMeasure Set.univ = 1 := by
    rw [toOuterMeasure_apply, Set.indicator_univ, P.tsum_coe]
  rw [← h]
  exact measure_mono (Set.subset_univ E)

lemma toOuterMeasure_ne_top (P : PMF α) (E : Set α) : P.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one P E)

lemma prob_nonneg (P : PMF α) (E : Set α) : 0 ≤ prob P E := ENNReal.toReal_nonneg

lemma prob_le_one (P : PMF α) (E : Set α) : prob P E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one P E)

/-- **Theorem** (monotonicity). -/
lemma prob_mono (P : PMF α) {E F : Set α} (h : E ⊆ F) : prob P E ≤ prob P F :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top P F) (measure_mono h)

/-- **Theorem** (union bound). -/
lemma prob_union_le (P : PMF α) (E F : Set α) : prob P (E ∪ F) ≤ prob P E + prob P F := by
  unfold prob
  rw [← ENNReal.toReal_add (toOuterMeasure_ne_top P E) (toOuterMeasure_ne_top P F)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨toOuterMeasure_ne_top P E, toOuterMeasure_ne_top P F⟩) (measure_union_le E F)

@[simp] lemma prob_pure (x : α) (E : Set α) [Decidable (x ∈ E)] :
    prob (PMF.pure x) E = if x ∈ E then 1 else 0 := by
  unfold prob
  rw [toOuterMeasure_pure_apply]
  split_ifs <;> simp

lemma prob_pure_of_not_mem {x : α} {E : Set α} (h : x ∉ E) : prob (PMF.pure x) E = 0 := by
  classical
  simp [h]

lemma prob_map (P : PMF α) (f : α → β) (E : Set β) : prob (P.map f) E = prob P (f ⁻¹' E) := by
  unfold prob; rw [toOuterMeasure_map_apply]

/-- **Theorem** (conditioning on the first step). If, for every first-step outcome `a`
outside a bad set `B`, the second step lands in `E` with probability at most `δ`, then the
whole experiment lands in `E` with probability at most `Pr[B] + δ`. -/
theorem prob_bind_le_add (P : PMF α) (K : α → PMF β) (E : Set β) (B : Set α) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a ∉ B, prob (K a) E ≤ δ) :
    prob (P.bind K) E ≤ prob P B + δ := by
  have hK : ∀ a, (K a).toOuterMeasure E ≤ B.indicator 1 a + ENNReal.ofReal δ := by
    intro a
    by_cases ha : a ∈ B
    · rw [Set.indicator_of_mem ha]
      exact (toOuterMeasure_le_one _ _).trans le_self_add
    · rw [Set.indicator_of_notMem ha]
      simp only [zero_add]
      exact (ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (h a ha))
  have hsum : (P.bind K).toOuterMeasure E ≤ P.toOuterMeasure B + ENNReal.ofReal δ := by
    rw [toOuterMeasure_bind_apply, toOuterMeasure_apply]
    calc ∑' a, P a * (K a).toOuterMeasure E
        ≤ ∑' a, (B.indicator P a + P a * ENNReal.ofReal δ) := by
          refine tsum_le_tsum fun a => ?_
          refine (mul_le_mul_right (hK a) _).trans (le_of_eq ?_)
          rw [mul_add]
          congr 1
          by_cases ha : a ∈ B <;> simp [ha]
      _ = ∑' a, B.indicator P a + ENNReal.ofReal δ := by
          rw [tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
  unfold prob
  rw [← ENNReal.toReal_ofReal hδ, ← ENNReal.toReal_add (toOuterMeasure_ne_top P B)
    ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top P B,
    ENNReal.ofReal_ne_top⟩) hsum

/-- **Theorem** (averaging). If every second step lands in `E` with probability at most
`δ`, so does the whole experiment. -/
theorem prob_bind_le (P : PMF α) (K : α → PMF β) (E : Set β) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a, prob (K a) E ≤ δ) : prob (P.bind K) E ≤ δ := by
  have := prob_bind_le_add P K E ∅ hδ fun a _ => h a
  simpa [prob] using this

end FheSchemes
