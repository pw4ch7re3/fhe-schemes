/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Rejection sampling

A loop "sample `x ← P`; if `x ∉ A`, resample" outputs `P` conditioned on `A`, i.e. `P.filter A`.
[SS11, proof of Lemma 3.6]: "The probability under scope is lower than the probability of the
same event without rejection, divided by the acceptance probability" (`toOuterMeasure_filter_le`).
-/

namespace FheSchemes

variable {α : Type*}

/-- **Lemma.** `Pr_{P | A}[E] ≤ Pr_P[E]/Pr_P[A]`. -/
theorem toOuterMeasure_filter_le (P : PMF α) (A : Set α) (h : ∃ a ∈ A, a ∈ P.support)
    (E : Set α) : (P.filter A h).toOuterMeasure E ≤ P.toOuterMeasure E / P.toOuterMeasure A := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  by_cases hE : x ∈ E <;> by_cases hA : x ∈ A <;>
    simp [hE, hA, Set.indicator, PMF.filter_apply]

end FheSchemes
