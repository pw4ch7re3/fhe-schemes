/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Event
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Subgaussian integer distributions ([BIPPS22, §2.2, Definition 1])

**[BIPPS22, Definition 1].** "A random variable `V` over `ℝ` is `α`-subgaussian if its moment
generating function satisfies `E[exp(t·V)] ≤ exp(α²t²/2)` for all `t ∈ ℝ`."

Noise terms in this project are integers, so we state the definition for `PMF ℤ`, with the
moment generating function computed in `ℝ≥0∞` (no summability side conditions).

## Main results

* `isSubgaussian_linComb` : "Pythagorean additivity" ([BIPPS22, §2.2]): for independent
  `α`-subgaussian `X` and `β`-subgaussian `Y` and `a, b ∈ ℤ`, `a·X + b·Y` is
  `√(a²α² + b²β²)`-subgaussian.
* `prob_le_abs_le` : the tail bound `Pr[|V| ≥ c] ≤ 2·exp(-c²/(2α²))` (Chernoff).
* `prob_unbounded_le` : coordinate-wise subgaussian error vectors are `(B, δ)`-bounded in
  the sense of `Lattice/LPR/DecryptionFailure` ([BGV12, Definition 3]) with
  `δ = 2N·exp(-(B+1)²/(2α²))`. This links the variance-style analyses of the papers to the
  worst-case-plus-failure-probability statements of this project.
-/

namespace FheSchemes

open PMF

/-- **Definition.** The moment generating function `E[exp(t·V)]` of `V ← P`, in `ℝ≥0∞`. -/
noncomputable def mgf (P : PMF ℤ) (t : ℝ) : ENNReal :=
  ∑' x, P x * ENNReal.ofReal (Real.exp (t * x))

/-- **Definition** ([BIPPS22, Definition 1]). `P` is `α`-subgaussian. -/
def IsSubgaussian (α : ℝ) (P : PMF ℤ) : Prop :=
  ∀ t : ℝ, mgf P t ≤ ENNReal.ofReal (Real.exp (α ^ 2 * t ^ 2 / 2))

/-- Expectation of a nonnegative function after a `bind`. -/
lemma tsum_bind_mul {α β : Type*} (P : PMF α) (K : α → PMF β) (f : β → ENNReal) :
    ∑' z, (P.bind K) z * f z = ∑' x, P x * ∑' z, K x z * f z := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp_rw [← ENNReal.tsum_mul_left, mul_assoc]

lemma tsum_pure_mul {β : Type*} (w : β) (f : β → ENNReal) :
    ∑' z, (PMF.pure w) z * f z = f w := by
  rw [tsum_eq_single w]
  · simp
  · intro z hz; simp [PMF.pure_apply, hz]

/-- **Theorem** (Pythagorean additivity, [BIPPS22, §2.2]). -/
theorem isSubgaussian_linComb {α β : ℝ} {P Q : PMF ℤ} (hP : IsSubgaussian α P)
    (hQ : IsSubgaussian β Q) (a b : ℤ) :
    IsSubgaussian (√(a ^ 2 * α ^ 2 + b ^ 2 * β ^ 2))
      (P.bind fun x => Q.bind fun y => PMF.pure (a * x + b * y)) := by
  intro t
  have hmgf : mgf (P.bind fun x => Q.bind fun y => PMF.pure (a * x + b * y)) t
      = mgf P (t * a) * mgf Q (t * b) := by
    unfold mgf
    rw [tsum_bind_mul]
    simp_rw [tsum_bind_mul, tsum_pure_mul]
    have e : ∀ x y : ℤ, ENNReal.ofReal (Real.exp (t * ((a * x + b * y : ℤ) : ℝ)))
        = ENNReal.ofReal (Real.exp (t * a * x)) * ENNReal.ofReal (Real.exp (t * b * y)) := by
      intro x y
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      push_cast; ring_nf
    simp_rw [e]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    ring
  rw [hmgf]
  refine (mul_le_mul' (hP _) (hQ _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    Real.sq_sqrt (by positivity)]
  congr 2; ring

/-- Chernoff step: `Pr[c ≤ ε·V]·exp(t·c) ≤ E[exp(t·ε·V)]` for `t ≥ 0`. -/
lemma toOuterMeasure_mul_exp_le (P : PMF ℤ) (ε c t : ℝ) (ht : 0 ≤ t) :
    P.toOuterMeasure {x | c ≤ ε * x} * ENNReal.ofReal (Real.exp (t * c)) ≤ mgf P (t * ε) := by
  rw [toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ {x : ℤ | c ≤ ε * x}
  · rw [Set.indicator_of_mem hx]
    have : c ≤ ε * x := hx
    have h := mul_le_mul_of_nonneg_left this ht
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))) _
  · rw [Set.indicator_of_notMem hx, zero_mul]; simp

/-- One-sided tail: `Pr[c ≤ ε·V] ≤ exp(-c²/(2α²))` for `ε = ±1`, `c ≥ 0`, `α > 0`. -/
lemma prob_le_mul_le {α : ℝ} {P : PMF ℤ} (hP : IsSubgaussian α P) (hα : 0 < α) {ε : ℝ}
    (hε : ε ^ 2 = 1) {c : ℝ} (hc : 0 ≤ c) :
    prob P {x | c ≤ ε * x} ≤ Real.exp (-(c ^ 2 / (2 * α ^ 2))) := by
  set t := c / α ^ 2 with htdef
  have ht : 0 ≤ t := by positivity
  have h1 := (toOuterMeasure_mul_exp_le P ε c t ht).trans (hP (t * ε))
  have hpos : ENNReal.ofReal (Real.exp (t * c)) ≠ 0 := by
    simpa using Real.exp_pos (t * c)
  have h2 : P.toOuterMeasure {x | c ≤ ε * x}
      ≤ ENNReal.ofReal (Real.exp (α ^ 2 * (t * ε) ^ 2 / 2))
          / ENNReal.ofReal (Real.exp (t * c)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mpr h1
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub] at h2
  have e : α ^ 2 * (t * ε) ^ 2 / 2 - t * c = -(c ^ 2 / (2 * α ^ 2)) := by
    rw [mul_pow, hε, htdef]; field_simp; ring
  rw [e] at h2
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2

/-- **Theorem** (tail bound). `Pr[|V| ≥ c] ≤ 2·exp(-c²/(2α²))`. -/
theorem prob_le_abs_le {α : ℝ} {P : PMF ℤ} (hP : IsSubgaussian α P) (hα : 0 < α) {c : ℝ}
    (hc : 0 ≤ c) : prob P {x | c ≤ |(x : ℝ)|} ≤ 2 * Real.exp (-(c ^ 2 / (2 * α ^ 2))) := by
  have hsub : {x : ℤ | c ≤ |(x : ℝ)|} ⊆ {x | c ≤ 1 * x} ∪ {x | c ≤ (-1) * x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.mp hx with h | h
    · right; linarith
    · left; linarith
  refine (prob_mono P hsub).trans ((prob_union_le P _ _).trans ?_)
  have h1 := prob_le_mul_le hP hα (ε := 1) (by norm_num) hc
  have h2 := prob_le_mul_le hP hα (ε := -1) (by norm_num) hc
  linarith

/-- Integer form: `Pr[|V| > B] ≤ 2·exp(-(B+1)²/(2α²))`. -/
theorem prob_not_abs_le {α : ℝ} {P : PMF ℤ} (hP : IsSubgaussian α P) (hα : 0 < α) {B : ℤ}
    (hB : 0 ≤ B) : prob P {x | ¬ |x| ≤ B} ≤ 2 * Real.exp (-(((B : ℝ) + 1) ^ 2 / (2 * α ^ 2))) := by
  refine (prob_mono P fun x hx => ?_).trans (prob_le_abs_le hP hα (by positivity))
  simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
  have h1 : B + 1 ≤ |x| := Int.add_one_le_iff.mpr hx
  have h2 : ((B + 1 : ℤ) : ℝ) ≤ ((|x| : ℤ) : ℝ) := Int.cast_le.mpr h1
  push_cast at h2
  exact h2

/-- Union bound over finitely many events. -/
lemma prob_iUnion_le {α ι : Type*} (P : PMF α) (s : Finset ι) (E : ι → Set α) :
    prob P (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, prob P (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (prob_union_le P _ _).trans (by linarith)

/-- **Theorem.** If every coordinate of an error vector `x ← χ` is `α`-subgaussian, then
`Pr[‖x‖∞ > B] ≤ 2N·exp(-(B+1)²/(2α²))`, i.e. `χ` is `(B, δ)`-bounded in the sense of
`LPR.prob_decrypt_ne_le` ([BGV12, Definition 3] with an explicit `δ`). -/
theorem prob_unbounded_le {N : ℕ} {α : ℝ} {χ : PMF (Fin N → ℤ)}
    (hχ : ∀ i, IsSubgaussian α (χ.map fun x => x i)) (hα : 0 < α) {B : ℤ} (hB : 0 ≤ B) :
    prob χ {x | ¬ ∀ i, |x i| ≤ B}
      ≤ 2 * N * Real.exp (-(((B : ℝ) + 1) ^ 2 / (2 * α ^ 2))) := by
  have hsub : {x : Fin N → ℤ | ¬ ∀ i, |x i| ≤ B}
      ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)), (fun x => x i) ⁻¹' {y | ¬ |y| ≤ B} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_ofPred_eq,
      exists_true_left]
    exact ⟨i, hi⟩
  refine (prob_mono χ hsub).trans ((prob_iUnion_le χ _ _).trans ?_)
  have : ∀ i, prob χ ((fun x : Fin N → ℤ => x i) ⁻¹' {y | ¬ |y| ≤ B})
      ≤ 2 * Real.exp (-(((B : ℝ) + 1) ^ 2 / (2 * α ^ 2))) := by
    intro i
    rw [← prob_map]
    exact prob_not_abs_le (hχ i) hα hB
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FheSchemes
