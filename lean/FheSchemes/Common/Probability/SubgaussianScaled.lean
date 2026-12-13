/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Subgaussian

/-!
# Tail of a real-scaled sum of independent subgaussian integers

Modulus switching multiplies an integer error by the real factor `q/Q`, so the result is no
longer an integer random variable. [BIPPS22, §2.2] ("Pythagorean additivity") still applies to
`a·X + Y` for real `a`: the moment generating function factors and
`E[exp(t(aX + Y))] ≤ exp((a²α² + β²) t²/2)`. We state the consequence we need, the Chernoff
tail bound, directly on the pair `(X, Y)`.

* `prob_scaledSum_le` : for independent `α`-subgaussian `X` and `β`-subgaussian `Y` and real
  `a`, `Pr[|aX + Y| ≥ c] ≤ 2 exp(−c²/(2(a²α² + β²)))`.
* `prob_near_scaledSum_le` : the same for any `g(X, Y)` within `B` of `aX + Y`, at threshold
  `B + c` (a bounded deterministic rounding term on top).
-/

namespace FheSchemes

open PMF

/-- **Definition.** The pair `(X, Y)` of independent samples `X ← P`, `Y ← Q`. -/
noncomputable def indepPair (P Q : PMF ℤ) : PMF (ℤ × ℤ) :=
  P.bind fun x => Q.bind fun y => PMF.pure (x, y)

/-- The moment generating function of `ε(aX + Y)` factors over the independent pair. -/
lemma tsum_indepPair_exp (P Q : PMF ℤ) (a s : ℝ) :
    ∑' z, indepPair P Q z * ENNReal.ofReal (Real.exp (s * (a * z.1 + z.2)))
      = mgf P (s * a) * mgf Q s := by
  unfold indepPair mgf
  rw [tsum_bind_mul]
  simp_rw [tsum_bind_mul, tsum_pure_mul]
  have e : ∀ x y : ℤ, ENNReal.ofReal (Real.exp (s * (a * x + y)))
      = ENNReal.ofReal (Real.exp (s * a * x)) * ENNReal.ofReal (Real.exp (s * y)) := by
    intro x y
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  simp_rw [e]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  ring

/-- One-sided tail of `aX + Y` (`ε = ±1`). -/
lemma prob_scaledSum_one_le {α β : ℝ} {P Q : PMF ℤ} (hP : IsSubgaussian α P)
    (hQ : IsSubgaussian β Q) (a : ℝ) (hs : 0 < a ^ 2 * α ^ 2 + β ^ 2) {ε : ℝ} (hε : ε ^ 2 = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    prob (indepPair P Q) {z | c ≤ ε * (a * z.1 + z.2)}
      ≤ Real.exp (-(c ^ 2 / (2 * (a ^ 2 * α ^ 2 + β ^ 2)))) := by
  set S := a ^ 2 * α ^ 2 + β ^ 2 with hS
  set t := c / S with htdef
  have ht : 0 ≤ t := by positivity
  -- Chernoff
  have h1 : (indepPair P Q).toOuterMeasure {z | c ≤ ε * (a * z.1 + z.2)}
      * ENNReal.ofReal (Real.exp (t * c))
      ≤ ∑' z, indepPair P Q z * ENNReal.ofReal (Real.exp ((t * ε) * (a * z.1 + z.2))) := by
    rw [toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ {z : ℤ × ℤ | c ≤ ε * (a * z.1 + z.2)}
    · rw [Set.indicator_of_mem hz]
      have : c ≤ ε * (a * z.1 + z.2) := hz
      have h := mul_le_mul_of_nonneg_left this ht
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        rw [mul_assoc]; exact h))) _
    · rw [Set.indicator_of_notMem hz, zero_mul]; simp
  rw [tsum_indepPair_exp] at h1
  have h2 := h1.trans (mul_le_mul' (hP (t * ε * a)) (hQ (t * ε)))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h2
  have hpos : ENNReal.ofReal (Real.exp (t * c)) ≠ 0 := by simpa using Real.exp_pos (t * c)
  have h3 := (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mpr h2
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub] at h3
  have e : α ^ 2 * (t * ε * a) ^ 2 / 2 + β ^ 2 * (t * ε) ^ 2 / 2 - t * c
      = -(c ^ 2 / (2 * S)) := by
    have : (t * ε * a) ^ 2 = t ^ 2 * a ^ 2 := by rw [mul_pow, mul_pow, hε]; ring
    have h' : (t * ε) ^ 2 = t ^ 2 := by rw [mul_pow, hε, mul_one]
    rw [this, h', htdef]; field_simp; rw [hS]; ring
  rw [e] at h3
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h3

/-- **Theorem** (tail of a real-scaled sum, [BIPPS22, §2.2] additivity with real weights).
`Pr[|aX + Y| ≥ c] ≤ 2 exp(−c²/(2(a²α² + β²)))` for independent `α`- and `β`-subgaussian
`X`, `Y`. -/
theorem prob_scaledSum_le {α β : ℝ} {P Q : PMF ℤ} (hP : IsSubgaussian α P)
    (hQ : IsSubgaussian β Q) (a : ℝ) (hs : 0 < a ^ 2 * α ^ 2 + β ^ 2) {c : ℝ} (hc : 0 ≤ c) :
    prob (indepPair P Q) {z | c ≤ |a * z.1 + z.2|}
      ≤ 2 * Real.exp (-(c ^ 2 / (2 * (a ^ 2 * α ^ 2 + β ^ 2)))) := by
  have hsub : {z : ℤ × ℤ | c ≤ |a * z.1 + z.2|}
      ⊆ {z | c ≤ 1 * (a * z.1 + z.2)} ∪ {z | c ≤ (-1) * (a * z.1 + z.2)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rcases le_abs'.mp hz with h | h
    · right; linarith
    · left; linarith
  refine (prob_mono _ hsub).trans ((prob_union_le _ _ _).trans ?_)
  have h1 := prob_scaledSum_one_le hP hQ a hs (ε := 1) (by norm_num) hc
  have h2 := prob_scaledSum_one_le hP hQ a hs (ε := -1) (by norm_num) hc
  linarith

/-- **Theorem.** If `g(x, y)` is within `B` of `a x + y` for all `x, y`, then
`Pr[|g(X, Y)| ≥ B + c] ≤ 2 exp(−c²/(2(a²α² + β²)))`. -/
theorem prob_near_scaledSum_le {α β : ℝ} {P Q : PMF ℤ} (hP : IsSubgaussian α P)
    (hQ : IsSubgaussian β Q) (a : ℝ) (hs : 0 < a ^ 2 * α ^ 2 + β ^ 2) (g : ℤ → ℤ → ℤ) {B : ℝ}
    (hg : ∀ x y, |(g x y : ℝ) - (a * x + y)| ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    prob (P.bind fun x => Q.bind fun y => PMF.pure (g x y)) {z | B + c ≤ |(z : ℝ)|}
      ≤ 2 * Real.exp (-(c ^ 2 / (2 * (a ^ 2 * α ^ 2 + β ^ 2)))) := by
  have hmap : (P.bind fun x => Q.bind fun y => PMF.pure (g x y))
      = (indepPair P Q).map fun z => g z.1 z.2 := by
    simp [indepPair, PMF.map_bind, PMF.pure_map]
  rw [hmap, prob_map]
  refine (prob_mono _ fun z hz => ?_).trans (prob_scaledSum_le hP hQ a hs hc)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
  have := hg z.1 z.2
  have h1 := abs_sub_abs_le_abs_sub ((g z.1 z.2 : ℤ) : ℝ) (a * z.1 + z.2)
  linarith

end FheSchemes
