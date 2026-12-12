import FheSchemes.Common.Probability.SubgaussianSum

/-!
# Adaptive sums of subgaussian terms

In blind rotation the error added at step `i` is a linear form in fresh key errors whose
weights (decomposition digits) depend on everything computed before. The independence of
`SubgaussianSum` does not cover this; what holds is that each new term is subgaussian
*conditionally on the past*. We model a process with state `S` and accumulated error in `ℤ`:

* `stepDist P K` : draw `(s, x) ← P`, then `(s', y) ← K s`, output `(s', x + y)`;
* `isSubgaussian_stepDist` : if the error of `P` is `α`-subgaussian and, for every state `s`,
  the new term of `K s` is `β`-subgaussian, the new error is `√(α² + β²)`-subgaussian
  (the conditional form of the Pythagorean additivity of [BIPPS22, §2.2]);
* `procDist`, `isSubgaussian_procDist` : `n` steps give `√(α² + n β²)`;
  `isSubgaussian_procDist_sum` : with step-dependent proxies `β_i`, `√(α² + ∑_{i<n} β_i²)`.
-/

namespace FheSchemes

open PMF

variable {S : Type*}

theorem mgf_map_snd (P : PMF (S × ℤ)) (t : ℝ) :
    mgf (P.map Prod.snd) t = ∑' p, P p * ENNReal.ofReal (Real.exp (t * p.2)) := by
  unfold mgf
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  simp_rw [Function.comp_apply, tsum_pure_mul]

/-- **Definition.** One step of the process: `(s, x) ← P`, `(s', y) ← K s`, `(s', x + y)`. -/
noncomputable def stepDist (P : PMF (S × ℤ)) (K : S → PMF (S × ℤ)) : PMF (S × ℤ) :=
  P.bind fun p => (K p.1).bind fun q => PMF.pure (q.1, p.2 + q.2)

/-- **Theorem** (conditional Pythagorean additivity). -/
theorem isSubgaussian_stepDist {α β : ℝ} {P : PMF (S × ℤ)} {K : S → PMF (S × ℤ)}
    (hP : IsSubgaussian α (P.map Prod.snd)) (hK : ∀ s, IsSubgaussian β ((K s).map Prod.snd)) :
    IsSubgaussian (√(α ^ 2 + β ^ 2)) ((stepDist P K).map Prod.snd) := by
  intro t
  rw [mgf_map_snd, stepDist, tsum_bind_mul]
  simp_rw [tsum_bind_mul, tsum_pure_mul]
  have e : ∀ (p q : S × ℤ), ENNReal.ofReal (Real.exp (t * ((p.2 + q.2 : ℤ) : ℝ))) =
      ENNReal.ofReal (Real.exp (t * p.2)) * ENNReal.ofReal (Real.exp (t * q.2)) := by
    intro p q
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; push_cast; ring_nf
  simp_rw [e]
  have h1 : ∀ p : S × ℤ, ∑' q, K p.1 q * (ENNReal.ofReal (Real.exp (t * p.2)) *
      ENNReal.ofReal (Real.exp (t * q.2))) =
      ENNReal.ofReal (Real.exp (t * p.2)) * mgf ((K p.1).map Prod.snd) t := by
    intro p
    rw [mgf_map_snd, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun q => by ring
  simp_rw [h1]
  calc ∑' p, P p * (ENNReal.ofReal (Real.exp (t * p.2)) * mgf ((K p.1).map Prod.snd) t)
      ≤ ∑' p, P p * (ENNReal.ofReal (Real.exp (t * p.2)) *
          ENNReal.ofReal (Real.exp (β ^ 2 * t ^ 2 / 2))) :=
        ENNReal.tsum_le_tsum fun p => by gcongr; exact hK p.1 t
    _ = mgf (P.map Prod.snd) t * ENNReal.ofReal (Real.exp (β ^ 2 * t ^ 2 / 2)) := by
        rw [mgf_map_snd, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun p => by ring
    _ ≤ ENNReal.ofReal (Real.exp (α ^ 2 * t ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (β ^ 2 * t ^ 2 / 2)) := by gcongr; exact hP t
    _ = ENNReal.ofReal (Real.exp (√(α ^ 2 + β ^ 2) ^ 2 * t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          Real.sq_sqrt (by positivity)]
        congr 2; ring

/-- **Definition.** `n` steps with kernels `K 0, …, K (n−1)`. -/
noncomputable def procDist (P : PMF (S × ℤ)) (K : ℕ → S → PMF (S × ℤ)) : ℕ → PMF (S × ℤ)
  | 0 => P
  | n + 1 => stepDist (procDist P K n) (K n)

/-- **Theorem.** After `n` steps, each conditionally `β`-subgaussian, the error is
`√(α² + n β²)`-subgaussian. -/
theorem isSubgaussian_procDist {α β : ℝ} {P : PMF (S × ℤ)} {K : ℕ → S → PMF (S × ℤ)}
    (hP : IsSubgaussian α (P.map Prod.snd))
    (hK : ∀ i s, IsSubgaussian β ((K i s).map Prod.snd)) :
    ∀ n : ℕ, IsSubgaussian (√(α ^ 2 + (n : ℝ) * β ^ 2)) ((procDist P K n).map Prod.snd)
  | 0 => by
    simp only [procDist, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.sqrt_sq_eq_abs]
    exact hP.mono le_rfl
  | n + 1 => by
    have h := isSubgaussian_stepDist (isSubgaussian_procDist hP hK n) (hK n)
    rw [Real.sq_sqrt (by positivity)] at h
    simp only [procDist]
    convert h using 2
    push_cast; ring

/-- **Theorem.** After `n` steps, step `i` conditionally `β_i`-subgaussian, the error is
`√(α² + ∑_{i<n} β_i²)`-subgaussian. -/
theorem isSubgaussian_procDist_sum {α : ℝ} {β : ℕ → ℝ} {P : PMF (S × ℤ)}
    {K : ℕ → S → PMF (S × ℤ)} (hP : IsSubgaussian α (P.map Prod.snd))
    (hK : ∀ i s, IsSubgaussian (β i) ((K i s).map Prod.snd)) :
    ∀ n : ℕ, IsSubgaussian (√(α ^ 2 + ∑ i ∈ Finset.range n, β i ^ 2))
      ((procDist P K n).map Prod.snd)
  | 0 => by
    simp only [procDist, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [Real.sqrt_sq_eq_abs]
    exact hP.mono le_rfl
  | n + 1 => by
    have h := isSubgaussian_stepDist (isSubgaussian_procDist_sum hP hK n) (hK n)
    rw [Real.sq_sqrt (by positivity)] at h
    simp only [procDist]
    convert h using 2
    rw [Finset.sum_range_succ]; ring

end FheSchemes
