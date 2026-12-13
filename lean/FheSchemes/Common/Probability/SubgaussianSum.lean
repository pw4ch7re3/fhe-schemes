import FheSchemes.Common.Probability.Subgaussian
import FheSchemes.Common.Probability.Advantage

/-!
# Weighted sums of independent subgaussian integers  ([BIPPS22, §2.2])

`linSumDist c P` is the law of `∑_i c_i X_i` for independent `X_i ← P_i`. Iterating the
Pythagorean additivity of [BIPPS22, §2.2] (`isSubgaussian_linComb`):

* `isSubgaussian_linSumDist` : if `X_i` is `α_i`-subgaussian, `∑ c_i X_i` is
  `√(∑ c_i² α_i²)`-subgaussian;
* `isSubgaussian_linSumDist_of_le` : with `|c_i| ≤ β` and `α_i ≤ α`, it is
  `β α √m`-subgaussian;
* `iid_bind_linSum` : for i.i.d. `E ← χ^m`, the law of `∑ c_i E_i` is `linSumDist c χ`;
* `prob_linSumDist_le` : `Pr[|∑ c_i X_i| ≥ x] ≤ 2 exp(-x² / (2 m β² α²))`.

This is the average-case counterpart of the worst-case bound `∑ |c_i| A ≤ m β A` used by the
correctness theorems of `Schemes/TFHE` (variance `∑ c_i² ϑ` in [CGGI20, Theorems 3.13, 4.1]).
-/

namespace FheSchemes

open PMF

/-- **Definition.** The law of `∑_i c_i X_i`, `X_i ← P_i` independent. -/
noncomputable def linSumDist : {m : ℕ} → (Fin m → ℤ) → (Fin m → PMF ℤ) → PMF ℤ
  | 0, _, _ => PMF.pure 0
  | _ + 1, c, P => (P 0).bind fun x =>
      (linSumDist (fun i => c i.succ) (fun i => P i.succ)).bind fun y => PMF.pure (c 0 * x + 1 * y)

/-- **Theorem.** `linSumDist c (fun _ => χ)` is the law of `∑ c_i E_i` for `E ← χ^m` i.i.d. -/
theorem iid_bind_linSum (χ : PMF ℤ) : ∀ {m : ℕ} (c : Fin m → ℤ),
    (iid χ m).bind (fun E => PMF.pure (∑ i, c i * E i)) = linSumDist c (fun _ => χ)
  | 0, c => by simp [FheSchemes.iid, linSumDist]
  | m + 1, c => by
    rw [iid_succ_bind]
    simp only [linSumDist]
    congr 1; funext x
    rw [← iid_bind_linSum χ (fun i => c i.succ), bind_bind]
    congr 1; funext xs
    rw [PMF.pure_bind, Fin.sum_univ_succ]
    simp

theorem isSubgaussian_pure_zero : IsSubgaussian 0 (PMF.pure 0) := by
  intro t
  simp [mgf]

/-- **Theorem** ([BIPPS22, §2.2], iterated): `∑ c_i X_i` is `√(∑ c_i² α_i²)`-subgaussian. -/
theorem isSubgaussian_linSumDist : ∀ {m : ℕ} (c : Fin m → ℤ) {α : Fin m → ℝ} {P : Fin m → PMF ℤ},
    (∀ i, IsSubgaussian (α i) (P i)) →
      IsSubgaussian (√(∑ i, (c i : ℝ) ^ 2 * α i ^ 2)) (linSumDist c P)
  | 0, c, α, P, _ => by simpa [linSumDist] using isSubgaussian_pure_zero
  | m + 1, c, α, P, hP => by
    have ih := isSubgaussian_linSumDist (fun i => c i.succ) (fun i => hP i.succ)
    have h := isSubgaussian_linComb (hP 0) ih (c 0) 1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)] at h
    simp only [linSumDist]
    rw [Fin.sum_univ_succ]
    simpa using h

theorem IsSubgaussian.mono {α α' : ℝ} {P : PMF ℤ} (h : IsSubgaussian α P) (hα : |α| ≤ α') :
    IsSubgaussian α' P := by
  intro t
  refine (h t).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have : α ^ 2 ≤ α' ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hα) (le_of_abs_le hα); simpa using this
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- **Theorem.** With `|c_i| ≤ β` and `|α_i| ≤ α`: `∑ c_i X_i` is `β α √m`-subgaussian. -/
theorem isSubgaussian_linSumDist_of_le {m : ℕ} (c : Fin m → ℤ) {α β : ℝ} (hβ : 0 ≤ β)
    (hα : 0 ≤ α) (hc : ∀ i, |(c i : ℝ)| ≤ β) {αs : Fin m → ℝ} {P : Fin m → PMF ℤ}
    (hP : ∀ i, IsSubgaussian (αs i) (P i)) (hαs : ∀ i, |αs i| ≤ α) :
    IsSubgaussian (β * α * √m) (linSumDist c P) := by
  refine (isSubgaussian_linSumDist c hP).mono ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [show β * α * √(m : ℝ) = √((m : ℝ) * (β ^ 2 * α ^ 2)) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ,
      Real.sqrt_sq hα]; ring]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, (c i : ℝ) ^ 2 * αs i ^ 2 ≤ ∑ _i : Fin m, β ^ 2 * α ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul (sq_le_sq' (neg_le_of_abs_le (hc i))
          (le_of_abs_le (hc i))) (sq_le_sq' (neg_le_of_abs_le (hαs i)) (le_of_abs_le (hαs i)))
          (sq_nonneg _) (sq_nonneg _)
    _ = (m : ℝ) * (β ^ 2 * α ^ 2) := by simp

/-- **Theorem** (tail bound). `Pr[|∑ c_i X_i| ≥ x] ≤ 2 exp(-x² / (2 (β α √m)²))`. -/
theorem prob_linSumDist_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) {α β : ℝ} (hβ : 0 < β)
    (hα : 0 < α) (hc : ∀ i, |(c i : ℝ)| ≤ β) {αs : Fin m → ℝ} {P : Fin m → PMF ℤ}
    (hP : ∀ i, IsSubgaussian (αs i) (P i)) (hαs : ∀ i, |αs i| ≤ α) {x : ℝ} (hx : 0 ≤ x) :
    prob (linSumDist c P) {z | x ≤ |(z : ℝ)|} ≤
      2 * Real.exp (-(x ^ 2 / (2 * (β * α * √m) ^ 2))) :=
  prob_le_abs_le (isSubgaussian_linSumDist_of_le c hβ.le hα.le hc hP hαs)
    (by have : (0 : ℝ) < m := by exact_mod_cast hm
        positivity) hx

end FheSchemes
