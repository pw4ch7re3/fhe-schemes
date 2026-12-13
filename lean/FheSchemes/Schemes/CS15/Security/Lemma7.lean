/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.SubsetSumUniform

/-!
# CS15 Lemma 7: the leftover hash lemma over `ℤ_{x_0}` ([CS15, §3.3])

"Sample `x_1, …, x_τ ← ℤ_{x_0}` independently, sample `s_1, …, s_τ ← {0, 1}`, and set
`y = Σ_{i=1}^τ s_i x_i mod x_0`. Then `(x_1, …, x_τ, y)` is within statistical distance
`½·√(x_0/2^τ)` from `U(ℤ_{x_0}^{τ+1})`."

The joint probability of `(x, y)` is `x_0^{−τ}·P_x(y)`, where `P_x(y)` is the fraction of
`s ∈ {0,1}^τ` with `Σ s_i x_i = y` (`LeftoverHash.dist`), and the uniform one is
`x_0^{−(τ+1)}`; the statistical distance is half the `ℓ₁` distance. This is the same
statement as [DGHV10, Lemma 4.4], proved from [Reg05, Claim 5.3]
(`LeftoverHash.subsetSum_statDist_le`).
-/

namespace FheSchemes.CS15

open LeftoverHash

/-- **Lemma 7** ([CS15, §3.3]). -/
theorem lemma_7 (x0 τ : ℕ) [NeZero x0] :
    (1 / 2 : ℝ) * ∑ x : Fin τ → ZMod x0, ∑ y : ZMod x0,
        |LeftoverHash.dist x y / (x0 : ℝ) ^ τ - 1 / (x0 : ℝ) ^ (τ + 1)|
      ≤ (1 / 2) * √(x0 / 2 ^ τ) :=
  subsetSum_statDist_le x0 τ

/-- With the paper's parameter choice `τ ≥ log X + 2λ + 2` and `x_0 < X`, the bound of
Lemma 7 is at most `2^{−λ−2}`. -/
theorem lemma_7_param {x0 X τ lam : ℕ} [NeZero x0] (hx0 : x0 ≤ 2 ^ X)
    (hτ : X + 2 * lam + 2 ≤ τ) :
    (1 / 2 : ℝ) * ∑ x : Fin τ → ZMod x0, ∑ y : ZMod x0,
        |LeftoverHash.dist x y / (x0 : ℝ) ^ τ - 1 / (x0 : ℝ) ^ (τ + 1)|
      ≤ 1 / 2 ^ (lam + 2) := by
  refine (lemma_7 x0 τ).trans ?_
  have h1 : (x0 : ℝ) / 2 ^ τ ≤ 1 / 2 ^ (2 * lam + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (x0 : ℝ) * 2 ^ (2 * lam + 2) ≤ 2 ^ X * 2 ^ (2 * lam + 2) := by
          gcongr; exact_mod_cast hx0
      _ = 2 ^ (X + 2 * lam + 2) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ τ := pow_le_pow_right₀ (by norm_num) hτ
  have h2 : √((x0 : ℝ) / 2 ^ τ) ≤ 1 / 2 ^ (lam + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (x0 : ℝ) / 2 ^ τ ≤ 1 / 2 ^ (2 * lam + 2) := h1
      _ = (1 / 2 ^ (lam + 1)) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]; ring_nf
  calc (1 / 2 : ℝ) * √((x0 : ℝ) / 2 ^ τ) ≤ 1 / 2 * (1 / 2 ^ (lam + 1)) := by gcongr
    _ = 1 / 2 ^ (lam + 2) := by rw [pow_succ 2 (lam + 1)]; ring

end FheSchemes.CS15
