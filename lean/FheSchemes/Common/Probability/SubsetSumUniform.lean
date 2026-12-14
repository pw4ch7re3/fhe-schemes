/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.LeftoverHash
import Mathlib.Data.ZMod.Basic

/-!
# Random subset sums mod `M` are close to uniform ([DGHV10, Lemma 4.4])

"Set `x_1, …, x_T ← ℤ_M` uniformly and independently, set `s ← {0,1}^T`, and set
`x_{T+1} ← Σ s_i·x_i mod M`. Then `(x_1, …, x_T, x_{T+1})` is `½·√(M/2^T)`-uniform over
`ℤ_M^{T+1}`." The paper derives it from the leftover hash lemma for the 2-universal family
`h_x(s) = Σ s_i x_i`; it is exactly [Reg05, Claim 5.3] for `G = ℤ_M`
(`LeftoverHash.expected_statDist_le`).

The joint probability of `(x, h)` is `M^{−T}·P_x(h)`, the uniform one is `M^{−(T+1)}`, and the
statistical distance is half the `ℓ₁` distance.
-/

namespace FheSchemes.LeftoverHash

/-- **Lemma 4.4** ([DGHV10, §4.1]): the statistical distance between
`(x_1, …, x_T, Σ s_i x_i mod M)` and the uniform distribution on `ℤ_M^{T+1}` is at most
`½·√(M/2^T)`. -/
theorem subsetSum_statDist_le (M T : ℕ) [NeZero M] :
    (1 / 2 : ℝ) * ∑ x : Fin T → ZMod M, ∑ h : ZMod M,
        |dist x h / (M : ℝ) ^ T - 1 / (M : ℝ) ^ (T + 1)| ≤ (1 / 2) * √(M / 2 ^ T) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hcard : (Fintype.card (ZMod M) : ℝ) = M := by rw [ZMod.card]
  have h := expected_statDist_le (G := ZMod M) (l := T)
  rw [hcard] at h
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by norm_num)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hMT : (0 : ℝ) < (M : ℝ) ^ T := by positivity
  rw [show dist x h / (M : ℝ) ^ T - 1 / (M : ℝ) ^ (T + 1) = (dist x h - 1 / M) / (M : ℝ) ^ T by
    field_simp; ring, abs_div, abs_of_pos hMT]

end FheSchemes.LeftoverHash
