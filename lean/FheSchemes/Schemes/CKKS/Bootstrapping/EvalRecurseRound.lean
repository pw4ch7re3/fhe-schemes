/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Bootstrapping.EvalRecurse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Rounding of the scaled constants in `EvalRecurse` ([BMTH21, §3.2, Algorithm 2, lines 5–9])

The leaves of [BMTH21, Algorithm 2] multiply the baby-step ciphertexts `T_i` (scale `Δ_{T_i}`)
by the *rounded* constants `⌊c_i · Δ · q_{T_d} / Δ_{T_i}⌉` (line 7; `⌊c_0 · Δ · q_{T_d}⌉` for
`T_0 = 1`, line 5) and rescale by `q_{T_d}` (line 9). `EvalRecurse` (`evalRec`, `evalRecScale`)
treats these constants exactly; here we add the rounding, on plaintext values (the CKKS noise of
the homomorphic operations is not included).

* `evalRecRound` : the scaled value computed by Algorithm 2 with rounded leaf constants, where
  `T_i(t)` is encrypted at scale `Δb i` (`Δb 0 = 1` for line 5) and the giant steps
  `T_{2^j}` at scale `ΔT j`, rescaled by `qT j` (lines 13–19).
* `abs_evalRecRound_sub_le` : on `[−1, 1]`, if `Δb i ≤ β · q_leaf` and `ΔT j ≤ qT j`, then
  `|evalRecRound − Δ·p(t)| ≤ 2^m · β / 2`: each of the `2^m` coefficients of the leaves adds a
  rounding error at most `1/2 · Δ_{T_i}/q_{T_d}`, and the quotient branch is multiplied by
  `Δ_T |T_{2^j}(t)| / q_T ≤ 1`. Dividing by `Δ`, the message error is `2^m β / (2Δ)`.
* `abs_eval_T_le_one` : `|T_n(t)| ≤ 1` on `[−1, 1]`.
-/

namespace FheSchemes.CKKS.Bootstrapping

open Polynomial FheSchemes.Approx
open Polynomial.Chebyshev (T)

/-- **Theorem.** `|T_n(t)| ≤ 1` for `t ∈ [−1, 1]`. -/
theorem abs_eval_T_le_one (n : ℤ) {x : ℝ} (hx : |x| ≤ 1) : |(T ℝ n).eval x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [← Real.cos_arccos h1 h2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- **Algorithm** ([BMTH21, Algorithm 2], leaves, lines 5–9): `Σ_{i<len} ⌊c_i Δ q / Δb_i⌉ ·
(Δb_i T_i(t)) / q`. -/
noncomputable def leafRound (Δb : ℕ → ℝ) (qLeaf Δ : ℝ) (c : ℕ → ℝ) (len : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range len,
    (round (c i * Δ * qLeaf / Δb i) : ℝ) * (Δb i * (T ℝ i).eval x) / qLeaf

/-- **Algorithm** ([BMTH21, Algorithm 2] with rounded constants, plaintext values): the scaled
value of `EvalRecurse(Δ, m, l, p)` at `t = x`. -/
noncomputable def evalRecRound (D : ScaleData) (Δb : ℕ → ℝ) (l : ℕ) (x : ℝ) :
    ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, Δ, c => leafRound Δb D.qLeaf Δ c 1 x
  | m + 1, Δ, c =>
    if m + 1 ≤ l then leafRound Δb D.qLeaf Δ c (2 ^ (m + 1)) x
    else evalRecRound D Δb l x m (Δ * D.qT m / D.ΔT m) (chebQuot c (2 ^ m)) *
        (D.ΔT m * (T ℝ ((2 ^ m : ℕ) : ℤ)).eval x) / D.qT m +
      evalRecRound D Δb l x m Δ (chebRem c (2 ^ m))

theorem abs_leafRound_sub_le {Δb : ℕ → ℝ} {qLeaf β : ℝ} (hq : 0 < qLeaf)
    (hb : ∀ i, 0 < Δb i) (hβ : ∀ i, Δb i ≤ β * qLeaf) (Δ : ℝ) (c : ℕ → ℝ) (len : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    |leafRound Δb qLeaf Δ c len x - Δ * (chebSum c len).eval x| ≤ len * β / 2 := by
  have hexact : Δ * (chebSum c len).eval x = ∑ i ∈ Finset.range len,
      (c i * Δ * qLeaf / Δb i) * (Δb i * (T ℝ i).eval x) / qLeaf := by
    rw [chebSum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C]
    field_simp [(hb i).ne', hq.ne']
  rw [hexact, leafRound, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range len,
      |(round (c i * Δ * qLeaf / Δb i) : ℝ) * (Δb i * (T ℝ i).eval x) / qLeaf -
        (c i * Δ * qLeaf / Δb i) * (Δb i * (T ℝ i).eval x) / qLeaf| ≤ β / 2 := by
    intro i _
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (hb i)]
    have hr : |(round (c i * Δ * qLeaf / Δb i) : ℝ) - c i * Δ * qLeaf / Δb i| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round _
    have hT := abs_eval_T_le_one (i : ℤ) hx
    rw [div_le_iff₀ hq]
    calc |(round (c i * Δ * qLeaf / Δb i) : ℝ) - c i * Δ * qLeaf / Δb i| *
          (Δb i * |(T ℝ i).eval x|)
        ≤ 1 / 2 * (Δb i * 1) := by
          apply mul_le_mul hr (mul_le_mul_of_nonneg_left hT (hb i).le) (by have := (hb i).le; positivity)
            (by norm_num)
      _ ≤ β / 2 * qLeaf := by have := hβ i; linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Theorem** ([BMTH21, Algorithm 2] with the rounding of lines 5, 7; worst case, our bound).
On `[−1, 1]`, with `Δ_{T_i} ≤ β · q_leaf` for the baby steps and `Δ_{T_{2^j}} ≤ q_{T_{2^j}}`
for the giant steps, the scaled output differs from `Δ · p(t)` by at most `2^m β / 2`. -/
theorem abs_evalRecRound_sub_le (D : ScaleData) {Δb : ℕ → ℝ} {β : ℝ} (hq : 0 < D.qLeaf)
    (hb : ∀ i, 0 < Δb i) (hβ : ∀ i, Δb i ≤ β * D.qLeaf) (hT : ∀ j, 0 < D.ΔT j)
    (hqT : ∀ j, 0 < D.qT j) (hTq : ∀ j, D.ΔT j ≤ D.qT j) (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∀ (m : ℕ) (Δ : ℝ) (c : ℕ → ℝ),
      |evalRecRound D Δb l x m Δ c - Δ * (chebSum c (2 ^ m)).eval x| ≤ 2 ^ m * β / 2
  | 0, Δ, c => by
    have := abs_leafRound_sub_le hq hb hβ Δ c 1 hx
    simpa [evalRecRound] using this
  | m + 1, Δ, c => by
    unfold evalRecRound
    split_ifs with hl
    · have := abs_leafRound_sub_le hq hb hβ Δ c (2 ^ (m + 1)) hx
      push_cast at this; exact this
    · have hsplit : chebSum c (2 ^ (m + 1)) =
          T ℝ ((2 ^ m : ℕ) : ℤ) * chebSum (chebQuot c (2 ^ m)) (2 ^ m) +
            chebSum (chebRem c (2 ^ m)) (2 ^ m) := by
        rw [← evalRec_eq l (m + 1), ← evalRec_eq l m, ← evalRec_eq l m]
        simp only [evalRec, hl, if_false]
      set Δ' := Δ * D.qT m / D.ΔT m with hΔ'
      have ih1 := abs_evalRecRound_sub_le D hq hb hβ hT hqT hTq l hx m Δ' (chebQuot c (2 ^ m))
      have ih2 := abs_evalRecRound_sub_le D hq hb hβ hT hqT hTq l hx m Δ (chebRem c (2 ^ m))
      set A := evalRecRound D Δb l x m Δ' (chebQuot c (2 ^ m))
      set a := (chebSum (chebQuot c (2 ^ m)) (2 ^ m)).eval x
      set B := evalRecRound D Δb l x m Δ (chebRem c (2 ^ m))
      set b := (chebSum (chebRem c (2 ^ m)) (2 ^ m)).eval x
      set τ := (T ℝ ((2 ^ m : ℕ) : ℤ)).eval x
      have hτ : |τ| ≤ 1 := abs_eval_T_le_one _ hx
      have hT0 := hT m; have hq0 := hqT m
      have hkey : A * (D.ΔT m * τ) / D.qT m + B - Δ * (chebSum c (2 ^ (m + 1))).eval x =
          (A - Δ' * a) * (D.ΔT m * τ / D.qT m) + (B - Δ * b) := by
        rw [hsplit, eval_add, eval_mul, hΔ']
        field_simp
        ring
      rw [hkey]
      have hr : |D.ΔT m * τ / D.qT m| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos hq0, div_le_one hq0]
        calc D.ΔT m * |τ| ≤ D.ΔT m * 1 := mul_le_mul_of_nonneg_left hτ hT0.le
          _ ≤ D.qT m := by rw [mul_one]; exact hTq m
      have hβ0 : 0 ≤ β := by
        have := hβ 0; have := hb 0
        by_contra h; push_neg at h; nlinarith
      calc |(A - Δ' * a) * (D.ΔT m * τ / D.qT m) + (B - Δ * b)|
          ≤ |A - Δ' * a| * |D.ΔT m * τ / D.qT m| + |B - Δ * b| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 2 ^ m * β / 2 * 1 + 2 ^ m * β / 2 := by
            gcongr
        _ = 2 ^ (m + 1) * β / 2 := by ring

end FheSchemes.CKKS.Bootstrapping
