/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Approx.ChebyshevSplit

/-!
# Recursive Chebyshev evaluation with exact scales ([BMTH21, §3, Algorithm 2])

[BMTH21, Algorithm 2] (`EvalRecurse`) evaluates `p = Σ_{i<2^m} c_i T_i` by splitting
`p = q·T_{2^{m−1}} + r` (line 12) until the degree is `< 2^l`, then evaluating the leaves on the
baby-step basis `T_0, …, T_{2^l−1}` (lines 5–9). We formalize two facts:

* **Value** (`evalRec_eq`): the recursion computes `p`, using `chebSum_split`.
* **Scale** (`evalRecScale_eq`, `evalRecScale_add_exact`): with the target scales of line 13
  (`Δ·q_T/Δ_T` for the quotient branch, `Δ` for the remainder) every addition of line 17/19 is
  between ciphertexts of the same scale and the output has exactly the target scale `Δ`
  ([BMTH21, §3.2], "scale-preserving polynomial evaluation"). Leaves (lines 5–9) scale each
  constant by `Δ·q_leaf/Δ_{T_i}` and rescale by `q_leaf`, which gives `Δ` as well.

Rounding of the scaled constants (the `⌊·⌉` of lines 5, 7) and the CKKS noise are not modeled here;
this is the exact-arithmetic layer on which the noise analysis sits.
-/

namespace FheSchemes.CKKS.Bootstrapping

open Polynomial FheSchemes.Approx
open Polynomial.Chebyshev (T)

variable {R : Type*} [CommRing R]

/-- **Algorithm** ([BMTH21, Algorithm 2], values only): `evalRec l m c = Σ_{i<2^m} c_i T_i`
computed by repeated division by `T_{2^{m−1}}`, with leaves of degree `< 2^l`. -/
noncomputable def evalRec (l : ℕ) : ℕ → (ℕ → R) → R[X]
  | 0, c => chebSum c 1
  | m + 1, c =>
    if m + 1 ≤ l then chebSum c (2 ^ (m + 1))
    else T R ((2 ^ m : ℕ) : ℤ) * evalRec l m (chebQuot c (2 ^ m)) +
      evalRec l m (chebRem c (2 ^ m))

/-- **Theorem** (correctness of `EvalRecurse`, [BMTH21, Algorithm 2]). -/
theorem evalRec_eq (l : ℕ) : ∀ (m : ℕ) (c : ℕ → R), evalRec l m c = chebSum c (2 ^ m)
  | 0, c => by simp [evalRec]
  | m + 1, c => by
    unfold evalRec
    split_ifs
    · rfl
    · rw [evalRec_eq l m, evalRec_eq l m]
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
      rw [hk, pow_succ, hk, mul_comm (k + 1) 2, chebSum_split, mul_comm]

/-- Scale data of the precomputed power basis ([BMTH21, Algorithm 2, inputs]): `ΔT j` is the
scale of `T_{2^j}`, `qT j` the modulus by which a product with `T_{2^j}` is rescaled, and
`qLeaf` the modulus of the leaf rescale (`q_{T_d}` in lines 5–9). -/
structure ScaleData where
  ΔT : ℕ → ℝ
  qT : ℕ → ℝ
  qLeaf : ℝ

/-- **Algorithm** ([BMTH21, Algorithm 2], scales only): the scale of the output of
`EvalRecurse(Δ, m, l, ·)`. -/
noncomputable def evalRecScale (D : ScaleData) (l : ℕ) : ℕ → ℝ → ℝ
  | 0, Δ => Δ * D.qLeaf / D.qLeaf
  | m + 1, Δ =>
    if m + 1 ≤ l then Δ * D.qLeaf / D.qLeaf
    else evalRecScale D l m (Δ * D.qT m / D.ΔT m) * D.ΔT m / D.qT m

/-- **Theorem** ([BMTH21, §3.2]): the output scale equals the target scale `Δ`. -/
theorem evalRecScale_eq (D : ScaleData) (hT : ∀ j, D.ΔT j ≠ 0) (hq : ∀ j, D.qT j ≠ 0)
    (hl : D.qLeaf ≠ 0) (l : ℕ) : ∀ (m : ℕ) (Δ : ℝ), evalRecScale D l m Δ = Δ
  | 0, Δ => by simp [evalRecScale, hl]
  | m + 1, Δ => by
    unfold evalRecScale
    split_ifs
    · field_simp
    · rw [evalRecScale_eq D hT hq hl l m]
      field_simp [hT m, hq m]

/-- **Theorem** ([BMTH21, §3.2], exact additions): at lines 17/19 the rescaled product of the
quotient branch and the remainder branch have the same scale. -/
theorem evalRecScale_add_exact (D : ScaleData) (hT : ∀ j, D.ΔT j ≠ 0) (hq : ∀ j, D.qT j ≠ 0)
    (hl : D.qLeaf ≠ 0) (l m : ℕ) (Δ : ℝ) :
    evalRecScale D l m (Δ * D.qT m / D.ΔT m) * D.ΔT m / D.qT m = evalRecScale D l m Δ := by
  rw [evalRecScale_eq D hT hq hl, evalRecScale_eq D hT hq hl]
  field_simp [hT m, hq m]

end FheSchemes.CKKS.Bootstrapping
