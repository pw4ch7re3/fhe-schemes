/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMul
import FheSchemes.Common.Centered
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The canonical embedding of `ℤ[X]/(X^N + 1)` ([LPR10, §2.3.2])

[LPR10, §2.3.2]: a number field `K = ℚ(ζ)` of degree `n` has exactly `n` ring embeddings
`σ_i : K → ℂ`, which "map `ζ` to each of the complex roots of its minimal polynomial `f`";
the canonical embedding is `σ(x) = (σ_1(x), …, σ_n(x))`, and `‖x‖_∞ := max_i |σ_i(x)|`.
"Because multiplication of embedded elements is component-wise (since `σ` is a ring
homomorphism), we have `‖x·y‖_p ≤ ‖x‖_∞·‖y‖_p`."

For `f = X^N + 1` (the `2N`-th cyclotomic polynomial when `N` is a power of two) the complex
roots are `ζ_j = exp(π i (2j+1)/N)`, `j < N`. We define `σ_j` on `R = ℤ[X]/(X^N + 1)` as the
ring homomorphism `X ↦ ζ_j` (`AdjoinRoot.lift`); it only needs `ζ_j^N = -1`, so no
cyclotomic or power-of-two hypothesis is required for the results below.

This is the norm in which CKKS measures plaintexts and noise. [CKKS17, §2.2]: for
`M = 2N`, `σ(a) = (a(ζ_M^j))_{j ∈ ℤ_M^*}` with `ζ_M = exp(-2πi/M)`, and
`‖a‖^can_∞ = ‖σ(a)‖_∞`; the roots `ζ_M^j` (`j` odd) are the complex conjugates of our `ζ_j`,
so the two maps differ by a permutation and conjugation and give the same norm. [CKKS17,
§2.2] lists `‖a·b‖^can_∞ ≤ ‖a‖^can_∞·‖b‖^can_∞` and `‖a‖^can_∞ ≤ ‖a‖_1`, which are
`canNorm_mul_le` and `canNorm_ofCoeffs_le`. On `R_q` the norm is applied to the centered
lift `[x]_q` (`canNormQ`).

## Main results

* `canNorm_mul_le` : `‖x·y‖^can_∞ ≤ ‖x‖^can_∞ · ‖y‖^can_∞` ([LPR10, §2.3.2], `p = ∞`;
  [CKKS17, §2.2]).
* `canNorm_add_le`, `canNorm_neg`.
* `canNorm_ofCoeffs_le` : `‖x‖^can_∞ ≤ ‖x‖_1` ([CKKS17, §2.2]).
* `canNormQ_le` : `‖[x]_q‖^can_∞ ≤ N·‖x‖_∞` (coefficient infinity norm).
-/

namespace FheSchemes.Canonical

open Polynomial NegacyclicRing Complex

variable {N : ℕ}

/-- **Definition.** The root `ζ_j = exp(i·π(2j+1)/N)` of `X^N + 1`. -/
noncomputable def root (N : ℕ) (j : Fin N) : ℂ :=
  exp (((Real.pi * (2 * j + 1) / N : ℝ) : ℂ) * I)

lemma norm_root (j : Fin N) : ‖root N j‖ = 1 := norm_exp_ofReal_mul_I _

lemma root_pow_N [NeZero N] (j : Fin N) : root N j ^ N = -1 := by
  rw [root, ← exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have : (N : ℂ) * (((Real.pi * (2 * j + 1) / N : ℝ) : ℂ) * I)
      = ((2 * (j : ℕ) + 1 : ℕ) : ℂ) * (Real.pi * I) := by
    push_cast; field_simp
  rw [this, exp_nat_mul, exp_pi_mul_I]
  exact Odd.neg_one_pow ⟨j, rfl⟩

lemma eval₂_negacyclicPoly [NeZero N] (j : Fin N) :
    eval₂ (Int.castRingHom ℂ) (root N j) (negacyclicPoly ℤ N) = 0 := by
  simp [negacyclicPoly, root_pow_N]

/-- **Definition** ([LPR10, §2.3.2]). The embedding `σ_j : ℤ[X]/(X^N+1) → ℂ`, `X ↦ ζ_j`. -/
noncomputable def embed [NeZero N] (j : Fin N) : NegacyclicRing ℤ N →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (root N j) (eval₂_negacyclicPoly j)

variable [NeZero N]

lemma embed_ofCoeffs (c : Fin N → ℤ) (j : Fin N) :
    embed j (ofCoeffs c) = ∑ i : Fin N, (c i : ℂ) * root N j ^ (i : ℕ) := by
  rw [ofCoeffs_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [embed, AdjoinRoot.lift_root]

/-- **Definition** ([LPR10, §2.3.2]). `‖x‖^can_∞ = max_j |σ_j(x)|`. -/
noncomputable def canNorm (x : NegacyclicRing ℤ N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => ‖embed j x‖

lemma norm_embed_le (x : NegacyclicRing ℤ N) (j : Fin N) : ‖embed j x‖ ≤ canNorm x :=
  Finset.le_sup' (fun j : Fin N => ‖embed j x‖) (Finset.mem_univ j)

lemma canNorm_nonneg (x : NegacyclicRing ℤ N) : 0 ≤ canNorm x :=
  (norm_nonneg _).trans (norm_embed_le x ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

lemma canNorm_le_iff (x : NegacyclicRing ℤ N) (r : ℝ) :
    canNorm x ≤ r ↔ ∀ j, ‖embed j x‖ ≤ r := by
  simp [canNorm, Finset.sup'_le_iff]

/-- **Theorem** ([LPR10, §2.3.2]). The canonical norm is submultiplicative. -/
theorem canNorm_mul_le (x y : NegacyclicRing ℤ N) : canNorm (x * y) ≤ canNorm x * canNorm y :=
  (canNorm_le_iff _ _).mpr fun j => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (norm_embed_le x j) (norm_embed_le y j) (norm_nonneg _)
      (canNorm_nonneg x)

theorem canNorm_add_le (x y : NegacyclicRing ℤ N) : canNorm (x + y) ≤ canNorm x + canNorm y :=
  (canNorm_le_iff _ _).mpr fun j => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_embed_le x j) (norm_embed_le y j))

theorem canNorm_neg (x : NegacyclicRing ℤ N) : canNorm (-x) = canNorm x := by
  simp [canNorm, map_neg, norm_neg]

/-- **Theorem.** `‖x‖^can_∞ ≤ Σ_i |x_i|`. -/
theorem canNorm_ofCoeffs_le (c : Fin N → ℤ) : canNorm (ofCoeffs c) ≤ ∑ i, |(c i : ℝ)| :=
  (canNorm_le_iff _ _).mpr fun j => by
    rw [embed_ofCoeffs]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_intCast]

/-- **Definition.** The centered lift `[x]_q ∈ ℤ[X]/(X^N+1)` of `x ∈ R_q`. -/
noncomputable def liftZ {q : ℕ} (x : Rq q N) : NegacyclicRing ℤ N :=
  ofCoeffs fun i => centered (coeff x i)

/-- **Definition.** `‖[x]_q‖^can_∞`, the canonical norm of an element of `R_q`. -/
noncomputable def canNormQ {q : ℕ} (x : Rq q N) : ℝ := canNorm (liftZ x)

/-- **Theorem.** `‖[x]_q‖^can_∞ ≤ N·‖x‖_∞`. -/
theorem canNormQ_le {q : ℕ} (x : Rq q N) : canNormQ x ≤ N * Rq.infNorm x := by
  refine (canNorm_ofCoeffs_le _).trans ?_
  have : ∀ i, |((centered (coeff x i) : ℤ) : ℝ)| ≤ Rq.infNorm x := by
    intro i
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Rq.natAbs_centered_coeff_le_infNorm x i
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end FheSchemes.Canonical
