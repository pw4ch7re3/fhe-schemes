/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CanonicalEmbedding
import FheSchemes.Common.NegacyclicMap

/-!
# The canonical embedding of real polynomials `S = ℝ[X]/(X^N + 1)` ([CKKS17, §2.2])

[CKKS17, §2.2]: "An arbitrary element of the cyclotomic ring `S = ℝ[X]/(Φ_M(X))` of real
polynomials …"; "the canonical embedding of `a ∈ ℚ[X]/(Φ_M(X))` into `ℂ^N` is the vector of
evaluation values of `a` at the roots of `Φ_M(X)`. We naturally extend it to the set of real
polynomials `S`", and `‖a‖^can_∞ = ‖σ(a)‖_∞`. CKKS plaintexts and noise live in `S`
([CKKS17, §3.4]: "we use non-integral polynomial as plaintext").

We use the roots `ζ_j` of `Common/CanonicalEmbedding` (`X^N + 1`), so `σ_j(x) = x(ζ_j)`.

## Main results

* `canNormR_mul_le`, `canNormR_add_le`, `canNormR_neg`, `canNormR_sub_le`, `canNormR_smul`:
  the properties of `‖·‖^can_∞` listed in [CKKS17, §2.2];
* `canNormR_map` : on integer polynomials it agrees with `Canonical.canNorm`;
* `canNormR_le_sum`, `canNormR_le_of_coeff` : `‖a‖^can_∞ ≤ ‖a‖_1 ≤ N·‖a‖_∞`.
-/

namespace FheSchemes.Canonical

open Polynomial NegacyclicRing Complex

variable {N : ℕ} [NeZero N]

lemma eval₂_negacyclicPoly_real (j : Fin N) :
    eval₂ (algebraMap ℝ ℂ) (root N j) (negacyclicPoly ℝ N) = 0 := by
  simp [negacyclicPoly, root_pow_N]

/-- **Definition** ([CKKS17, §2.2]). `σ_j : S → ℂ`, `a ↦ a(ζ_j)`. -/
noncomputable def embedR (j : Fin N) : NegacyclicRing ℝ N →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℝ ℂ) (root N j) (eval₂_negacyclicPoly_real j)

/-- **Definition** ([CKKS17, §2.2]). `‖a‖^can_∞ = max_j |a(ζ_j)|` for `a ∈ S`. -/
noncomputable def canNormR (x : NegacyclicRing ℝ N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin N => ‖embedR j x‖

lemma norm_embedR_le (x : NegacyclicRing ℝ N) (j : Fin N) : ‖embedR j x‖ ≤ canNormR x :=
  Finset.le_sup' (fun j : Fin N => ‖embedR j x‖) (Finset.mem_univ j)

lemma canNormR_nonneg (x : NegacyclicRing ℝ N) : 0 ≤ canNormR x :=
  (norm_nonneg _).trans (norm_embedR_le x ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

lemma canNormR_le_iff (x : NegacyclicRing ℝ N) (r : ℝ) :
    canNormR x ≤ r ↔ ∀ j, ‖embedR j x‖ ≤ r := by
  simp [canNormR, Finset.sup'_le_iff]

theorem canNormR_mul_le (x y : NegacyclicRing ℝ N) :
    canNormR (x * y) ≤ canNormR x * canNormR y :=
  (canNormR_le_iff _ _).mpr fun j => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (norm_embedR_le x j) (norm_embedR_le y j) (norm_nonneg _)
      (canNormR_nonneg x)

theorem canNormR_add_le (x y : NegacyclicRing ℝ N) :
    canNormR (x + y) ≤ canNormR x + canNormR y :=
  (canNormR_le_iff _ _).mpr fun j => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_embedR_le x j) (norm_embedR_le y j))

theorem canNormR_neg (x : NegacyclicRing ℝ N) : canNormR (-x) = canNormR x := by
  simp [canNormR, map_neg, norm_neg]

theorem canNormR_sub_le (x y : NegacyclicRing ℝ N) :
    canNormR (x - y) ≤ canNormR x + canNormR y := by
  rw [sub_eq_add_neg, ← canNormR_neg y]; exact canNormR_add_le _ _

theorem canNormR_zero : canNormR (0 : NegacyclicRing ℝ N) = 0 :=
  le_antisymm ((canNormR_le_iff _ _).mpr fun j => by simp) (canNormR_nonneg _)

lemma embedR_algebraMap (c : ℝ) (j : Fin N) :
    embedR j (algebraMap ℝ (NegacyclicRing ℝ N) c) = (c : ℂ) := by
  simp [embedR, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem canNormR_smul (c : ℝ) (x : NegacyclicRing ℝ N) :
    canNormR (algebraMap ℝ _ c * x) = |c| * canNormR x := by
  apply le_antisymm
  · refine (canNormR_le_iff _ _).mpr fun j => ?_
    rw [map_mul, norm_mul, embedR_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_embedR_le x j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [canNormR_nonneg]
    have hc' : 0 < |c| := abs_pos.mpr hc
    rw [← le_div_iff₀' hc']
    refine (canNormR_le_iff _ _).mpr fun j => ?_
    rw [le_div_iff₀' hc']
    have := norm_embedR_le (algebraMap ℝ _ c * x) j
    rwa [map_mul, norm_mul, embedR_algebraMap, Complex.norm_real, Real.norm_eq_abs] at this

lemma embedR_ofCoeffs (c : Fin N → ℝ) (j : Fin N) :
    embedR j (ofCoeffs c) = ∑ i : Fin N, (c i : ℂ) * root N j ^ (i : ℕ) := by
  rw [ofCoeffs_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [embedR, AdjoinRoot.lift_root]

lemma embedR_map (x : NegacyclicRing ℤ N) (j : Fin N) :
    embedR j (NegacyclicRing.map (Int.castRingHom ℝ) x) = embed j x := by
  conv_lhs => rw [← ofCoeffs_coeff x]
  conv_rhs => rw [← ofCoeffs_coeff x]
  rw [map_ofCoeffs, embedR_ofCoeffs, embed_ofCoeffs]
  simp

/-- **Theorem.** On integer polynomials `canNormR` is `Canonical.canNorm`. -/
theorem canNormR_map (x : NegacyclicRing ℤ N) :
    canNormR (NegacyclicRing.map (Int.castRingHom ℝ) x) = canNorm x := by
  simp only [canNormR, canNorm, embedR_map]

/-- **Theorem.** `‖a‖^can_∞ ≤ ‖a‖_1`. -/
theorem canNormR_le_sum (x : NegacyclicRing ℝ N) : canNormR x ≤ ∑ i, |coeff x i| :=
  (canNormR_le_iff _ _).mpr fun j => by
    conv_lhs => rw [← ofCoeffs_coeff x]
    rw [embedR_ofCoeffs]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Theorem.** `‖a‖^can_∞ ≤ N·b` if every coefficient satisfies `|a_i| ≤ b`. -/
theorem canNormR_le_of_coeff {x : NegacyclicRing ℝ N} {b : ℝ} (h : ∀ i, |coeff x i| ≤ b) :
    canNormR x ≤ N * b := by
  refine (canNormR_le_sum x).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end FheSchemes.Canonical
