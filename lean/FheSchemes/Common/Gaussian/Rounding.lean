/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.SmoothingBound

/-!
# The rounding argument of [SS11, proof of Theorem 3.2]

[SS11, proof of Theorem 3.2, second bound]: "we use a rounding process `φ : ℤ^{2n} → L′`" with
`L′ = N·ℤ^{2n}`, rounding each coordinate to the multiple of `N` of largest absolute value
`≤ |v_i|`. Then `‖φ(v)‖ ≤ ‖v‖` and `‖φ(v) − v‖_∞ < N`, so `φ` is one-to-one on any set whose
distinct points are at `ℓ_∞`-distance `≥ 2N`, and `D_{ℤ^M,σ}(C) ≤ D_{ℤ^M,σ}(N·ℤ^M)`
(`toOuterMeasure_le_of_sep`). With `σ ≥ η_δ(N·ℤ^M)` (Lemma 2.1 with the basis `N·e_i`),
`D_{ℤ^M,σ}(N·ℤ^M) ≤ (1 + 4δ)/N^M` (Lemma 2.4, `toOuterMeasure_mulLat_le`).
-/

namespace FheSchemes.Gaussian

open Real PMF

/-- **Definition.** Rounding toward `0` to a multiple of `K`. -/
def roundMul (K : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then x / K * K else -((-x) / K * K)

lemma dvd_roundMul (K : ℕ) (x : ℤ) : (K : ℤ) ∣ roundMul K x := by
  unfold roundMul; split_ifs
  · exact dvd_mul_left _ _
  · exact (dvd_mul_left _ _).neg_right

lemma abs_roundMul_le {K : ℕ} (hK : 0 < K) (x : ℤ) : |roundMul K x| ≤ |x| := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  unfold roundMul; split_ifs with h
  · have h1 : 0 ≤ x / K * K := mul_nonneg (Int.ediv_nonneg h hK'.le) hK'.le
    rw [abs_of_nonneg h1, abs_of_nonneg h]; exact Int.ediv_mul_le x hK'.ne'
  · push Not at h
    have h0 : 0 ≤ -x := by linarith
    have h1 : 0 ≤ (-x) / K * K := mul_nonneg (Int.ediv_nonneg h0 hK'.le) hK'.le
    rw [abs_neg, abs_of_nonneg h1, abs_of_neg h]; exact Int.ediv_mul_le (-x) hK'.ne'

lemma abs_sub_roundMul_lt {K : ℕ} (hK : 0 < K) (x : ℤ) : |x - roundMul K x| < K := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  unfold roundMul; split_ifs with h
  · have e : x - x / K * K = x % K := by rw [Int.emod_def]; ring
    rw [e, abs_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact Int.emod_lt_of_pos _ hK'
  · have e : x - -((-x) / K * K) = -((-x) % K) := by rw [Int.emod_def]; ring
    rw [e, abs_neg, abs_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact Int.emod_lt_of_pos _ hK'

/-- `ρ_σ` is monotone: `|w_i| ≤ |v_i|` for all `i` gives `D(v) ≤ D(w)`. -/
lemma dgauss_le_of_abs_le {M : ℕ} {σ : ℝ} (hσ : 0 < σ) {v w : Fin M → ℤ}
    (h : ∀ i, |w i| ≤ |v i|) :
    dgauss hσ (0 : Fin M → ℝ) v ≤ dgauss hσ 0 w := by
  rw [dgauss_apply, dgauss_apply]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (gwTotal_pos hσ 0).le)
  simp only [gw, rho, Pi.zero_apply, sub_zero]
  refine Real.exp_le_exp.mpr ?_
  have hs : ∑ i, ((w i : ℤ) : ℝ) ^ 2 ≤ ∑ i, ((v i : ℤ) : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := h i
    have : |((w i : ℤ) : ℝ)| ≤ |((v i : ℤ) : ℝ)| := by exact_mod_cast this
    exact sq_le_sq.mpr this
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hσ2]
  nlinarith [Real.pi_pos]

/-- **Lemma** ([SS11, proof of Theorem 3.2]). If distinct points of `C ⊆ ℤ^M` are at
`ℓ_∞`-distance `≥ 2K`, then `D_{ℤ^M,σ}(C) ≤ D_{ℤ^M,σ}(K·ℤ^M)`. -/
theorem toOuterMeasure_le_of_sep {M K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    (C : Set (Fin M → ℤ))
    (hC : ∀ v ∈ C, ∀ w ∈ C, (∀ i, |v i - w i| < 2 * K) → v = w) :
    (dgauss hσ (0 : Fin M → ℝ)).toOuterMeasure C
      ≤ (dgauss hσ (0 : Fin M → ℝ)).toOuterMeasure {x | ∀ i, (K : ℤ) ∣ x i} := by
  set L : Set (Fin M → ℤ) := {x | ∀ i, (K : ℤ) ∣ x i}
  set φ : C → L := fun v => ⟨fun i => roundMul K (v.1 i), fun i => dvd_roundMul K _⟩
  have hφ : Function.Injective φ := by
    intro v w h
    have h' : ∀ i, roundMul K (v.1 i) = roundMul K (w.1 i) := fun i =>
      congrFun (congrArg Subtype.val h) i
    apply Subtype.ext
    refine hC v.1 v.2 w.1 w.2 fun i => ?_
    have h1 := abs_sub_roundMul_lt hK (v.1 i)
    have h2 := abs_sub_roundMul_lt hK (w.1 i)
    rw [h' i] at h1
    calc |v.1 i - w.1 i| = |(v.1 i - roundMul K (w.1 i)) - (w.1 i - roundMul K (w.1 i))| := by
          ring_nf
      _ ≤ |v.1 i - roundMul K (w.1 i)| + |w.1 i - roundMul K (w.1 i)| := abs_sub _ _
      _ < K + K := add_lt_add h1 h2
      _ = 2 * K := by ring
  rw [toOuterMeasure_apply, toOuterMeasure_apply, ← tsum_subtype, ← tsum_subtype]
  calc ∑' v : C, dgauss hσ (0 : Fin M → ℝ) v
      ≤ ∑' v : C, dgauss hσ (0 : Fin M → ℝ) (φ v).1 :=
        tsum_le_tsum fun v => dgauss_le_of_abs_le hσ fun i => abs_roundMul_le hK _
    _ ≤ ∑' w : L, dgauss hσ (0 : Fin M → ℝ) w.1 :=
        tsum_comp_le_tsum_of_injective hφ (fun w => dgauss hσ (0 : Fin M → ℝ) w.1)

/-- **Lemma** (Lemma 2.1 for `K·ℤ^M`, basis `K·e_i`). For
`σ ≥ √(ln(2M(1 + 1/δ))/π)·K`, `σ ≥ η_δ(K·ℤ^M)`. -/
theorem dualTail_bot_le {M K : ℕ} [NeZero K] {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hσK : Real.sqrt (Real.log (2 * M * (1 + 1 / δ)) / π) * K ≤ σ) :
    dualTail σ (⊥ : AddSubgroup (Fin M → ZMod K)) ≤ δ := by
  classical
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  refine lemma2_1_primal hσ hδ hK ⊥ (fun i j => if i = j then (K : ℤ) else 0) ?_ ?_ ?_ hσK
  · intro i
    rw [AddSubgroup.mem_bot]
    funext j
    simp only [modq, Pi.zero_apply]
    split_ifs <;> simp
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · push_cast at h
      simp only [↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right hK.ne'
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd hi h'
  · intro i
    rw [Finset.sum_eq_single i]
    · push_cast; simp only [↓reduceIte]; rw [Real.sqrt_sq hK.le]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h'; exact absurd (Finset.mem_univ i) h'

/-- **Lemma** ([SS11, proof of Theorem 3.2]). For `σ ≥ √(ln(2M(1 + 1/δ))/π)·K` and `δ ≤ 1/2`,
`D_{ℤ^M,σ}(K·ℤ^M) ≤ (1 + 4δ)/K^M`. -/
theorem toOuterMeasure_mulLat_le {M K : ℕ} [NeZero K] {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hσK : Real.sqrt (Real.log (2 * M * (1 + 1 / δ)) / π) * K ≤ σ) :
    (dgauss hσ (0 : Fin M → ℝ)).toOuterMeasure {x | ∀ i, (K : ℤ) ∣ x i}
      ≤ ENNReal.ofReal ((1 + 4 * δ) / (K : ℝ) ^ M) := by
  have hset : {x : Fin M → ℤ | ∀ i, (K : ℤ) ∣ x i}
      = modLat (⊥ : AddSubgroup (Fin M → ZMod K)) ⁻¹' {QuotientAddGroup.mk 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, modLat,
      QuotientAddGroup.eq_iff_sub_mem, sub_zero, AddSubgroup.mem_bot]
    constructor
    · intro h; funext i; simp only [modq, Pi.zero_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)
    · intro h i
      have := congrFun h i
      simp only [modq, Pi.zero_apply] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have hpt := lemma2_4_pointwise hσ 0 _ (dualTail_bot_le hσ hδ hσK) hδ2 (QuotientAddGroup.mk 0)
  have hcard : Nat.card ((Fin M → ZMod K) ⧸ (⊥ : AddSubgroup (Fin M → ZMod K))) = K ^ M := by
    rw [← AddSubgroup.index, AddSubgroup.index_bot]; simp
  rw [hcard] at hpt
  rw [hset, ← toOuterMeasure_map_apply, toOuterMeasure_apply_singleton]
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (abs_le.mp hpt).2
  push_cast at this
  have e : (1 + 4 * δ) / (K : ℝ) ^ M = 1 / (K : ℝ) ^ M + 4 * δ / (K : ℝ) ^ M := by ring
  rw [e]; linarith

end FheSchemes.Gaussian
