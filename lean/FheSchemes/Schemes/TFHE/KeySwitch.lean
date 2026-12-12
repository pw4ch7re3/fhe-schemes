import FheSchemes.Schemes.TFHE.TLWE
import FheSchemes.Common.Gadget

/-!
# Key switching, TLWE-to-TLWE  ([CGGI20, §4.1, Algorithm 2, Theorem 4.1, Remark 2])

```
Algorithm 2 (public functional key switching), here with p = 1, f = id : T → T
Input: c = (a, b) ∈ TLWE_K̄(μ), KS_{i,j} ∈ TLWE_K(K̄_i / 2^j)
1: for i ∈ [[1, n̄]]:
3:    ã_i the closest multiple of 1/2^t to a_i, so |ã_i - a_i| < 2^{-(t+1)}
4:    binary decompose ã_i = ∑_{j=1}^t ã_{i,j} 2^{-j},  ã_{i,j} ∈ {0, 1}
6: return (0, b) - ∑_i ∑_j ã_{i,j} · KS_{i,j}
```

[CGGI20, Remark 2]: the TLWE-to-TLWE switch is Algorithm 2 with `N = 1` and `f = id`
(`R = 1`); then Theorem 4.1 reads `‖Err(c')‖∞ ≤ ‖Err(c)‖∞ + n̄ t A_KS + n̄ 2^{-(t+1)}`.

We allow a general base `B` (the paper's `B = 2`; implementations use `B = 2^basebit`) with
unsigned digits in `[0, B)`; the bound becomes
`‖Err(c)‖∞ + n̄ / (2 B^t) + n̄ t (B - 1) A_KS`, which is the paper's for `B = 2`.
-/

namespace FheSchemes

namespace TFHE

open Gadget

variable {n nbar : ℕ}

/-- **Algorithm.** [CGGI20, Algorithm 2] for TLWE-to-TLWE with `f = id`, in base `B` with `t` digits.
`KS i j` should be a sample of `K̄_i / B^{j+1}` under the output key. -/
noncomputable def keySwitch (B t : ℕ) (KS : Fin nbar → Fin t → Fin (n + 1) → Torus)
    (c : Fin (nbar + 1) → Torus) : Fin (n + 1) → Torus :=
  trivialSample (c (Fin.last nbar)) -
    ∑ i, ∑ j, torusDecomp B 0 t (c i.castSucc) j • KS i j

/-- **Theorem.** [CGGI20, Theorem 4.1] (worst case), TLWE-to-TLWE, `f = id`, base `B`. -/
theorem IsSample.keySwitch (B : ℕ) (hB : 0 < B) (t : ℕ) {Kbar : Fin nbar → ℤ}
    (hKbar : ∀ i, Kbar i = 0 ∨ Kbar i = 1) {K : Fin n → ℤ}
    {KS : Fin nbar → Fin t → Fin (n + 1) → Torus} {AKS : ℝ}
    (hKS : ∀ i j, IsSample K (KS i j) (Kbar i • gadgetVal B j) AKS)
    {c : Fin (nbar + 1) → Torus} {μ : Torus} {η : ℝ} (hc : IsSample Kbar c μ η) :
    IsSample K (TFHE.keySwitch B t KS c) μ
      (η + nbar * (1 / (2 * (B : ℝ) ^ t)) + nbar * t * ((B : ℝ) - 1) * AKS) := by
  set d : Fin nbar → Fin t → ℤ := fun i j => torusDecomp B 0 t (c i.castSucc) j
  set ã : Fin nbar → Torus := fun i => ∑ j, d i j • gadgetVal B j
  set e : Fin nbar → Fin t → Torus := fun i j => phase K (KS i j) - Kbar i • gadgetVal B j
  have hid : phase K (TFHE.keySwitch B t KS c) - μ =
      (phase Kbar c - μ) + ∑ i, Kbar i • (c i.castSucc - ã i) - ∑ i, ∑ j, d i j • e i j := by
    simp only [TFHE.keySwitch, map_sub, phase_trivialSample, map_sum, map_zsmul, phase_apply Kbar,
      e, ã, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
    have : ∀ i j, Kbar i • d i j • gadgetVal B j = d i j • Kbar i • gadgetVal B j :=
      fun i j => smul_comm _ _ _
    simp only [this]
    abel
  unfold IsSample
  rw [hid]
  have hε : ∀ i, ‖Kbar i • (c i.castSucc - ã i)‖ ≤ 1 / (2 * (B : ℝ) ^ t) := by
    intro i
    have h1 := torusDecomp_spec B hB 0 t (c i.castSucc)
    rw [← norm_neg, neg_sub] at h1
    rcases hKbar i with h | h <;> simp only [h, zero_smul, one_smul, norm_zero]
    · positivity
    · exact h1
  have he : ∀ i j, ‖d i j • e i j‖ ≤ ((B : ℝ) - 1) * AKS := by
    intro i j
    have hd := torusDecomp_zero_mem B hB t (c i.castSucc) j
    have hdB : |((d i j : ℤ) : ℝ)| ≤ (B : ℝ) - 1 := by
      rw [abs_of_nonneg (by exact_mod_cast hd.1)]
      have : d i j ≤ (B : ℤ) - 1 := by have := hd.2; simp only [d]; omega
      exact_mod_cast this
    have hAKS : ‖e i j‖ ≤ AKS := hKS i j
    have hA0 : 0 ≤ AKS := (norm_nonneg _).trans hAKS
    refine (Torus.norm_zsmul_le' _ _).trans ?_
    exact mul_le_mul hdB hAKS (norm_nonneg _) (by linarith [abs_nonneg ((d i j : ℤ) : ℝ)])
  have h1 : ‖∑ i, Kbar i • (c i.castSucc - ã i)‖ ≤ nbar * (1 / (2 * (B : ℝ) ^ t)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Kbar i • (c i.castSucc - ã i)‖ ≤ ∑ _i : Fin nbar, 1 / (2 * (B : ℝ) ^ t) :=
          Finset.sum_le_sum fun i _ => hε i
      _ = _ := by simp
  have h2 : ‖∑ i, ∑ j, d i j • e i j‖ ≤ nbar * t * ((B : ℝ) - 1) * AKS := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, d i j • e i j‖ ≤ ∑ _i : Fin nbar, ∑ _j : Fin t, ((B : ℝ) - 1) * AKS :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => he i j)
      _ = _ := by simp; ring
  have h0 : ‖phase Kbar c - μ‖ ≤ η := hc
  calc ‖phase Kbar c - μ + ∑ i, Kbar i • (c i.castSucc - ã i) - ∑ i, ∑ j, d i j • e i j‖
      ≤ ‖phase Kbar c - μ + ∑ i, Kbar i • (c i.castSucc - ã i)‖ +
          ‖∑ i, ∑ j, d i j • e i j‖ := norm_sub_le _ _
    _ ≤ ‖phase Kbar c - μ‖ + ‖∑ i, Kbar i • (c i.castSucc - ã i)‖ +
          ‖∑ i, ∑ j, d i j • e i j‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

end TFHE

end FheSchemes
