/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.StatDist

/-!
# Statistical distance on a finite set as a half `ℓ¹` distance

[SS11, §1]: "`Δ(D₁; D₂) = ½ Σ_{x ∈ E} |D₁(x) − D₂(x)|`". The repository's `tv` is
`Σ (P − Q)⁺`; on a finite set `tv P Q + tv Q P = Σ |P − Q|`, so a bound `Σ |P − Q| ≤ 2ε` gives
`tv P Q ≤ ε` (`tv_le_of_sum_abs_le`).
-/

namespace FheSchemes

open PMF

variable {α : Type*} [Fintype α]

lemma ennreal_sub_add_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal a - ENNReal.ofReal b) + (ENNReal.ofReal b - ENNReal.ofReal a)
      = ENNReal.ofReal |a - b| := by
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, abs_of_nonpos (by linarith), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (show b - a ≤ 0 by linarith), add_zero, abs_of_nonneg (by linarith)]

/-- **Lemma.** `Σ_x |P(x) − Q(x)| ≤ 2ε` implies `Δ(P, Q) ≤ ε`. -/
theorem tv_le_of_sum_abs_le (P Q : PMF α) {ε : ℝ}
    (h : ∑ x, |(P x).toReal - (Q x).toReal| ≤ 2 * ε) : tv P Q ≤ ENNReal.ofReal ε := by
  have hP : ∀ x, P x = ENNReal.ofReal (P x).toReal := fun x =>
    (ENNReal.ofReal_toReal (PMF.apply_ne_top P x)).symm
  have hQ : ∀ x, Q x = ENNReal.ofReal (Q x).toReal := fun x =>
    (ENNReal.ofReal_toReal (PMF.apply_ne_top Q x)).symm
  have h2 : tv P Q + tv Q P = ENNReal.ofReal (∑ x, |(P x).toReal - (Q x).toReal|) := by
    rw [tv, tv, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hP x, hQ x, ennreal_sub_add_sub _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    simp
  rw [tv_comm Q P] at h2
  have hε : 0 ≤ ε := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
      abs_nonneg ((P x).toReal - (Q x).toReal))
    linarith
  have : 2 * tv P Q ≤ 2 * ENNReal.ofReal ε := by
    rw [two_mul, h2]
    calc ENNReal.ofReal (∑ x, |(P x).toReal - (Q x).toReal|) ≤ ENNReal.ofReal (2 * ε) :=
          ENNReal.ofReal_le_ofReal h
      _ = 2 * ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp this

end FheSchemes
