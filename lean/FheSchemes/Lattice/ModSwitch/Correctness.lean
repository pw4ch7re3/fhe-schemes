/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ModSwitch.Defs
import FheSchemes.Common.Centered
import Mathlib.Data.Matrix.Mul

/-!
# Correctness of modulus switching ([BGV12, Lemma 4])

**[BGV12, Lemma 4]** (for `R = ℤ`, `d = 1`, `γ(R) = 1`). Let `q ≡ p ≡ 1 (mod r)`,
`c' ← Scale(c, q, p, r)`, and `s` with `|[⟨c, s⟩]_q| < q/2 - (q/p)·(r/2)·ℓ₁(s)`. Then
`[⟨c', s⟩]_p = [⟨c, s⟩]_q mod r` and `|[⟨c', s⟩]_p| ≤ (p/q)·|[⟨c, s⟩]_q| + (r/2)·ℓ₁(s)`.

*Remarks.*
* The paper states the noise bound with a strict `<`. That fails for `s = 0` (both sides are
  `0`); its proof gives `≤`, which is what we prove.
* We only need `q ≡ p (mod r)` (the paper assumes `q = p = 1 mod r`), and no ordering
  `q > p > r`.
-/

namespace FheSchemes.ModSwitch

variable {n : ℕ}

/-- **Definition** ([BGV12, Definition 7]). `ℓ₁(s) = Σ_j |s[j]|`. -/
noncomputable def l1 (s : Fin n → ℤ) : ℝ := ∑ j, |(s j : ℝ)|

/-- **Theorem** ([BGV12, Lemma 4], `R = ℤ`). -/
theorem centered_scale_dot {q p r : ℕ} [NeZero q] [NeZero p] (hqp : (r : ℤ) ∣ (q : ℤ) - p)
    {c c' s : Fin n → ℤ} (hc : IsScale q p r c c')
    (hsmall : |(centered ((c ⬝ᵥ s : ℤ) : ZMod q) : ℝ)| < q / 2 - (q / p) * (r / 2) * l1 s) :
    (r : ℤ) ∣ centered ((c' ⬝ᵥ s : ℤ) : ZMod p) - centered ((c ⬝ᵥ s : ℤ) : ZMod q) ∧
      |(centered ((c' ⬝ᵥ s : ℤ) : ZMod p) : ℝ)|
        ≤ p / q * |(centered ((c ⬝ᵥ s : ℤ) : ZMod q) : ℝ)| + r / 2 * l1 s := by
  set E := centered ((c ⬝ᵥ s : ℤ) : ZMod q) with hE
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  -- `⟨c, s⟩ = E + K q`
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := q) (c ⬝ᵥ s)
  rw [← hE] at hk
  set K := -k
  have hy : c ⬝ᵥ s = E + K * q := by simp only [K]; linarith
  set ep : ℤ := c' ⬝ᵥ s - K * p with hep
  -- real identity `e_p = (p/q) E + ⟨c' - (p/q) c, s⟩`
  have hreal : (ep : ℝ) = p / q * E + ∑ j, ((c' j : ℝ) - p / q * c j) * s j := by
    have hy' : (∑ j, (c j : ℝ) * s j) = E + K * q := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hy
      simpa [dotProduct] using this
    simp only [hep, dotProduct]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hy']
    field_simp
    ring
  have hbound : |(ep : ℝ)| ≤ p / q * |(E : ℝ)| + r / 2 * l1 s := by
    rw [hreal]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [abs_mul, abs_of_pos (div_pos hp0 hq0)]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [l1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc.2 j) (abs_nonneg _)
  -- `|e_p| < p/2`, so `[⟨c', s⟩]_p = e_p`
  have hlt : |(ep : ℝ)| < p / 2 := by
    have : p / q * |(E : ℝ)| < p / q * (q / 2 - q / p * (r / 2) * l1 s) :=
      mul_lt_mul_of_pos_left hsmall (div_pos hp0 hq0)
    have e : p / q * (q / 2 - q / p * (r / 2) * l1 s) = p / 2 - r / 2 * l1 s := by
      field_simp
    linarith
  have hcent : centered ((c' ⬝ᵥ s : ℤ) : ZMod p) = ep := by
    have : ((c' ⬝ᵥ s : ℤ) : ZMod p) = ((ep : ℤ) : ZMod p) := by
      simp [hep]
    rw [this]
    refine centered_intCast_of_small ?_
    have : (2 * |ep| : ℝ) < p := by push_cast; linarith
    exact_mod_cast this
  refine ⟨?_, by rw [hcent]; exact hbound⟩
  rw [hcent]
  -- `e_p - E = ⟨c' - c, s⟩ - K (p - q)`
  have : ep - E = ∑ j, (c' j - c j) * s j + K * ((q : ℤ) - p) := by
    simp only [hep, dotProduct, sub_mul, Finset.sum_sub_distrib]
    have : ∑ j, c j * s j = E + K * q := by simpa [dotProduct] using hy
    rw [this]; ring
  rw [this]
  exact dvd_add (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hc.1 j) _)
    (dvd_mul_of_dvd_right hqp _)

end FheSchemes.ModSwitch
