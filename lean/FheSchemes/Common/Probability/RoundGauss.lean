/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.GaussianShift
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform integers and rounded Gaussians as measures on `ℤ`

* `unifZ N`: `U(ℤ ∩ [0, N))`;
* `roundG s`: `⌊D_s⌉`, the law of `⌊e⌉` for `e ← D_s` ([CS15, §1]: "`⌊D_α⌉`");
* `gaussD_map_mul`: `c·D_s = D_{cs}` for `c > 0`;
* `abs_avg_sub_avg_le`: averages of `[0,1]`-valued `h` over `[0, n)` and `[0, Q)` differ by at most
  `|n − Q|/max(n, Q)`.
-/

namespace FheSchemes

open MeasureTheory

/-- **Definition** (`U(ℤ ∩ [0, N))`). -/
noncomputable def unifZ (N : ℕ) : Measure ℤ :=
  (N : ENNReal)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (k : ℤ)

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unifZ N) := by
  constructor
  simp [unifZ]
  exact ENNReal.inv_mul_cancel (by simp [NeZero.ne N]) (by simp)

lemma integral_unifZ (N : ℕ) (f : ℤ → ℝ) :
    ∫ x, f x ∂(unifZ N) = (∑ k ∈ Finset.range N, f k) / N := by
  rw [unifZ, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    ring
  · intro k _; exact integrable_dirac (by simp)

lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  have : (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ := funext round_eq
  rw [this]; exact Int.measurable_floor.comp (measurable_id.add_const _)

/-- **Definition** (`⌊D_s⌉`). -/
noncomputable def roundG (s : ℝ) : Measure ℤ := (gaussD s).map round

instance (s : ℝ) : IsProbabilityMeasure (roundG s) :=
  (Measure.isProbabilityMeasure_map_iff measurable_round.aemeasurable).2 inferInstance

/-- **Theorem.** `c·D_s = D_{cs}` for `c > 0`. -/
theorem gaussD_map_mul {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (gaussD s).map (fun x => c * x) = gaussD (c * s) := by
  unfold gaussD
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', mul_pow]
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

/-- **Theorem** (averages over two ranges). For `h` with values in `[0, 1]` and `n, Q ≥ 1`,
`|avg_{k<n} h − avg_{k<Q} h| ≤ |n − Q|/max(n, Q)`. -/
theorem abs_avg_sub_avg_le (h : ℕ → ℝ) (h01 : ∀ k, 0 ≤ h k ∧ h k ≤ 1) {n Q : ℕ} (hn : 0 < n)
    (hQ : 0 < Q) :
    |(∑ k ∈ Finset.range n, h k) / n - (∑ k ∈ Finset.range Q, h k) / Q| ≤
      |(n : ℝ) - Q| / max (n : ℝ) Q := by
  -- the case `n ≤ Q`, stated for an arbitrary pair
  have key : ∀ a b : ℕ, 0 < a → a ≤ b →
      |(∑ k ∈ Finset.range a, h k) / a - (∑ k ∈ Finset.range b, h k) / b| ≤ ((b : ℝ) - a) / b := by
    intro a b ha hab
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    set S := ∑ k ∈ Finset.range a, h k
    set T := ∑ k ∈ Finset.range b, h k - S with hT
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (h01 k).1
    have hSa : S ≤ a := by
      calc S ≤ ∑ _k ∈ Finset.range a, (1 : ℝ) := Finset.sum_le_sum fun k _ => (h01 k).2
        _ = a := by simp
    have hTe : T = ∑ k ∈ Finset.Ico a b, h k := by
      rw [hT, Finset.sum_range_add_sum_Ico _ hab |>.symm]; ring
    have hT0 : 0 ≤ T := by rw [hTe]; exact Finset.sum_nonneg fun k _ => (h01 k).1
    have hTb : T ≤ b - a := by
      rw [hTe]
      calc ∑ k ∈ Finset.Ico a b, h k ≤ ∑ _k ∈ Finset.Ico a b, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => (h01 k).2
        _ = b - a := by simp [Nat.cast_sub hab]
    have e : ∑ k ∈ Finset.range b, h k = S + T := by rw [hT]; ring
    rw [e]
    have hd : S / a - (S + T) / b = S / a * ((b - a) / b) - T / b := by
      field_simp; ring
    have q1 : 0 ≤ S / a := div_nonneg hS0 ha'.le
    have q2 : S / a ≤ 1 := (div_le_one ha').2 hSa
    have q3 : 0 ≤ ((b : ℝ) - a) / b := div_nonneg (by linarith) hb'.le
    have q4 : 0 ≤ T / b := div_nonneg hT0 hb'.le
    have q5 : T / b ≤ ((b : ℝ) - a) / b := div_le_div_of_nonneg_right hTb hb'.le
    rw [hd, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right q2 q3, mul_nonneg q1 q3]
  rcases le_total n Q with h1 | h1
  · have h1' : (n : ℝ) ≤ Q := by exact_mod_cast h1
    rw [max_eq_right h1', abs_sub_comm (n : ℝ) Q,
      abs_of_nonneg (show (0 : ℝ) ≤ (Q : ℝ) - n by linarith)]
    exact key n Q hn h1
  · have h1' : (Q : ℝ) ≤ n := by exact_mod_cast h1
    rw [max_eq_left h1', abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) - Q by linarith)]
    have := key Q n hQ h1
    rwa [abs_sub_comm] at this

/-- **Theorem** (Chebyshev for `D_s`). `Pr_{e ← D_s}[|e| ≥ c] ≤ s²/(2πc²)`. -/
theorem gaussD_tail_le (s : ℝ) {c : ℝ} (hc : 0 < c) :
    ((gaussD s) {e | c ≤ |e|}).toReal ≤ s ^ 2 / (2 * Real.pi * c ^ 2) := by
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := gaussD s) (X := id)
    (by unfold gaussD; exact ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)) hc
  unfold gaussD at h ⊢
  rw [ProbabilityTheory.variance_id_gaussianReal] at h
  have hm : ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 (s ^ 2 / (2 * Real.pi)).toNNReal) = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  simp only [id] at h
  rw [hm] at h
  simp only [sub_zero] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  congr 1
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp

end FheSchemes
