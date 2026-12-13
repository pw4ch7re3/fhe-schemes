/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Divergences of finite distributions ([LMSS22, §2.1, Definitions 2, 3; App. B, Definition 26])

Distributions on a finite type `α` are functions `P : α → ℝ` with `IsDist P` (non-negative,
summing to `1`). We define

* the statistical distance `Δ(P, Q) = ½ Σ |P(x) − Q(x)|` ([LMSS22, Definition 2]);
* the KL divergence `D(P‖Q) = Σ P(x) ln (P(x)/Q(x))` ([LMSS22, Definition 3]), meaningful when
  `Q(x) > 0` wherever `P(x) > 0`;
* the squared Hellinger distance `H²(P, Q) = 1 − Σ √(P(x)Q(x))` ([LMSS22, Definition 26]);
* the `χ²` divergence `Σ P(x)²/Q(x) − 1`, used only as an upper bound on `D`.

and prove the comparisons used in [LMSS22, App. B]:

* `tvDist_sq_le_two_mul_hellSq`: `Δ² ≤ 2H²` (Cauchy–Schwarz on `|P−Q| = |√P−√Q|(√P+√Q)`).
  [LMSS22, App. B] uses `Δ² ≤ H²`, which is false: for `P = (½+ε, ½−ε)`, `Q = (½, ½)`,
  `Δ = ε` but `H² = ε²/2 + O(ε⁴)`. The factor `2` is the correct constant to first order.
* `hellSq_le_klDiv_half`: `H² ≤ D/2` (termwise `ln y ≤ y − 1` with `y = √(Q/P)`).
* `klDiv_le_chiSq`: `D ≤ χ²` (termwise `ln y ≤ y − 1` with `y = P/Q`).
-/

namespace FheSchemes.FiniteDist

open Finset Real

variable {α : Type*} [Fintype α]

/-- **Definition.** `P` is a probability distribution on the finite type `α`. -/
def IsDist (P : α → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- **Definition** (statistical distance, [LMSS22, Definition 2]). -/
noncomputable def tvDist (P Q : α → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

/-- **Definition** (KL divergence, [LMSS22, Definition 3]). -/
noncomputable def klDiv (P Q : α → ℝ) : ℝ := ∑ x, P x * log (P x / Q x)

/-- **Definition** (squared Hellinger distance, [LMSS22, Definition 26]). -/
noncomputable def hellSq (P Q : α → ℝ) : ℝ := 1 - ∑ x, √(P x) * √(Q x)

/-- **Definition** (`χ²` divergence). -/
noncomputable def chiSq (P Q : α → ℝ) : ℝ := ∑ x, P x ^ 2 / Q x - 1

/-- `Q` charges every point that `P` charges. -/
def AbsCont (P Q : α → ℝ) : Prop := ∀ x, 0 < P x → 0 < Q x

lemma sum_sq_sub_sqrt {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    ∑ x, (√(P x) - √(Q x)) ^ 2 = 2 * hellSq P Q := by
  have : ∀ x, (√(P x) - √(Q x)) ^ 2 = P x + Q x - 2 * (√(P x) * √(Q x)) := fun x => by
    rw [sub_sq, sq_sqrt (hP.1 x), sq_sqrt (hQ.1 x)]; ring
  simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, hP.2, hQ.2, hellSq]; ring

lemma hellSq_nonneg {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) : 0 ≤ hellSq P Q := by
  have := sum_sq_sub_sqrt hP hQ
  have h0 : 0 ≤ ∑ x, (√(P x) - √(Q x)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma hellSq_le_one {P Q : α → ℝ} : hellSq P Q ≤ 1 := by
  have : 0 ≤ ∑ x, √(P x) * √(Q x) := sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  unfold hellSq; linarith

/-- **Lemma** (`Δ² ≤ H²(2 − H²) ≤ 2H²`). -/
theorem tvDist_sq_le_two_mul_hellSq {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    tvDist P Q ^ 2 ≤ 2 * hellSq P Q := by
  have hfac : ∀ x, |P x - Q x| = |√(P x) - √(Q x)| * (√(P x) + √(Q x)) := fun x => by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg (P x)) (sqrt_nonneg (Q x))), ← abs_mul]
    congr 1
    rw [← sq_sqrt (hP.1 x), ← sq_sqrt (hQ.1 x)]
    simp only [sqrt_sq (sqrt_nonneg _)]; ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => |√(P x) - √(Q x)|)
    (fun x => √(P x) + √(Q x))
  simp only [sq_abs] at hCS
  rw [sum_sq_sub_sqrt hP hQ] at hCS
  have hg : ∑ x, (√(P x) + √(Q x)) ^ 2 = 2 * (2 - hellSq P Q) := by
    have : ∀ x, (√(P x) + √(Q x)) ^ 2 = P x + Q x + 2 * (√(P x) * √(Q x)) := fun x => by
      rw [add_sq, sq_sqrt (hP.1 x), sq_sqrt (hQ.1 x)]; ring
    simp only [this, sum_add_distrib, ← mul_sum, hP.2, hQ.2, hellSq]; ring
  rw [hg] at hCS
  have hH := hellSq_nonneg hP hQ
  have htv : tvDist P Q = (∑ x, |√(P x) - √(Q x)| * (√(P x) + √(Q x))) / 2 := by
    simp only [tvDist, hfac]
  rw [htv, div_pow]
  nlinarith

/-- **Lemma** (`H² ≤ D/2`). -/
theorem hellSq_le_klDiv_half {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) (hPQ : AbsCont P Q) :
    hellSq P Q ≤ klDiv P Q / 2 := by
  have hterm : ∀ x, P x - √(P x) * √(Q x) ≤ P x * log (P x / Q x) / 2 := fun x => by
    rcases (hP.1 x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hq := hPQ x hpos
    set u := √(P x); set v := √(Q x)
    have hu : 0 < u := sqrt_pos.2 hpos
    have hv : 0 < v := sqrt_pos.2 hq
    have hPu : P x = u ^ 2 := (sq_sqrt (hP.1 x)).symm
    have hQv : Q x = v ^ 2 := (sq_sqrt (hQ.1 x)).symm
    have hlog : log (P x / Q x) = -2 * log (v / u) := by
      rw [hPu, hQv, ← div_pow, log_pow, ← inv_div v u, log_inv]; push_cast; ring
    have := log_le_sub_one_of_pos (div_pos hv hu)
    rw [hlog, hPu]
    have e : u ^ 2 * (v / u - 1) = u * v - u ^ 2 := by field_simp
    nlinarith
  have := sum_le_sum fun x (_ : x ∈ univ) => hterm x
  rw [sum_sub_distrib, hP.2, ← sum_div] at this
  unfold hellSq klDiv; linarith

/-- **Lemma** (`D ≤ χ²`). -/
theorem klDiv_le_chiSq {P Q : α → ℝ} (hP : IsDist P) (hPQ : AbsCont P Q) :
    klDiv P Q ≤ chiSq P Q := by
  have hterm : ∀ x, P x * log (P x / Q x) ≤ P x ^ 2 / Q x - P x := fun x => by
    rcases (hP.1 x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hq := hPQ x hpos
    have := log_le_sub_one_of_pos (div_pos hpos hq)
    have e : P x ^ 2 / Q x - P x = P x * (P x / Q x - 1) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this hpos.le
  have := sum_le_sum fun x (_ : x ∈ univ) => hterm x
  rw [sum_sub_distrib, hP.2] at this
  exact this

end FheSchemes.FiniteDist
