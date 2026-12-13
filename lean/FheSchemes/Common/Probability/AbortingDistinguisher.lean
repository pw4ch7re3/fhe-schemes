/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.BitSecurityDivergence

/-!
# Advantage of distinguishers that may abort ([MW18, §3–4, Definitions 9, 10]; [LMSS22, Definition 6])

[MW18] measure a distinguisher `A` for a decision game by

* its *output probability* `α^A = Pr[A ≠ ⊥]`,
* its *conditional success probability* `β^A = Pr[b' = b | A ≠ ⊥]`,
* its *conditional distinguishing advantage* `δ^A = 2β^A − 1`, and
* its *advantage* `adv^A = α^A (δ^A)²` ([MW18, Definition 10]; [LMSS22, Definition 6]).

We model the one-sample indistinguishability game between finite distributions `P` (bit `0`)
and `Q` (bit `1`), with `b` uniform: on sample `x` the distinguisher guesses `0` with probability
`g₀ x`, guesses `1` with probability `g₁ x` and aborts otherwise (`AbortDist`). Then

* `adv_eq`: `adv^A = N² / (2M)` with `N = Σ (P−Q)(g₀−g₁)` and `M = Σ (P+Q)(g₀+g₁)`;
* `adv_le_two_mul_hellSq`: `adv^A ≤ 2H²(P, Q)` (Cauchy–Schwarz, as for `Δ² ≤ 2H²`), hence
* `adv_le_klDiv`: `adv^A ≤ D(P‖Q)`.

**Deviation from [LMSS22, Lemma 5].** [LMSS22, Lemma 5] claims `adv^A ≤ (q/2)·max_θ D(X_θ‖Y_θ)`,
via `adv^A ≤ δ_BS ≤ D/2`. Both steps fail: `δ_BS ≤ D/2` is false (`lemma4_counterexample`), and
`adv^A ≤ δ_BS` is false too, because `δ_BS` conditions `X` and `Y` separately on `S` while the
aborting adversary's `δ^A` is a statistic of the *mixture* conditioned on `S`
(for `X = (22, 10⁶−22)/10⁶`, `Y = (100, 10⁶−100)/10⁶` the adversary "guess `Y` on `0`, abort on `1`"
has `adv ≈ 2.49·10⁻⁵` while `δ_BS ≈ 6.1·10⁻⁹`). The conclusion itself fails for `q = 1`
(`lemma5_counterexample`: `adv > D/2` for that pair). The corrected one-sample bound is
`adv ≤ 2H² ≤ D`, i.e. Lemma 5 holds with `q` in place of `q/2`, losing one bit.
-/

namespace FheSchemes.FiniteDist

open Finset Real

variable {α : Type*} [Fintype α]

/-- **Definition** (a randomized distinguisher with abort, [MW18, §3]): on sample `x` it outputs
`0` with probability `g₀ x`, `1` with probability `g₁ x`, and `⊥` otherwise. -/
structure AbortDist (α : Type*) where
  g₀ : α → ℝ
  g₁ : α → ℝ
  nonneg₀ : ∀ x, 0 ≤ g₀ x
  nonneg₁ : ∀ x, 0 ≤ g₁ x
  add_le_one : ∀ x, g₀ x + g₁ x ≤ 1

namespace AbortDist

variable (P Q : α → ℝ) (A : AbortDist α)

/-- **Definition** (output probability `α^A = Pr[A ≠ ⊥]`, [MW18, Definition 9]), for `b` uniform
and sample `x ← P` if `b = 0`, `x ← Q` if `b = 1`. -/
noncomputable def outProb : ℝ := (∑ x, (P x + Q x) * (A.g₀ x + A.g₁ x)) / 2

/-- `Pr[A ≠ ⊥ ∧ b' = b]`. -/
noncomputable def succProb : ℝ := (∑ x, (P x * A.g₀ x + Q x * A.g₁ x)) / 2

/-- **Definition** (conditional success probability `β^A`, [MW18, Definition 9]). -/
noncomputable def condSucc : ℝ := succProb P Q A / outProb P Q A

/-- **Definition** (conditional distinguishing advantage `δ^A = 2β^A − 1`, [MW18, Definition 9]). -/
noncomputable def condAdv : ℝ := 2 * condSucc P Q A - 1

/-- **Definition** (advantage `adv^A = α^A (δ^A)²` for decision games, [MW18, Definition 10];
[LMSS22, Definition 6]). -/
noncomputable def adv : ℝ := outProb P Q A * condAdv P Q A ^ 2

/-- `adv^A = N²/(2M)`, `N = Σ (P−Q)(g₀−g₁)`, `M = Σ (P+Q)(g₀+g₁)`. -/
lemma adv_eq :
    adv P Q A = (∑ x, (P x - Q x) * (A.g₀ x - A.g₁ x)) ^ 2 /
      (2 * ∑ x, (P x + Q x) * (A.g₀ x + A.g₁ x)) := by
  set M := ∑ x, (P x + Q x) * (A.g₀ x + A.g₁ x)
  have hN : 2 * succProb P Q A - outProb P Q A = (∑ x, (P x - Q x) * (A.g₀ x - A.g₁ x)) / 2 := by
    simp only [succProb, outProb]
    rw [mul_div_cancel₀ _ two_ne_zero, eq_div_iff (two_ne_zero' ℝ), sub_mul,
      div_mul_cancel₀ _ (two_ne_zero' ℝ), sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  rcases eq_or_ne M 0 with hM | hM
  · have : outProb P Q A = 0 := by simp [outProb, M] at hM ⊢; exact hM
    simp [adv, this, hM]
  have hout : outProb P Q A ≠ 0 := by simp only [outProb]; exact div_ne_zero hM two_ne_zero
  have hδ : condAdv P Q A = (2 * succProb P Q A - outProb P Q A) / outProb P Q A := by
    simp only [condAdv, condSucc]; field_simp
  rw [adv, hδ, hN]
  simp only [outProb]
  change (M / 2) * (((∑ x, (P x - Q x) * (A.g₀ x - A.g₁ x)) / 2) / (M / 2)) ^ 2 = _
  field_simp

/-- **Theorem** (`adv^A ≤ 2H²(P, Q)`): Cauchy–Schwarz on
`|(P−Q)(g₀−g₁)| ≤ |√P−√Q| · (√P+√Q)(g₀+g₁)` with `(√P+√Q)² ≤ 2(P+Q)` and `(g₀+g₁)² ≤ g₀+g₁`. -/
theorem adv_le_two_mul_hellSq {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) (A : AbortDist α) :
    adv P Q A ≤ 2 * hellSq P Q := by
  rw [adv_eq]
  set N := ∑ x, (P x - Q x) * (A.g₀ x - A.g₁ x)
  set M := ∑ x, (P x + Q x) * (A.g₀ x + A.g₁ x)
  have hH := hellSq_nonneg hP hQ
  have hM0 : 0 ≤ M := sum_nonneg fun x _ =>
    mul_nonneg (add_nonneg (hP.1 x) (hQ.1 x)) (add_nonneg (A.nonneg₀ x) (A.nonneg₁ x))
  -- `|N| ≤ Σ a b` with `a = |√P−√Q|`, `b = (√P+√Q)(g₀+g₁)`.
  have hterm : ∀ x, |(P x - Q x) * (A.g₀ x - A.g₁ x)| ≤
      |√(P x) - √(Q x)| * ((√(P x) + √(Q x)) * (A.g₀ x + A.g₁ x)) := fun x => by
    have hfac : P x - Q x = (√(P x) - √(Q x)) * (√(P x) + √(Q x)) := by
      rw [← sq_sqrt (hP.1 x), ← sq_sqrt (hQ.1 x)]
      simp only [sqrt_sq (sqrt_nonneg _)]; ring
    have hg : |A.g₀ x - A.g₁ x| ≤ A.g₀ x + A.g₁ x := by
      rw [abs_le]; constructor <;> linarith [A.nonneg₀ x, A.nonneg₁ x]
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hg
      (mul_nonneg (abs_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  have hNabs : |N| ≤ ∑ x, |√(P x) - √(Q x)| * ((√(P x) + √(Q x)) * (A.g₀ x + A.g₁ x)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hterm x)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => |√(P x) - √(Q x)|)
    (fun x => (√(P x) + √(Q x)) * (A.g₀ x + A.g₁ x))
  simp only [sq_abs] at hCS
  rw [sum_sq_sub_sqrt hP hQ] at hCS
  have hb : ∑ x, ((√(P x) + √(Q x)) * (A.g₀ x + A.g₁ x)) ^ 2 ≤ 2 * M := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hs : (√(P x) + √(Q x)) ^ 2 ≤ 2 * (P x + Q x) := by
      have := sq_nonneg (√(P x) - √(Q x))
      rw [add_sq, sq_sqrt (hP.1 x), sq_sqrt (hQ.1 x)] at *
      rw [sub_sq, sq_sqrt (hP.1 x), sq_sqrt (hQ.1 x)] at this; linarith
    have hu0 : 0 ≤ A.g₀ x + A.g₁ x := add_nonneg (A.nonneg₀ x) (A.nonneg₁ x)
    have hu : (A.g₀ x + A.g₁ x) ^ 2 ≤ A.g₀ x + A.g₁ x := by
      nlinarith [A.add_le_one x]
    rw [mul_pow]
    calc (√(P x) + √(Q x)) ^ 2 * (A.g₀ x + A.g₁ x) ^ 2
        ≤ 2 * (P x + Q x) * (A.g₀ x + A.g₁ x) :=
          mul_le_mul hs hu (sq_nonneg _) (by nlinarith [hP.1 x, hQ.1 x])
      _ = 2 * ((P x + Q x) * (A.g₀ x + A.g₁ x)) := by ring
  have hN2 : N ^ 2 ≤ 2 * hellSq P Q * (2 * M) := by
    have h1 : N ^ 2 ≤ (∑ x, |√(P x) - √(Q x)| * ((√(P x) + √(Q x)) * (A.g₀ x + A.g₁ x))) ^ 2 := by
      rw [← sq_abs N]; exact pow_le_pow_left₀ (abs_nonneg _) hNabs 2
    exact h1.trans (hCS.trans (mul_le_mul_of_nonneg_left hb (by linarith)))
  rcases hM0.eq_or_lt with hM | hM
  · rw [← hM]; simp; linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Theorem** (corrected [LMSS22, Lemma 5] for one sample: `adv^A ≤ D(P‖Q)`). -/
theorem adv_le_klDiv {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) (hPQ : AbsCont P Q)
    (A : AbortDist α) : adv P Q A ≤ klDiv P Q := by
  have := adv_le_two_mul_hellSq hP hQ A
  have := hellSq_le_klDiv_half hP hQ hPQ
  linarith

end AbortDist

/-- The counterexample to [LMSS22, Lemma 5] (`q = 1`): `X = (22, 10⁶ − 22)/10⁶`,
`Y = (100, 10⁶ − 100)/10⁶`; the distinguisher guesses `Y` on sample `0` and aborts on `1`. -/
noncomputable def cx5X : Fin 2 → ℝ := ![22 / 10 ^ 6, 1 - 22 / 10 ^ 6]
noncomputable def cx5Y : Fin 2 → ℝ := ![100 / 10 ^ 6, 1 - 100 / 10 ^ 6]
noncomputable def cx5A : AbortDist (Fin 2) where
  g₀ := fun _ => 0
  g₁ := ![1, 0]
  nonneg₀ := fun _ => le_rfl
  nonneg₁ := fun x => by fin_cases x <;> simp
  add_le_one := fun x => by fin_cases x <;> simp

private lemma log_cx5 : log (22 / 100 : ℝ) ≤ -(4 / 3) := by
  have he : exp (4 / 3 : ℝ) ≤ 100 / 22 := by
    have h3 : exp (4 / 3 : ℝ) ^ 3 = exp 1 ^ 4 := by
      rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    have h4 : exp 1 ^ 4 < (100 / 22 : ℝ) ^ 3 := by
      have := exp_one_lt_d9
      calc exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ this (exp_pos 1).le (by norm_num)
        _ < (100 / 22) ^ 3 := by norm_num
    exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1
      (by rw [h3]; exact h4.le)
  have : (4 / 3 : ℝ) ≤ log (100 / 22) := (le_log_iff_exp_le (by norm_num)).2 he
  have e : log (22 / 100 : ℝ) = -log (100 / 22) := by
    rw [← log_inv]; norm_num
  linarith

/-- **Theorem** ([LMSS22, Lemma 5] is false for `q = 1`: `adv > D(X‖Y)/2`). -/
theorem lemma5_counterexample :
    IsDist cx5X ∧ IsDist cx5Y ∧ AbsCont cx5X cx5Y ∧
      klDiv cx5X cx5Y / 2 < AbortDist.adv cx5X cx5Y cx5A := by
  have hX : IsDist cx5X := ⟨fun x => by fin_cases x <;> simp [cx5X] <;> norm_num,
    by simp [cx5X, Fin.sum_univ_two]⟩
  have hY : IsDist cx5Y := ⟨fun x => by fin_cases x <;> simp [cx5Y] <;> norm_num,
    by simp [cx5Y, Fin.sum_univ_two]⟩
  have hXY : AbsCont cx5X cx5Y := fun x _ => by fin_cases x <;> norm_num [cx5Y]
  refine ⟨hX, hY, hXY, ?_⟩
  have hadv : AbortDist.adv cx5X cx5Y cx5A = (78 / 10 ^ 6) ^ 2 / (2 * (122 / 10 ^ 6)) := by
    rw [AbortDist.adv_eq]
    simp [cx5X, cx5Y, cx5A, Fin.sum_univ_two]
    norm_num
  have hkl : klDiv cx5X cx5Y = 22 / 10 ^ 6 * log (22 / 100) +
      (1 - 22 / 10 ^ 6) * log ((1 - 22 / 10 ^ 6) / (1 - 100 / 10 ^ 6)) := by
    simp [klDiv, cx5X, cx5Y, Fin.sum_univ_two]
    norm_num
  have h2 : log ((1 - 22 / 10 ^ 6 : ℝ) / (1 - 100 / 10 ^ 6)) ≤
      (1 - 22 / 10 ^ 6) / (1 - 100 / 10 ^ 6) - 1 :=
    log_le_sub_one_of_pos (by norm_num)
  have h1 := log_cx5
  rw [hadv, hkl]
  have hpos : (0 : ℝ) ≤ 1 - 22 / 10 ^ 6 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left h2 hpos]

end FheSchemes.FiniteDist
