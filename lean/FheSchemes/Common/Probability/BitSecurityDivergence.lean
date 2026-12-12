/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.FiniteDivergence

/-!
# The bit security divergence ([LMSS22, §2.2, Definition 7, Lemma 4; App. B])

[LMSS22, Definition 7]: `δ_BS(X, Y) = sup_{S ⊆ 𝒳} ((Pr_X[S] + Pr_Y[S])/2)·Δ(X|S, Y|S)²`.
We work with one set `S` at a time (`bsTerm`); a bound for every `S` is a bound on the supremum,
and one `S` exceeding a value shows the supremum does.

[LMSS22, Lemma 4] claims `δ_BS(X, Y) ≤ D(X‖Y)/2`. **This is false**: `lemma4_counterexample`
gives `X, Y` on three points and `S` with `bsTerm X Y S > χ²(X‖Y)/2 ≥ D(X‖Y)/2` (the ratio is
about `1.009` against `χ²` and `1.04` against `D`). The proof in [LMSS22, App. B] uses
`Δ² ≤ H²`, which fails (see `FiniteDivergence`). Following the same chain with the correct
`Δ² ≤ 2H²` gives `bsTerm_le_two_mul_hellSq`: `δ_BS ≤ 2H² ≤ D` (`bsTerm_le_klDiv`), i.e. Lemma 4
with the constant `1` instead of `1/2`. Downstream ([LMSS22, Lemma 5, Theorem 2]) this changes
`adv ≤ (q/2)·max D` into `adv ≤ q·max D`: one more bit of security is lost.
-/

namespace FheSchemes.FiniteDist

open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Pr_P[S]`. -/
def mass (P : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, P x

/-- **Definition** (the conditional distribution `P|S`). -/
noncomputable def cond (P : α → ℝ) (S : Finset α) : α → ℝ :=
  fun x => if x ∈ S then P x / mass P S else 0

/-- **Definition** (the term of [LMSS22, Definition 7] for one set `S`). -/
noncomputable def bsTerm (P Q : α → ℝ) (S : Finset α) : ℝ :=
  (mass P S + mass Q S) / 2 * tvDist (cond P S) (cond Q S) ^ 2

lemma isDist_cond {P : α → ℝ} (hP : IsDist P) {S : Finset α} (hS : 0 < mass P S) :
    IsDist (cond P S) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold cond; split_ifs
    · exact div_nonneg (hP.1 x) hS.le
    · exact le_rfl
  · unfold cond
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, ← mass, div_self hS.ne']

lemma sqrt_cond_mul {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) {S : Finset α}
    (hSP : 0 < mass P S) (x : α) :
    √(cond P S x) * √(cond Q S x)
      = if x ∈ S then √(P x) * √(Q x) / √(mass P S * mass Q S) else 0 := by
  unfold cond; split_ifs
  · rw [sqrt_div (hP.1 x), sqrt_div (hQ.1 x), sqrt_mul hSP.le]; ring
  · simp

/-- **Lemma** ([LMSS22, App. B], corrected): `bsTerm ≤ 2·H²(X, Y)`. -/
theorem bsTerm_le_two_mul_hellSq {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) (S : Finset α)
    (hSP : 0 < mass P S) (hSQ : 0 < mass Q S) :
    bsTerm P Q S ≤ 2 * hellSq P Q := by
  set A := (mass P S + mass Q S) / 2
  set G := √(mass P S * mass Q S)
  set B := ∑ x ∈ S, √(P x) * √(Q x)
  have hG : 0 < G := sqrt_pos.2 (mul_pos hSP hSQ)
  have hGA : G ≤ A := by
    have := sqrt_le_sqrt (show mass P S * mass Q S ≤ A ^ 2 by
      have := sq_nonneg (mass P S - mass Q S); simp only [A]; nlinarith)
    rwa [sqrt_sq (by positivity)] at this
  have hB : 0 ≤ B := sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  -- `H²(X|S, Y|S) = 1 − B/G`
  have hcH : hellSq (cond P S) (cond Q S) = 1 - B / G := by
    unfold hellSq
    simp only [sqrt_cond_mul hP hQ hSP, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← sum_div]
    rfl
  have h1 := tvDist_sq_le_two_mul_hellSq (isDist_cond hP hSP) (isDist_cond hQ hSQ)
  rw [hcH] at h1
  -- `A·2(1 − B/G) ≤ 2A − 2B = Σ_S (√X − √Y)²`
  have h2 : A * (2 * (1 - B / G)) ≤ 2 * A - 2 * B := by
    have : B ≤ A * (B / G) := by
      rw [mul_div_assoc', le_div_iff₀ hG]; nlinarith
    linarith
  have h3 : 2 * A - 2 * B = ∑ x ∈ S, (√(P x) - √(Q x)) ^ 2 := by
    have : ∀ x, (√(P x) - √(Q x)) ^ 2 = P x + Q x - 2 * (√(P x) * √(Q x)) := fun x => by
      rw [sub_sq, sq_sqrt (hP.1 x), sq_sqrt (hQ.1 x)]; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, A, B, mass]; ring
  have h4 : ∑ x ∈ S, (√(P x) - √(Q x)) ^ 2 ≤ ∑ x, (√(P x) - √(Q x)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [sum_sq_sub_sqrt hP hQ] at h4
  have hA0 : 0 ≤ A := by positivity
  calc bsTerm P Q S = A * tvDist (cond P S) (cond Q S) ^ 2 := rfl
    _ ≤ A * (2 * (1 - B / G)) := mul_le_mul_of_nonneg_left h1 hA0
    _ ≤ _ := by linarith

/-- **Theorem** ([LMSS22, Lemma 4], corrected constant): `δ_BS(X, Y) ≤ D(X‖Y)`. -/
theorem bsTerm_le_klDiv {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q) (hPQ : AbsCont P Q)
    (S : Finset α) (hSP : 0 < mass P S) (hSQ : 0 < mass Q S) :
    bsTerm P Q S ≤ klDiv P Q := by
  have := bsTerm_le_two_mul_hellSq hP hQ S hSP hSQ
  have := hellSq_le_klDiv_half hP hQ hPQ
  linarith

/-- The counterexample to [LMSS22, Lemma 4]: `X = (28, 10⁷ − 28, 0)/10⁷`,
`Y = (20, 10⁷ − 264, 244)/10⁷`, `S = {0, 2}`. -/
noncomputable def cxX : Fin 3 → ℝ := ![28 / 10 ^ 7, 1 - 28 / 10 ^ 7, 0]
noncomputable def cxY : Fin 3 → ℝ := ![20 / 10 ^ 7, 1 - 264 / 10 ^ 7, 244 / 10 ^ 7]
def cxS : Finset (Fin 3) := {0, 2}

/-- **Theorem** ([LMSS22, Lemma 4] is false). -/
theorem lemma4_counterexample :
    IsDist cxX ∧ IsDist cxY ∧ AbsCont cxX cxY ∧ 0 < mass cxX cxS ∧ 0 < mass cxY cxS ∧
      klDiv cxX cxY / 2 < bsTerm cxX cxY cxS := by
  have hX : IsDist cxX := ⟨fun x => by fin_cases x <;> simp [cxX] <;> norm_num,
    by simp [cxX, Fin.sum_univ_three]⟩
  have hY : IsDist cxY := ⟨fun x => by fin_cases x <;> simp [cxY] <;> norm_num,
    by simp [cxY, Fin.sum_univ_three]; norm_num⟩
  have hXY : AbsCont cxX cxY := fun x _ => by fin_cases x <;> norm_num [cxY]
  have hmX : mass cxX cxS = 28 / 10 ^ 7 := by simp [mass, cxS, cxX]
  have hmY : mass cxY cxS = 264 / 10 ^ 7 := by simp [mass, cxS, cxY]; norm_num
  refine ⟨hX, hY, hXY, by rw [hmX]; norm_num, by rw [hmY]; norm_num, ?_⟩
  have hchi := klDiv_le_chiSq hX hXY
  have hc : chiSq cxX cxY = 2 * 28 ^ 2 / (20 * 10 ^ 7) - 2 * 28 / 10 ^ 7 + ((1 - 28 / 10 ^ 7) ^ 2
      / (1 - 264 / 10 ^ 7) - (1 - 28 / 10 ^ 7)) + 28 / 10 ^ 7 - 28 ^ 2 / (20 * 10 ^ 7) := by
    simp [chiSq, cxX, cxY, Fin.sum_univ_three]; ring
  have hb : bsTerm cxX cxY cxS = (28 / 10 ^ 7 + 264 / 10 ^ 7) / 2 * (244 / 264) ^ 2 := by
    rw [bsTerm, hmX, hmY]
    simp only [tvDist, cond, hmX, hmY]
    simp [cxS, cxX, cxY, Fin.sum_univ_three]
    norm_num
  rw [hb]; rw [hc] at hchi
  norm_num at hchi ⊢
  linarith

end FheSchemes.FiniteDist
