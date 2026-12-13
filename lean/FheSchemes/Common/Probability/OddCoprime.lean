/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Event
import FheSchemes.Common.Probability.Advantage

/-!
# Two uniform integers have no common odd factor with constant probability

[DGHV10, §4.1, Step 4]: "With probability at least `π²/6 ≈ 0.6`, the odd part of
`GCD(q_p(z*_1), q_p(z*_2))` is one". The constant should read `6/π² ≈ 0.6` (the asymptotic
probability that two integers are coprime; `π²/6 > 1`), and for quotients uniform on a finite
range `[0, N)` it holds only up to an error term. The proof needs only *some* constant, so
we prove a simple explicit one:

* `card_bad_le` / `prob_oddCoprime_ge`: for `a, b` uniform on `[0, N)`,
  `Pr[a, b have no common odd divisor > 1] ≥ 7/18 − 3/N`.

Proof: a common odd divisor `> 1` gives one `d = 2k + 3 ≤ N + 2`; union bound over `d` with
`Pr[d ∣ a] ≤ 1/d + 1/N`, and `∑_{odd d ≥ 3} 1/d² ≤ 1/9 + ∑_{odd d ≥ 5} 1/((d−2)d) = 5/18`.
-/

namespace FheSchemes

open PMF Classical

/-- Common odd divisor `> 1`. -/
def OddBad (a b : ℕ) : Prop := ∃ d, Odd d ∧ d ≠ 1 ∧ d ∣ a ∧ d ∣ b

lemma prob_uniform {α : Type*} [Fintype α] [Nonempty α] (E : Set α) [DecidablePred (· ∈ E)] :
    prob (uniform α) E = ((Finset.univ.filter (· ∈ E)).card : ℝ) / Fintype.card α := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, uniform_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]

lemma card_dvd_le (N d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter fun a : Fin N => d ∣ (a : ℕ)).card ≤ N / d + 1 := by
  rw [← Finset.card_range (N / d + 1)]
  refine Finset.card_le_card_of_injOn (fun a => (a : ℕ) / d) ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := d) a.isLt.le
    omega
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    apply Fin.ext
    rw [← Nat.mul_div_cancel' ha, ← Nat.mul_div_cancel' hb]
    simp only at hab; rw [hab]

lemma sum_inv_odd_sq (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((2 * k + 3) ^ 2) ≤ 5 / 18 - 1 / (2 * (2 * (K : ℝ) + 3)) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have key : (1 : ℝ) / ((2 * ((K + 1 : ℕ) : ℝ) + 3) ^ 2) ≤
        1 / (2 * (2 * (K : ℝ) + 3)) - 1 / (2 * (2 * ((K + 1 : ℕ) : ℝ) + 3)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at key
    linarith

lemma sum_inv_odd_sq_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((2 * k + 3) ^ 2) ≤ 5 / 18 := by
  rcases K with _ | K
  · norm_num
  · have := sum_inv_odd_sq K
    have : (0 : ℝ) ≤ 1 / (2 * (2 * (K : ℝ) + 3)) := by positivity
    linarith

/-- **Counting**: at most `(11/18 + 3/N)·N²` pairs in `[0, N)²` have a common odd divisor
`> 1`. -/
theorem card_bad_le (N : ℕ) [NeZero N] :
    ((Finset.univ.filter fun x : Fin N × Fin N => OddBad x.1 x.2).card : ℝ) ≤
      (11 / 18 + 3 / N) * N ^ 2 := by
  classical
  set K := N / 2 + 1
  set D : ℕ → Finset (Fin N × Fin N) := fun k =>
    Finset.univ.filter fun x => (2 * k + 3) ∣ (x.1 : ℕ) ∧ (2 * k + 3) ∣ (x.2 : ℕ)
  have hsub : (Finset.univ.filter fun x : Fin N × Fin N => OddBad x.1 x.2) ⊆
      (Finset.range K).biUnion D := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨d, ⟨j, rfl⟩, hd1, h1, h2⟩ := hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, D]
    by_cases h0 : (x.1 : ℕ) = 0 ∧ (x.2 : ℕ) = 0
    · exact ⟨0, by omega, by rw [h0.1]; exact dvd_zero _, by rw [h0.2]; exact dvd_zero _⟩
    · refine ⟨j - 1, ?_, ?_⟩
      · have hj : 1 ≤ j := by omega
        have hle : 2 * j + 1 ≤ N := by
          rcases not_and_or.mp h0 with h | h
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) h1; have := x.1.isLt; omega
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) h2; have := x.2.isLt; omega
        omega
      · have : 2 * (j - 1) + 3 = 2 * j + 1 := by omega
        rw [this]; exact ⟨h1, h2⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hD : ∀ k, ((D k).card : ℝ) ≤ ((N : ℝ) / (2 * k + 3) + 1) ^ 2 := by
    intro k
    have : D k = (Finset.univ.filter fun a : Fin N => (2 * k + 3) ∣ (a : ℕ)) ×ˢ
        (Finset.univ.filter fun a : Fin N => (2 * k + 3) ∣ (a : ℕ)) := by
      ext x; simp [D]
    rw [this, Finset.card_product, Nat.cast_mul, ← sq]
    have h1 := card_dvd_le N (2 * k + 3) (by omega)
    have h2 : ((N / (2 * k + 3) : ℕ) : ℝ) ≤ (N : ℝ) / (2 * k + 3) := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 * k + 3); push_cast at this; exact this
    have h3 : ((Finset.univ.filter fun a : Fin N => (2 * k + 3) ∣ (a : ℕ)).card : ℝ) ≤
        (N : ℝ) / (2 * k + 3) + 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1; push_cast at this; linarith
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hexp : ∀ k : ℕ, ((N : ℝ) / (2 * k + 3) + 1) ^ 2 =
      N ^ 2 * (1 / ((2 * k + 3) ^ 2)) + 2 * N / (2 * k + 3) + 1 := by
    intro k; field_simp; ring
  have hterm : ∀ k : ℕ, ((N : ℝ) / (2 * k + 3) + 1) ^ 2 ≤
      N ^ 2 * (1 / ((2 * k + 3) ^ 2)) + (2 * N / 3 + 1) := by
    intro k
    rw [hexp]
    have : 2 * (N : ℝ) / (2 * k + 3) ≤ 2 * N / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)
    linarith
  calc ((Finset.univ.filter fun x : Fin N × Fin N => OddBad x.1 x.2).card : ℝ)
      ≤ ∑ k ∈ Finset.range K, ((D k).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ k ∈ Finset.range K, (N ^ 2 * (1 / ((2 * (k : ℝ) + 3) ^ 2)) + (2 * N / 3 + 1)) :=
        Finset.sum_le_sum fun k _ => (hD k).trans (hterm k)
    _ = N ^ 2 * ∑ k ∈ Finset.range K, (1 / ((2 * (k : ℝ) + 3) ^ 2)) + K * (2 * N / 3 + 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ N ^ 2 * (5 / 18) + ((N : ℝ) / 2 + 1) * (2 * N / 3 + 1) := by
        have hK : (K : ℝ) ≤ (N : ℝ) / 2 + 1 := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2)
          simp only [K]; push_cast at this ⊢; linarith
        gcongr
        exact sum_inv_odd_sq_le K
    _ ≤ (11 / 18 + 3 / N) * N ^ 2 := by
        rw [show (11 / 18 + 3 / (N : ℝ)) * N ^ 2 = 11 / 18 * N ^ 2 + 3 * N by field_simp]
        nlinarith

/-- **"The odd part of the GCD is one" with constant probability** ([DGHV10, §4.1, Step 4],
with an explicit constant): for `a, b` uniform on `[0, N)`, the probability that they have no
common odd divisor `> 1` is at least `7/18 − 3/N`. -/
theorem prob_oddCoprime_ge (N : ℕ) [NeZero N] :
    7 / 18 - 3 / (N : ℝ) ≤
      prob (uniform (Fin N × Fin N)) {x | ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1} := by
  classical
  have hc := prob_uniform (α := Fin N × Fin N) {x | OddBad x.1 x.2}
  simp only [Set.mem_setOf_eq] at hc
  have hu := prob_union_le (uniform (Fin N × Fin N)) {x | OddBad x.1 x.2}
    {x | ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1}
  have hall : {x : Fin N × Fin N | OddBad x.1 x.2} ∪
      {x | ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, OddBad]
    by_cases hb : ∃ d, Odd d ∧ d ≠ 1 ∧ d ∣ (x.1 : ℕ) ∧ d ∣ (x.2 : ℕ)
    · exact Or.inl hb
    · right; intro d hd h1 h2; by_contra hne; exact hb ⟨d, hd, hne, h1, h2⟩
  rw [hall] at hu
  have h1 : prob (uniform (Fin N × Fin N)) Set.univ = 1 := by
    unfold prob; simp; field_simp
    exact div_self (by exact_mod_cast NeZero.ne N)
  rw [h1] at hu
  have hb := card_bad_le N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcard : (Fintype.card (Fin N × Fin N) : ℝ) = N ^ 2 := by simp [sq]
  rw [hcard] at hc
  have : prob (uniform (Fin N × Fin N)) {x | OddBad x.1 x.2} ≤ 11 / 18 + 3 / N := by
    rw [hc, div_le_iff₀ (by positivity)]
    convert hb using 2
  linarith
