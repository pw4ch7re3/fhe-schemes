/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# The binary GCD algorithm on quotients ([DGHV10, §4.1, Step 3], after [Knuth, §4.5.2])

[DGHV10, §4.1, Step 3] runs "the binary GCD algorithm [14]" on the quotients `q_p(z_i)`:
"1. If `z_2 > z_1` then swap them. 2. Use the oracle to learn the parity bit of both `q_p(z_1)`
and `q_p(z_2)`, denote `b_i = [q_p(z_i)]_2`. 3. If both `q_p(z_i)` are odd then replace
`z_1 ← z_1 − z_2` and set `b_1 ← 0`. 4. For each `z_i` with `b_i = 0`, replace
`z_i ← (z_i − parity(z_i))/2`." ... "Hence after `O(γ)` iterations we will finally get two
integers `z'_1, z'_2` with `z'_2 = 0` and `q_p(z'_1)` being the odd part of
`GCD(q_p(z_1), q_p(z_2))`."

This file is the algorithm on the quotients themselves (natural numbers):
* `order` (line 1) and `bstep` (lines 3–4), `T = bstep ∘ order` one iteration;
* `oddDiv_iterate`: the common odd divisors never change;
* `iterate_term`: after `size a + size b + 1` iterations the state is `(g, 0)` with `g` odd or
  zero (each non-final iteration lowers the total bit length, which makes "`O(γ)` iterations"
  precise);
* `bgcd_spec`, `bgcd_eq_one`: `g` is the largest odd common divisor ("the odd part of the
  GCD"); it is `1` when `a, b` have no odd common divisor `> 1`;
* `iterate_one`, `bits_spell` ([DGHV10, §4.1, Step 4]): with second input `1`, "the sequence
  of parity bits of the `q_p(z_1)`'s in all the iterations spell out the binary representation".
-/

namespace FheSchemes.BinaryGCD

/-- **Algorithm** (line 1): put the larger value first. -/
def order (s : ℕ × ℕ) : ℕ × ℕ := if s.1 < s.2 then (s.2, s.1) else s

/-- **Algorithm** (lines 3–4): subtract when both are odd, then halve the even ones. -/
def bstep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 % 2 = 1 ∧ s.2 % 2 = 1 then ((s.1 - s.2) / 2, s.2)
  else (if s.1 % 2 = 0 then s.1 / 2 else s.1, if s.2 % 2 = 0 then s.2 / 2 else s.2)

/-- **Algorithm** (one iteration, lines 1–4). -/
def T (s : ℕ × ℕ) : ℕ × ℕ := bstep (order s)

/-- Final states: `(g, 0)` with `g` odd or zero. -/
def Term (s : ℕ × ℕ) : Prop := s.2 = 0 ∧ (s.1 % 2 = 1 ∨ s.1 = 0)

/-- Total bit length. -/
def Φ (s : ℕ × ℕ) : ℕ := Nat.size s.1 + Nat.size s.2

lemma order_snd_le (s : ℕ × ℕ) : (order s).2 ≤ (order s).1 := by
  unfold order; split_ifs with h
  · exact h.le
  · exact Nat.le_of_not_lt h

lemma Φ_order (s : ℕ × ℕ) : Φ (order s) = Φ s := by
  unfold order Φ; split_ifs <;> simp [add_comm]

lemma order_dvd (s : ℕ × ℕ) (d : ℕ) : (d ∣ (order s).1 ∧ d ∣ (order s).2) ↔ (d ∣ s.1 ∧ d ∣ s.2) := by
  unfold order; split_ifs <;> simp [and_comm]

lemma odd_dvd_half {d n : ℕ} (hd : Odd d) (hn : n % 2 = 0) : d ∣ n / 2 ↔ d ∣ n := by
  have hcop : Nat.Coprime d 2 := Nat.Coprime.symm ((Nat.coprime_two_left).mpr hd)
  have : n = 2 * (n / 2) := by omega
  conv_rhs => rw [this]
  exact (Nat.Coprime.dvd_mul_left hcop).symm

lemma bstep_dvd {t : ℕ × ℕ} (ht : t.2 ≤ t.1) {d : ℕ} (hd : Odd d) :
    (d ∣ (bstep t).1 ∧ d ∣ (bstep t).2) ↔ (d ∣ t.1 ∧ d ∣ t.2) := by
  obtain ⟨a, b⟩ := t
  simp only at ht ⊢
  unfold bstep
  split_ifs with h h1 h2 h2 h1 h2 h2
  · simp only
    rw [odd_dvd_half hd (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have : a = (a - b) + b := by omega
      rw [this]; exact dvd_add h1 h2
    · rintro ⟨h1, h2⟩; exact ⟨Nat.dvd_sub h1 h2, h2⟩
  all_goals simp only
  all_goals first
    | rw [odd_dvd_half hd h1, odd_dvd_half hd h2]
    | rw [odd_dvd_half hd h1]
    | rw [odd_dvd_half hd h2]

lemma size_lt_of_le_half {m n : ℕ} (hn : 0 < n) (hm : m ≤ n / 2) : Nat.size m < Nat.size n := by
  have hs : 0 < Nat.size n := Nat.size_pos.mpr hn
  have hlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have : m < 2 ^ (Nat.size n - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, Nat.size n = k + 1 := ⟨Nat.size n - 1, by omega⟩
    rw [hk, pow_succ] at hlt
    rw [hk, Nat.add_sub_cancel]
    omega
  have := Nat.size_le.mpr this
  omega

lemma bstep_term {t : ℕ × ℕ} (h : Term t) : bstep t = t := by
  obtain ⟨a, b⟩ := t
  obtain ⟨hb, ha⟩ := h
  simp only at hb ha
  subst hb
  unfold bstep
  rcases ha with ha | ha
  · simp [ha]
  · subst ha; simp

lemma order_term {t : ℕ × ℕ} (h : Term t) : order t = t := by
  unfold order; rw [if_neg (by rw [h.1]; exact Nat.not_lt_zero _)]

lemma T_term {t : ℕ × ℕ} (h : Term t) : T t = t := by
  unfold T; rw [order_term h, bstep_term h]

lemma bstep_Φ {t : ℕ × ℕ} (ht : t.2 ≤ t.1) (hn : ¬ Term t) : Φ (bstep t) < Φ t := by
  obtain ⟨a, b⟩ := t
  simp only [Term, not_and_or] at ht hn
  unfold bstep Φ
  split_ifs with h h1 h2 h2 h1 h2 h2
  · simp only
    have h1 := size_lt_of_le_half (m := (a - b) / 2) (n := a) (by omega) (by omega)
    omega
  · -- both even
    simp only
    have h1' := size_lt_of_le_half (m := a / 2) (n := a) (by omega) le_rfl
    have h2' := Nat.size_le_size (Nat.div_le_self b 2)
    omega
  · simp only
    have h1' := size_lt_of_le_half (m := a / 2) (n := a) (by omega) le_rfl
    omega
  · simp only
    have h2' := size_lt_of_le_half (m := b / 2) (n := b) (by omega) le_rfl
    omega
  · omega

lemma T_dvd (s : ℕ × ℕ) {d : ℕ} (hd : Odd d) :
    (d ∣ (T s).1 ∧ d ∣ (T s).2) ↔ (d ∣ s.1 ∧ d ∣ s.2) := by
  unfold T; rw [bstep_dvd (order_snd_le s) hd, order_dvd]

/-- The values never exceed the larger input. -/
lemma T_le (s : ℕ × ℕ) : (T s).1 ≤ max s.1 s.2 ∧ (T s).2 ≤ max s.1 s.2 := by
  obtain ⟨a, b⟩ := s
  unfold T bstep order
  simp only
  split_ifs <;> simp only <;> omega

lemma order_le (s : ℕ × ℕ) : (order s).1 ≤ max s.1 s.2 ∧ (order s).2 ≤ max s.1 s.2 := by
  obtain ⟨a, b⟩ := s
  unfold order
  simp only
  split_ifs <;> simp only <;> omega

/-- **Invariant**: the common odd divisors never change. -/
theorem oddDiv_iterate (s : ℕ × ℕ) {d : ℕ} (hd : Odd d) (n : ℕ) :
    (d ∣ (T^[n] s).1 ∧ d ∣ (T^[n] s).2) ↔ (d ∣ s.1 ∧ d ∣ s.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', T_dvd _ hd, ih]

/-- **Progress**: every iteration either reaches a final state or lowers the bit length. -/
theorem iterate_progress (s : ℕ × ℕ) (n : ℕ) : Term (T^[n] s) ∨ Φ (T^[n] s) + n ≤ Φ s := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set x := T^[n] s
    by_cases hx : Term x
    · left; rw [T_term hx]; exact hx
    by_cases ho : Term (order x)
    · left; unfold T; rw [bstep_term ho]; exact ho
    · right
      have h1 : Φ (T x) < Φ x := by
        unfold T; rw [← Φ_order x]; exact bstep_Φ (order_snd_le x) ho
      rcases ih with h | h
      · exact absurd h hx
      · omega

/-- **Termination in `O(γ)` iterations**. -/
theorem iterate_term (s : ℕ × ℕ) {n : ℕ} (hn : Φ s < n) : Term (T^[n] s) := by
  rcases iterate_progress s n with h | h
  · exact h
  · omega

/-- **Binary GCD is correct** ([DGHV10, §4.1, Step 3]): after more than `size a + size b`
iterations the state is `(g, 0)` where `g` is odd (or zero) and its odd divisors are exactly
the common odd divisors of `a` and `b`, i.e. `g` is the odd part of `gcd(a, b)`. -/
theorem bgcd_spec (a b : ℕ) {n : ℕ} (hn : Nat.size a + Nat.size b < n) :
    (T^[n] (a, b)).2 = 0 ∧ ((T^[n] (a, b)).1 % 2 = 1 ∨ (T^[n] (a, b)).1 = 0) ∧
      ∀ d, Odd d → (d ∣ (T^[n] (a, b)).1 ↔ d ∣ a ∧ d ∣ b) := by
  obtain ⟨h2, h1⟩ := iterate_term (a, b) (n := n) hn
  refine ⟨h2, h1, fun d hd => ?_⟩
  have := oddDiv_iterate (a, b) hd n
  rw [h2] at this
  simpa using this

/-- If `a, b` have no common odd divisor other than `1`, binary GCD ends with `1`
("the odd part of `GCD(q_p(z*_1), q_p(z*_2))` is one", [DGHV10, §4.1, Step 4]). -/
theorem bgcd_eq_one (a b : ℕ) {n : ℕ} (hn : Nat.size a + Nat.size b < n)
    (hab : ∀ d, Odd d → d ∣ a → d ∣ b → d = 1) : (T^[n] (a, b)).1 = 1 := by
  obtain ⟨-, h1, hd⟩ := bgcd_spec a b hn
  rcases h1 with h1 | h1
  · have hodd : Odd (T^[n] (a, b)).1 := Nat.odd_iff.mpr h1
    obtain ⟨ha, hb⟩ := (hd _ hodd).mp dvd_rfl
    exact hab _ hodd ha hb
  · have h3 : Odd 3 := ⟨1, rfl⟩
    obtain ⟨ha, hb⟩ := (hd 3 h3).mp (by rw [h1]; exact dvd_zero 3)
    exact absurd (hab 3 h3 ha hb) (by norm_num)

/-! ### Step 4: reading off the bits -/

lemma T_one {m : ℕ} (hm : 1 ≤ m) : T (m, 1) = (m / 2, 1) := by
  have ho : order (m, 1) = (m, 1) := by unfold order; rw [if_neg (by simp only; omega)]
  unfold T; rw [ho]; unfold bstep; simp only
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_neg (by omega)]; simp [h]
  · rw [if_pos (by simp [h])]; ext <;> simp; omega

/-- With second input `1`, the first coordinate after `j` iterations is `⌊m/2^j⌋`. -/
theorem iterate_one {m j : ℕ} (hj : 2 ^ j ≤ m) : T^[j] (m, 1) = (m / 2 ^ j, 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : 2 ^ j ≤ m := le_trans (Nat.pow_le_pow_right two_pos (Nat.le_succ j)) hj
    rw [Function.iterate_succ_apply', ih hj', T_one, Nat.div_div_eq_div_mul, ← pow_succ]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [one_mul]; exact hj')

lemma mod_pow_eq_sum (m : ℕ) (n : ℕ) :
    m % 2 ^ n = ∑ j ∈ Finset.range n, 2 ^ j * (m / 2 ^ j % 2) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]

/-- **The parity bits spell `m`** ([DGHV10, §4.1, Step 4]): running binary GCD on `(m, 1)`,
the parities of the first coordinate over the first `size m` iterations are the binary digits
of `m`. -/
theorem bits_spell (m : ℕ) :
    m = ∑ j ∈ Finset.range (Nat.size m), 2 ^ j * ((T^[j] (m, 1)).1 % 2) := by
  have h : m = m % 2 ^ Nat.size m := (Nat.mod_eq_of_lt (Nat.lt_size_self m)).symm
  conv_lhs => rw [h, mod_pow_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [iterate_one (Nat.lt_size.mp (Finset.mem_range.mp hj))]

end FheSchemes.BinaryGCD
