/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Elementary bounds on power sums

Used to bound the distribution of the largest of `τ + 1` uniform samples (the `x_0` of DGHV
KeyGen, [DGHV10, §3]): `Pr[max = v] ∝ (v+1)^{τ+1} − v^{τ+1}`.

* `pow_succ_sub_pow_le`: `a^{k+1} − b^{k+1} ≤ (k+1)·a^k·(a − b)` for `0 ≤ b ≤ a`;
* `sum_pow_ge`: `(k+1)·∑_{v<N} v^k ≥ (N−1)^{k+1}`;
* `sum_pow_odd_ge`: `2·∑_{v<N, v odd} v^k ≥ ∑_{v<N} v^k − N^k`;
* `card_odd_range`: `#{j < 2K+1 | j odd} = K`.
-/

namespace FheSchemes.PowerSum

open Finset

theorem pow_succ_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * a ^ k * (a - b) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc ∑ i ∈ range (k + 1), a ^ i * b ^ (k + 1 - 1 - i)
      ≤ ∑ _i ∈ range (k + 1), a ^ k := sum_le_sum fun i hi => by
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have h1 : b ^ (k + 1 - 1 - i) ≤ a ^ (k - i) := pow_le_pow_left₀ hb hab _
        have h2 : a ^ i * a ^ (k - i) = a ^ k := by rw [← pow_add]; congr 1; omega
        have h3 : (0 : ℝ) ≤ a ^ i := pow_nonneg (hb.trans hab) _
        rw [show k + 1 - 1 - i = k - i by omega]
        calc a ^ i * b ^ (k - i) ≤ a ^ i * a ^ (k - i) := mul_le_mul_of_nonneg_left h1 h3
          _ = a ^ k := h2
    _ = (k + 1) * a ^ k := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem sum_pow_ge' (k N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) - 1) ^ (k + 1) ≤ (k + 1) * ∑ v ∈ range N, (v : ℝ) ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, sub_self, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, range_one, sum_singleton, Nat.cast_zero]
    positivity
  | succ N hN ih =>
    rw [sum_range_succ, mul_add]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := pow_succ_sub_pow_le (a := (N : ℝ)) (b := (N : ℝ) - 1) (by linarith) (by linarith) k
    push_cast
    have e : ((N : ℝ) + 1 - 1) = N := by ring
    rw [e]
    nlinarith

theorem sum_pow_odd_ge (k N : ℕ) :
    ∑ v ∈ range N, (v : ℝ) ^ k - (N : ℝ) ^ k ≤
      2 * ∑ v ∈ (range N).filter (fun v => Odd v), (v : ℝ) ^ k := by
  have hsplit := sum_filter_add_sum_filter_not (range N) (fun v => Odd v) (fun v => (v : ℝ) ^ k)
  have hev : ∑ v ∈ (range N).filter (fun v => ¬ Odd v), (v : ℝ) ^ k ≤
      ∑ v ∈ (range (N + 1)).filter (fun v => Odd v), (v : ℝ) ^ k := by
    calc ∑ v ∈ (range N).filter (fun v => ¬ Odd v), (v : ℝ) ^ k
        ≤ ∑ v ∈ (range N).filter (fun v => ¬ Odd v), ((v + 1 : ℕ) : ℝ) ^ k :=
          sum_le_sum fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
      _ = ∑ w ∈ ((range N).filter (fun v => ¬ Odd v)).image (fun v : ℕ => v + 1),
            ((w : ℕ) : ℝ) ^ k := by
          rw [sum_image]; intro a _ b _ h; simpa using h
      _ ≤ ∑ v ∈ (range (N + 1)).filter (fun v => Odd v), (v : ℝ) ^ k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro w hw
          simp only [mem_image, mem_filter, mem_range] at hw ⊢
          obtain ⟨v, ⟨hv, hodd⟩, rfl⟩ := hw
          refine ⟨by omega, ?_⟩
          rw [Nat.not_odd_iff_even] at hodd
          exact hodd.add_one
  have hodd : ∑ v ∈ (range (N + 1)).filter (fun v => Odd v), (v : ℝ) ^ k ≤
      ∑ v ∈ (range N).filter (fun v => Odd v), (v : ℝ) ^ k + (N : ℝ) ^ k := by
    rw [range_add_one, filter_insert]
    split_ifs
    · rw [sum_insert (by simp)]; linarith
    · linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) k]
  linarith

theorem card_odd_range (K : ℕ) : ((range (2 * K + 1)).filter fun j => Odd j).card = K := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, range_add_one, range_add_one, filter_insert,
      filter_insert]
    have h1 : ¬ Odd (2 * K + 1 + 1) := by rw [Nat.not_odd_iff_even]; exact ⟨K + 1, by ring⟩
    have h2 : Odd (2 * K + 1) := ⟨K, rfl⟩
    rw [if_neg h1, if_pos h2, card_insert_of_notMem (by simp), ih]

end FheSchemes.PowerSum
