import FheSchemes.Common.LangWeil.KalThm5

/-!
# Degree arithmetic for the obstruction polynomials

The degree bounds of `cm06_theorem_3_3` and `kal95_theorem_5` are sums
`∑_{j=0}^{N} (ℓ - j)` over the `N + 1` rows used by the minor of the linear
system (8) of [CM06, §3]. This file evaluates them in the closed forms of the papers.

* `card_Idx`: the system (8) for factors of degree `≤ D` has
  `(D + 1)(D + 2)/2 - 1` unknowns (the coefficients `a_{µ,η}`, `µ < D`, `µ + η ≤ D`).
* `cm06_theorem_3_3_degree`: `δ · ∑ = Dδ²(D+1)(D+2) - (D²+3D)(D²+3D+2)δ/8`,
  the bound for `deg Ψ_D` stated in [CM06, Theorem 3.3].
* `kal95_theorem_5_degree`: the sum for `D = δ - 1` is at most
  `3δ⁴/2 - 2δ³ + δ²/2`, the bound for `deg Ψ` stated in [CM06, §3] (from [Kal95, Theorem 5]).
  We use `δ(δ+1)/2 - 1` unknowns instead of Kaltofen's `δ² - 1`, so our bound is sharper.
-/

namespace FheSchemes.LangWeil

open Finset

/-- The number of unknowns of the system (8) of [CM06, §3]: `2 (|Idx D| + 1) = (D+1)(D+2)`. -/
theorem card_Idx (D : ℕ) : 2 * (Fintype.card (Idx D) + 1) = (D + 1) * (D + 2) := by
  classical
  have h1 : Fintype.card (Idx D) = ∑ u ∈ range D, (D - u + 1) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun u ↦ D - u + 1)]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun η ↦ if (u : ℕ) + η ≤ D then 1 else 0), ← card_filter]
    have : (range (D + 1)).filter (fun η ↦ (u : ℕ) + η ≤ D) = range (D - u + 1) := by
      ext η; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have h2 : ∑ u ∈ range D, (D - u + 1) = ∑ k ∈ range D, (k + 2) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk; omega
  rw [h1, h2, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have h3 := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel] at h3
    nlinarith

/-- Closed form of `∑_{j<n} (ℓ - j)` when `n ≤ ℓ + 1`. -/
theorem sum_range_sub (n ℓ : ℕ) (h : n ≤ ℓ + 1) :
    2 * ∑ j ∈ range n, (ℓ - j) + n * n = 2 * n * ℓ + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have ih := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = n + k := ⟨ℓ - n, by omega⟩
    rw [Nat.add_sub_cancel_left]
    nlinarith

/-- **[CM06, Theorem 3.3]** degree formula: the bound of `cm06_theorem_3_3` equals
`Dδ²(D+1)(D+2) - (D²+3D)(D²+3D+2)δ/8` (stated multiplied by 8). -/
theorem cm06_theorem_3_3_degree {D δ : ℕ} (hD : D < δ) :
    8 * (δ * ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * δ - j)) +
        (D ^ 2 + 3 * D) * (D ^ 2 + 3 * D + 2) * δ =
      8 * (D * δ ^ 2 * (D + 1) * (D + 2)) := by
  have hc := card_Idx D
  set M := Fintype.card (Idx D) + 1 with hM
  have hle : M ≤ 2 * D * δ + 1 := by nlinarith
  have hs := sum_range_sub M (2 * D * δ) hle
  set S := ∑ j ∈ range M, (2 * D * δ - j)
  zify at hs hc ⊢
  linear_combination (4 * (δ : ℤ)) * hs +
    (8 * (D : ℤ) * δ ^ 2 - δ * ((D + 1) * (D + 2) + 2 * M) + 2 * δ) * hc

/-- **[CM06, §3]** (from [Kal95, Theorem 5]): the degree bound of `kal95_theorem_5` is at most
`3δ⁴/2 - 2δ³ + δ²/2` (stated multiplied by 2). -/
theorem kal95_theorem_5_degree (δ : ℕ) :
    2 * ∑ j ∈ range (Fintype.card (Idx (δ - 1)) + 1), (2 * (δ - 1) * δ - j) + 4 * δ ^ 3 ≤
      3 * δ ^ 4 + δ ^ 2 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · simp
  have hc := card_Idx (δ - 1)
  set M := Fintype.card (Idx (δ - 1)) + 1
  obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  have hle : M ≤ 2 * d * (d + 1) + 1 := by nlinarith
  have hs := sum_range_sub M (2 * d * (d + 1)) hle
  set S := ∑ j ∈ range M, (2 * d * (d + 1) - j)
  zify at hs hc ⊢
  rcases Nat.lt_or_ge d 2 with h | h
  · interval_cases d
    · have hM1 : (M : ℤ) = 1 := by norm_num at hc; linarith
      rw [hM1] at hs; push_cast at hs ⊢; linarith
    · have hM1 : (M : ℤ) = 3 := by norm_num at hc; linarith
      rw [hM1] at hs; push_cast at hs ⊢; linarith
  · have hd : (2 : ℤ) ≤ d := by exact_mod_cast h
    nlinarith [sq_nonneg ((M : ℤ) - 1), mul_nonneg (mul_nonneg (sq_nonneg (d : ℤ))
      (by linarith : (0 : ℤ) ≤ d)) (by linarith : (0 : ℤ) ≤ d - 2)]

end FheSchemes.LangWeil
