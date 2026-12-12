/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Chebyshev series and division by `T_n` ([BMTH21, §3, Algorithms 1–2])

A polynomial in Chebyshev basis is `p = Σ_{i<N} c_i T_i` (`chebSum c N`). Step 5 of
[BMTH21, Algorithm 1] (line 12 of Algorithm 2, after [HK20, §4.2]) writes a polynomial of degree
`< 2n` as `p = q·T_n + r` with `q, r` of degree `< n`, again in Chebyshev basis. [BMTH21] do not
spell out `q` and `r`; from `T_{n+j} = 2 T_n T_j − T_{n−j}` (step 4 of Algorithm 1) one gets

* `q_0 = c_n`, `q_j = 2 c_{n+j}` (`1 ≤ j < n`);
* `r_0 = c_0`, `r_i = c_i − c_{2n−i}` (`1 ≤ i < n`),

and `chebSum_split` proves `chebSum c (2n) = T_n · chebSum q n + chebSum r n`.
-/

namespace FheSchemes.Approx

open Polynomial Finset
open Polynomial.Chebyshev (T T_mul_T T_natAbs T_zero)

variable {R : Type*} [CommRing R]

/-- `Σ_{i<N} c_i T_i` ([BMTH21, Algorithm 1, input]). -/
noncomputable def chebSum (c : ℕ → R) (N : ℕ) : R[X] :=
  ∑ i ∈ range N, C (c i) * T R i

/-- Quotient coefficients of the division by `T_n`. -/
def chebQuot (c : ℕ → R) (n : ℕ) (j : ℕ) : R :=
  if j = 0 then c n else 2 * c (n + j)

/-- Remainder coefficients of the division by `T_n`. -/
def chebRem (c : ℕ → R) (n : ℕ) (i : ℕ) : R :=
  if i = 0 then c 0 else c i - c (2 * n - i)

/-- Step 4 of [BMTH21, Algorithm 1]: `T_{a+b} = 2 T_a T_b − T_{|a−b|}`. -/
lemma T_add_nat (a b : ℕ) : T R ((a + b : ℕ) : ℤ) =
    2 * T R (a : ℤ) * T R (b : ℤ) - T R (((a : ℤ) - b).natAbs : ℤ) := by
  rw [T_natAbs, T_mul_T]; push_cast; ring

/-- **[BMTH21, Algorithm 1 step 5]**: `p = q · T_n + r`. -/
theorem chebSum_split (c : ℕ → R) (k : ℕ) :
    chebSum c (2 * (k + 1)) =
      T R ((k + 1 : ℕ) : ℤ) * chebSum (chebQuot c (k + 1)) (k + 1) +
        chebSum (chebRem c (k + 1)) (k + 1) := by
  set n := k + 1 with hn
  -- high part: `Σ_{j<n} c_{n+j} T_{n+j}`
  have hsplit : chebSum c (2 * n) =
      chebSum c n + ∑ j ∈ range n, C (c (n + j)) * T R ((n + j : ℕ) : ℤ) := by
    rw [chebSum, two_mul, sum_range_add, chebSum]
  -- `T_{n+j} = 2 T_n T_j − T_{n−j}`
  have hT : ∀ j < n, T R ((n + j : ℕ) : ℤ) =
      2 * T R (n : ℤ) * T R (j : ℤ) - T R ((n - j : ℕ) : ℤ) := by
    intro j hj
    rw [T_add_nat]
    congr 3
    omega
  -- quotient side
  have hq : T R (n : ℤ) * chebSum (chebQuot c n) n =
      ∑ j ∈ range n, C (c (n + j)) * (2 * T R (n : ℤ) * T R (j : ℤ)) - C (c n) * T R (n : ℤ) := by
    rw [chebSum, mul_sum, hn, sum_range_succ', sum_range_succ' (fun j => C (c (k + 1 + j)) * _)]
    simp only [chebQuot, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, T_zero, mul_one,
      add_zero]
    have : ∀ i ∈ range k, T R ((k + 1 : ℕ) : ℤ) * (C (2 * c (k + 1 + (i + 1))) * T R ((i + 1 : ℕ) : ℤ))
        = C (c (k + 1 + (i + 1))) * (2 * T R ((k + 1 : ℕ) : ℤ) * T R ((i + 1 : ℕ) : ℤ)) :=
      fun i _ => by simp only [map_mul, map_ofNat]; ring
    rw [sum_congr rfl this]
    ring
  -- remainder side: `Σ_{j<n} c_{n+j} T_{n−j} = Σ_{i<n} [i ≥ 1] c_{2n−i} T_i + c_n T_n`
  have hr : chebSum (chebRem c n) n =
      chebSum c n - (∑ j ∈ range n, C (c (n + j)) * T R ((n - j : ℕ) : ℤ) - C (c n) * T R (n : ℤ)) := by
    have hrefl : ∑ j ∈ range n, C (c (n + j)) * T R ((n - j : ℕ) : ℤ) - C (c n) * T R (n : ℤ) =
        ∑ i ∈ range n, (if i = 0 then 0 else C (c (2 * n - i)) * T R (i : ℤ)) := by
      rw [hn, sum_range_succ', sum_range_succ']
      simp only [add_zero, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte, add_sub_cancel_right]
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      congr 3 <;> omega
    rw [hrefl, chebSum, chebSum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0
    · simp [chebRem, hi]
    · simp only [chebRem, hi, ↓reduceIte, C_sub]; ring
  rw [hsplit, hq, hr, sum_congr rfl fun j hj => by rw [hT j (mem_range.1 hj)]]
  simp only [mul_sub, sum_sub_distrib]
  ring

end FheSchemes.Approx
