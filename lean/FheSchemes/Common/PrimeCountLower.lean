/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.NumberTheory.Chebyshev

/-!
# A Chebyshev lower bound for the number of primes

`π(2^k) ≥ 2^k/k` for `k ≥ 3`, from Mathlib's Chebyshev bounds `ψ(n) ≥ n·log 2` (`n ≥ 7`) and
`ψ(n) ≤ π(n)·log n`. Used to bound from below the number of admissible `q_0` in [CMNT11, §3.1]
(every prime `≥ 2^λ` is a square-free `2^λ`-rough integer).
-/

namespace FheSchemes

open Real Chebyshev

/-- **Chebyshev**: `2^k/k ≤ π(2^k)` for `k ≥ 3`. -/
theorem two_pow_div_le_primeCounting {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ k / k ≤ Nat.primeCounting (2 ^ k) := by
  have h7 : 7 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have h1 := psi_ge_of_seven_le h7
  have h2 := psi_le_primeCounting_mul_log (2 ^ k)
  have hl : log ((2 ^ k : ℕ) : ℝ) = k * log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hl] at h2
  have hlog : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ hk0]
  push_cast at h1 h2
  have h3 : (2 : ℝ) ^ k * log 2 ≤ (Nat.primeCounting (2 ^ k) * k) * log 2 := by
    nlinarith
  exact le_of_mul_le_mul_right h3 hlog
end FheSchemes
