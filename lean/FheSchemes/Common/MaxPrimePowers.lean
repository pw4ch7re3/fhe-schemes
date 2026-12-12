/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import FheSchemes.Common.CRTMaps

/-!
# Maximal prime powers and the CRT modulus of [AP14]  ([AP14, §2.2, Lemma 2.2])

[AP14, Lemma 2.2]: "For all `x ≥ 7`, the product of all maximal prime powers `r_i ≤ x` is at least
`exp(3x/4)`. For any given lower bound `q₀ ≥ 191 > exp(21/4)`, we can therefore efficiently find a
`q ≥ q₀` whose maximal prime-power divisors are all at most `x = 43 log q₀ ≥ 7`."

The maximal prime powers `≤ n` are `p^{⌊log_p n⌋}` for primes `p ≤ n`; their product is
`lcm(1, …, n)` (`Nat.lcmUpto_eq_prod_pow_log`).

* `maxPP`, `maxPP_le`, `pairwise_coprime_maxPP` : the maximal prime powers are `≤ n` and pairwise
  coprime;
* `two_pow_le_prod_maxPP` : their product is at least `2^n` for `n ≥ 7` (Nair's bound,
  `Nat.Chebyshev.two_pow_le_lcmUpto`);
* `not_lemma22_real` : **Finding.** Lemma 2.2 as stated (real `x ≥ 7`) is false: for
  `x = 32/3` the maximal prime powers `≤ x` are those `≤ 10`, with product `2520 < e⁸ = exp(3x/4)`.
* `ap14_modulus` : the use of Lemma 2.2 in [AP14, §5.2] holds with Nair's bound instead: for
  `q₀ ≥ 2` and `n = ⌊43 log q₀⌋ ≥ 7`, `q = lcm(1, …, n) ≥ q₀` and `q = ∏ r_i` with pairwise
  coprime `r_i ≤ n`, indexed by `Fin t` as `GSW/Bootstrapping/CRT` needs.
-/

namespace FheSchemes

open Nat Finset

/-- **Definition.** The maximal power of `p` that is `≤ n`. -/
def maxPP (n p : ℕ) : ℕ := p ^ Nat.log p n

theorem maxPP_le {n p : ℕ} (hn : n ≠ 0) : maxPP n p ≤ n := Nat.pow_log_le_self p hn

theorem pairwise_coprime_maxPP (n : ℕ) :
    Set.Pairwise (primesLE n : Set ℕ) (Function.onFun Nat.Coprime (maxPP n)) := by
  intro p hp p' hp' hne
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime_of_mem_primesLE hp)
    (prime_of_mem_primesLE hp')).2 hne)

/-- The product of the maximal prime powers `≤ n` is `lcm(1, …, n)`. -/
theorem prod_maxPP (n : ℕ) : ∏ p ∈ primesLE n, maxPP n p = lcmUpto n :=
  (lcmUpto_eq_prod_pow_log n).symm

/-- **Theorem** (Nair). For `n ≥ 7`, `2^n ≤ ∏_{p ≤ n} p^{⌊log_p n⌋}`. -/
theorem two_pow_le_prod_maxPP {n : ℕ} (hn : 7 ≤ n) : 2 ^ n ≤ ∏ p ∈ primesLE n, maxPP n p := by
  rw [prod_maxPP]; exact Chebyshev.two_pow_le_lcmUpto hn

/-- **Finding** ([AP14, Lemma 2.2] fails for real `x`). For `x = 32/3 ≥ 7`, the maximal prime
powers `≤ x` are those `≤ 10`, and their product `lcm(1, …, 10) = 2520` is below
`exp(3x/4) = e⁸`. -/
theorem not_lemma22_real : ⌊(32 / 3 : ℝ)⌋₊ = 10 ∧ (lcmUpto 10 : ℝ) < Real.exp (3 * (32 / 3) / 4) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · have h10 : lcmUpto 10 = 2520 := by decide
    rw [h10, show (3 : ℝ) * (32 / 3) / 4 = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
      pow_le_pow_left₀ (by norm_num) h.le 8
    push_cast
    nlinarith [show (2520 : ℝ) < 2.7182818283 ^ 8 by norm_num]

/-- **Theorem** ([AP14, §2.2] after Lemma 2.2, with Nair's bound). For `q₀ ≥ 2` let
`n = ⌊43 log q₀⌋`. Then `n ≥ 7` and `q₀ ≤ lcm(1, …, n)`. -/
theorem le_lcmUpto_floor {q₀ : ℕ} (hq : 2 ≤ q₀) :
    7 ≤ ⌊43 * Real.log q₀⌋₊ ∧ q₀ ≤ lcmUpto ⌊43 * Real.log q₀⌋₊ := by
  set n := ⌊43 * Real.log q₀⌋₊ with hn
  have hq' : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq
  have hlog2 : Real.log 2 ≤ Real.log q₀ := Real.log_le_log (by norm_num) hq'
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlq : 0 < Real.log q₀ := by linarith
  have hfl : 43 * Real.log q₀ - 1 < n := by rw [hn]; exact Nat.sub_one_lt_floor _
  have h7 : 7 ≤ n := by
    have : (6 : ℝ) < n := by linarith
    exact_mod_cast (show (6 : ℝ) < n from this)
  refine ⟨h7, ?_⟩
  refine le_trans ?_ (Chebyshev.two_pow_le_lcmUpto h7)
  -- `q₀ = exp(log q₀) ≤ 2^n` since `n·log 2 ≥ (43 log q₀ − 1)·0.69 ≥ log q₀`
  have key : Real.log q₀ ≤ n * Real.log 2 := by
    have : (43 * Real.log q₀ - 1) * 0.69 ≤ n * Real.log 2 := by
      have h1 : (43 * Real.log q₀ - 1) * 0.69 ≤ n * 0.69 := by nlinarith
      have h2 : (n : ℝ) * 0.69 ≤ n * Real.log 2 := by
        exact mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg _)
      linarith
    nlinarith
  have : (q₀ : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < q₀), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith [mul_comm (Real.log 2) n])
  exact_mod_cast this

/-- The maximal prime powers `≤ n`, indexed by `Fin t`. -/
noncomputable def crtModuli (n : ℕ) : Fin (primesLE n).card → ℕ :=
  fun i => maxPP n ((primesLE n).equivFin.symm i)

theorem prod_crtModuli (n : ℕ) : ∏ i, crtModuli n i = lcmUpto n := by
  rw [← prod_maxPP, ← Finset.prod_coe_sort (primesLE n) (maxPP n)]
  exact Fintype.prod_equiv (primesLE n).equivFin.symm _ _ (fun _ => rfl)

theorem pairwise_coprime_crtModuli (n : ℕ) :
    Pairwise (Function.onFun Nat.Coprime (crtModuli n)) := by
  intro i j hij
  refine pairwise_coprime_maxPP n (((primesLE n).equivFin.symm i).2)
    (((primesLE n).equivFin.symm j).2) ?_
  intro h
  exact hij ((primesLE n).equivFin.symm.injective (Subtype.ext h))

theorem crtModuli_le {n : ℕ} (hn : n ≠ 0) (i : Fin (primesLE n).card) : crtModuli n i ≤ n :=
  maxPP_le hn

/-- **Theorem** ([AP14, §5.2]: "we can choose `q` … to be the product of all maximal
prime-powers `r_i` that are bounded by `O(log λ)`"). For `q₀ ≥ 2` and `n = ⌊43 log q₀⌋`,
`q = lcm(1, …, n) ≥ q₀`, `q = ∏ r_i` with pairwise coprime `r_i ≤ n`; in particular the CRT
maps `ℤ_q → ℤ_{r_i}` are jointly injective. -/
theorem ap14_modulus {q₀ : ℕ} (hq : 2 ≤ q₀) :
    let n := ⌊43 * Real.log q₀⌋₊
    q₀ ≤ lcmUpto n ∧ ∏ i, crtModuli n i = lcmUpto n ∧
      Pairwise (Function.onFun Nat.Coprime (crtModuli n)) ∧ (∀ i, crtModuli n i ≤ n) ∧
      ∀ (hdvd : ∀ i, crtModuli n i ∣ lcmUpto n) (v x : ZMod (lcmUpto n)),
        (∀ i, crtMap hdvd i v = crtMap hdvd i x) → v = x := by
  intro n
  obtain ⟨h7, hle⟩ := le_lcmUpto_floor hq
  have : NeZero (lcmUpto n) := ⟨lcmUpto_ne_zero n⟩
  refine ⟨hle, prod_crtModuli n, pairwise_coprime_crtModuli n,
    crtModuli_le (by omega), fun hdvd v x h => ?_⟩
  exact crtMap_injective hdvd (pairwise_coprime_crtModuli n) (by rw [prod_crtModuli]) v x h

end FheSchemes
