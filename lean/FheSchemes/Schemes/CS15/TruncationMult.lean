/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Truncation
import FheSchemes.Schemes.CS15.SHE

/-!
# Multiplication of truncated ciphertexts ([CS15, §5, item 4])

"In the multiplication stage, we use `ŷ` to be the vector of bit-length `(γ − ν)²` obtained by
removing all entries `(i, j)` of `y` such that `i < ν` or `j ≤ ν`. Given `ĉ_1` and `ĉ_2`, we set
`ĉ_mult = [⟨BD_γ̂(ĉ_1) ⊗ BD_γ̂(ĉ_2), ŷ⟩]_{x̂_0}`, where `γ̂ = γ − ν`. ... Thus
`ĉ_mult = pq + r + ⌊p/2⌉m_1m_2` for some `q, r ∈ ℤ` satisfying
`|r| < (γ̂ − η + 6)(|r_1| + |r_2|) + γ̂²·2^{ρ+1}`."

We read `ŷ_{i,j} = y_{i+ν, j+ν}` (`(γ − ν)²` entries; "`j ≤ ν`" would leave `(γ−ν)(γ−ν−1)`).

* `sum_bd_shift` / `mult_shift`: since `BD_γ(2^ν ĉ)` is `BD_γ̂(ĉ)` shifted by `ν` places,
  `⟨BD_γ̂(ĉ_1) ⊗ BD_γ̂(ĉ_2), ŷ⟩ = ⟨BD_γ(Nĉ_1) ⊗ BD_γ(Nĉ_2), y⟩`: the truncated product *is*
  SHE.Mult applied to `Nĉ_1, Nĉ_2` — before the reduction.
* `paper_trunc_mult_false`: the reduction modulo `x̂_0` is wrong: `x̂_0 = ⌊x_0/N⌉` is not close
  to a multiple of `p`, so subtracting multiples of it destroys the message. Counterexample:
  `p = 65521` (`η = 16`), `ρ = 1`, `ν = 4`, `γ̂ = 20`, `x_0 = 203p`, `y_{4,4} = 77p` (so
  `|y| ≤ x_0`), `c_1 = c_2 = 16` (encryptions of `0`, noise `16`), `ĉ_i = 1`;
  `ĉ_mult = [77p]_{x̂_0} = 57329 ≡ −8192 (mod p)`, but the claimed bound is `1920`.
* `trunc_mult_noise`: reducing modulo `x_0` instead, `ĉ_mult = [⟨…, ŷ⟩]_{x_0}` is a (full-size)
  encryption of `m_1m_2` with `|r| < (γ − η + 6)(|r_1| + |r_2| + N) + γ²·2^{ρ+1}` (Lemma 9 for the
  inputs `Nĉ_i`, whose noise is `r_i + (Nĉ_i − c_i)`, `|Nĉ_i − c_i| ≤ N/2`). The `N` term is
  forced by the paper's own `|ε_i| < 2(|r| + N)/p`, which its conclusion drops.
-/

namespace FheSchemes.CS15

open Finset

/-- The digits of `2^ν a` are those of `a`, shifted by `ν`. -/
lemma digitNat_shift (ν a i : ℕ) : Decomp.digitNat 2 (2 ^ ν * a) (ν + i) = Decomp.digitNat 2 a i := by
  unfold Decomp.digitNat
  rw [pow_add, Nat.mul_div_mul_left _ _ (by positivity)]

lemma digitNat_shift_lo {ν a j : ℕ} (hj : j < ν) : Decomp.digitNat 2 (2 ^ ν * a) j = 0 := by
  unfold Decomp.digitNat
  rw [show ν = j + (ν - j) by omega, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨k, hk⟩ : ∃ k, ν - j = k + 1 := ⟨ν - j - 1, by omega⟩
  rw [hk, pow_succ, mul_assoc, mul_left_comm]; exact Nat.mul_mod_right 2 _

lemma toNat_two_pow_mul (ν : ℕ) (c : ℤ) : (2 ^ ν * c).toNat = 2 ^ ν * c.toNat := by
  rcases le_or_gt 0 c with hc | hc
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hc, Int.toNat_of_nonneg (by positivity)]
  · rw [Int.toNat_eq_zero.mpr hc.le, Int.toNat_eq_zero.mpr (by
      have : (0 : ℤ) < 2 ^ ν := by positivity
      nlinarith)]; simp

lemma bd_shift (ν g : ℕ) (c : ℤ) (i : Fin g) :
    bd (ν + g) (2 ^ ν * c) (Fin.natAdd ν i) = bd g c i := by
  unfold bd
  have hpos : (0 : ℤ) < 2 ^ ν := by positivity
  by_cases hc : 0 ≤ c
  · have : 0 ≤ 2 ^ ν * c := mul_nonneg hpos.le hc
    simp only [this, hc, ite_true, Fin.val_natAdd]
    rw [toNat_two_pow_mul, digitNat_shift]
  · have : ¬ 0 ≤ 2 ^ ν * c := by push Not at hc ⊢; exact mul_neg_of_pos_of_neg hpos hc
    simp only [this, hc, ite_false, Fin.val_natAdd]
    rw [← mul_neg, toNat_two_pow_mul, digitNat_shift]

lemma bd_shift_lo (ν g : ℕ) (c : ℤ) (j : Fin ν) :
    bd (ν + g) (2 ^ ν * c) (Fin.castAdd g j) = 0 := by
  unfold bd
  have hj : ((Fin.castAdd g j : Fin (ν + g)) : ℕ) < ν := by simp
  have hpos : (0 : ℤ) < 2 ^ ν := by positivity
  by_cases hc : 0 ≤ c
  · have : 0 ≤ 2 ^ ν * c := mul_nonneg hpos.le hc
    simp only [this, ite_true]
    rw [toNat_two_pow_mul, digitNat_shift_lo hj]; simp
  · have : ¬ 0 ≤ 2 ^ ν * c := by push Not at hc ⊢; exact mul_neg_of_pos_of_neg hpos hc
    simp only [this, ite_false]
    rw [← mul_neg, toNat_two_pow_mul, digitNat_shift_lo hj]; simp

/-- The shifted multiplication key `ŷ_{i,j} = y_{i+ν, j+ν}`. -/
def shiftKey {ν g : ℕ} (y : Fin (ν + g) → Fin (ν + g) → ℤ) : Fin g → Fin g → ℤ :=
  fun i j => y (Fin.natAdd ν i) (Fin.natAdd ν j)

/-- `⟨BD_γ̂(ĉ_1) ⊗ BD_γ̂(ĉ_2), ŷ⟩ = ⟨BD_γ(2^ν ĉ_1) ⊗ BD_γ(2^ν ĉ_2), y⟩`. -/
theorem sum_bd_shift {ν g : ℕ} (y : Fin (ν + g) → Fin (ν + g) → ℤ) (c₁ c₂ : ℤ) :
    ∑ i, ∑ j, bd (ν + g) (2 ^ ν * c₁) i * bd (ν + g) (2 ^ ν * c₂) j * y i j =
      ∑ i, ∑ j, bd g c₁ i * bd g c₂ j * shiftKey y i j := by
  rw [Fin.sum_univ_add]
  simp only [bd_shift_lo, zero_mul, sum_const_zero, zero_add, bd_shift]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_add]
  simp only [bd_shift_lo, mul_zero, zero_mul, sum_const_zero, zero_add, bd_shift, shiftKey]

/-- **The truncated product is SHE.Mult on `Nĉ_1, Nĉ_2`** (for any reduction modulus). -/
theorem mult_shift {ν g : ℕ} (x0 : ℤ) (y : Fin (ν + g) → Fin (ν + g) → ℤ) (c₁ c₂ : ℤ) :
    mult x0 (shiftKey y) c₁ c₂ = mult x0 y (2 ^ ν * c₁) (2 ^ ν * c₂) := by
  unfold mult; rw [sum_bd_shift]

/-- **[CS15, §5, item 4], corrected** (reduce modulo `x_0`): for `N = 2^ν`, `γ = ν + γ̂`,
`ĉ_mult = [⟨BD_γ̂(ĉ_1) ⊗ BD_γ̂(ĉ_2), ŷ⟩]_{x_0}` encrypts `m_1m_2` with
`|r| < (γ − η + 6)(|r_1| + |r_2| + N) + γ²·2^{ρ+1}` (under Lemma 9's hypotheses for `Nĉ_i`). -/
theorem trunc_mult_noise {p η ρ ν g : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ ν + g + 2) (hγ : 3 ≤ ν + g)
    (hp : 2 ^ (η - 1) ≤ p) {x0 q0 r0 : ℤ} (hx0 : 0 < x0) (h0 : x0 = q0 * p + r0)
    (hr0 : |r0| < 2 ^ ρ) {qs rs : Fin (ν + g) → Fin (ν + g) → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ)
    (hY : ∀ i j, |multKey p qs rs i j| ≤ x0) {c₁ c₂ Q₁ Q₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2}
    (hc₁ : c₁ = Q₁ * p + r₁ + halfP p * (m₁.val : ℤ)) (hc₂ : c₂ = Q₂ * p + r₂ + halfP p * (m₂.val : ℤ))
    (hγ₁ : |2 ^ ν * trunc (2 ^ ν) c₁| < 2 ^ (ν + g)) (hγ₂ : |2 ^ ν * trunc (2 ^ ν) c₂| < 2 ^ (ν + g))
    (hr₁ : 2 * |r₁| + 2 ^ ν + 1 < p) (hr₂ : 2 * |r₂| + 2 ^ ν + 1 < p) :
    ∃ r : ℤ, IsEncOf p (mult x0 (shiftKey (multKey p qs rs)) (trunc (2 ^ ν) c₁) (trunc (2 ^ ν) c₂))
        r (m₁ * m₂) ∧
      (|r| : ℚ) < (((ν + g : ℕ) : ℚ) - η + 6) * (|(r₁ : ℚ)| + |(r₂ : ℚ)| + 2 ^ ν) +
        (ν + g : ℕ) ^ 2 * 2 ^ (ρ + 1) := by
  have hN : 0 < 2 ^ ν := by positivity
  set d₁ := ((2 ^ ν : ℕ) : ℤ) * trunc (2 ^ ν) c₁ - c₁
  set d₂ := ((2 ^ ν : ℕ) : ℤ) * trunc (2 ^ ν) c₂ - c₂
  have hd₁ : 2 * |d₁| ≤ ((2 ^ ν : ℕ) : ℤ) := trunc_err hN c₁
  have hd₂ : 2 * |d₂| ≤ ((2 ^ ν : ℕ) : ℤ) := trunc_err hN c₂
  push_cast at hd₁ hd₂
  have e₁ : 2 ^ ν * trunc (2 ^ ν) c₁ = Q₁ * p + (r₁ + d₁) + halfP p * (m₁.val : ℤ) := by
    simp only [d₁]; push_cast; linear_combination hc₁
  have e₂ : 2 ^ ν * trunc (2 ^ ν) c₂ = Q₂ * p + (r₂ + d₂) + halfP p * (m₂.val : ℤ) := by
    simp only [d₂]; push_cast; linear_combination hc₂
  have hr₁' : 2 * |r₁ + d₁| + 1 < p := by have := abs_add_le r₁ d₁; linarith
  have hr₂' : 2 * |r₂ + d₂| + 1 < p := by have := abs_add_le r₂ d₂; linarith
  rw [mult_shift]
  obtain ⟨r, hr, hrb⟩ := lemma_9 hη hηγ hγ hp hx0 h0 hr0 hrs hY e₁ e₂ hγ₁ hγ₂ hr₁' hr₂'
  refine ⟨r, hr, lt_of_lt_of_le hrb ?_⟩
  have hA : (0 : ℚ) ≤ ((ν + g : ℕ) : ℚ) - η + 6 := by
    have : (η : ℚ) ≤ (ν + g : ℕ) + 2 := by exact_mod_cast hηγ
    linarith
  have h1 : |((r₁ + d₁ : ℤ) : ℚ)| + |((r₂ + d₂ : ℤ) : ℚ)| ≤ |(r₁ : ℚ)| + |(r₂ : ℚ)| + 2 ^ ν := by
    have a1 := abs_add_le r₁ d₁; have a2 := abs_add_le r₂ d₂
    have : |r₁ + d₁| + |r₂ + d₂| ≤ |r₁| + |r₂| + 2 ^ ν := by linarith
    have : ((|r₁ + d₁| + |r₂ + d₂| : ℤ) : ℚ) ≤ ((|r₁| + |r₂| + 2 ^ ν : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at this ⊢; exact this
  have := mul_le_mul_of_nonneg_left h1 hA
  push_cast at this ⊢
  linarith

/-- `bd_γ(1) = (1, 0, …, 0)`. -/
lemma bd_one {g : ℕ} (i : Fin g) : bd g 1 i = if (i : ℕ) = 0 then 1 else 0 := by
  unfold bd Decomp.digitNat
  simp only [zero_le_one, ite_true, Int.toNat_one]
  split_ifs with h
  · simp [h]
  · have : 1 / 2 ^ (i : ℕ) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow h)
    simp [this]

/-- **The paper's item 4 (reduction modulo `x̂_0`) is false**: with `p = 65521` (an `η = 16`-bit
prime), `ρ = 1`, `ν = 4`, `γ̂ = 20`, `x_0 = 203p`, `q*_{i,j} = 77`, `r*_{i,j} = 0` (so
`|y_{i,j}| ≤ x_0`) and `c_1 = c_2 = 16` (encryptions of `0` with noise `16`):
`ĉ_i = 1`, `x̂_0 = 831298`, `ĉ_mult = [y_{4,4}]_{x̂_0} = [77p]_{x̂_0} = 57329 ≡ −8192 (mod p)`,
whereas the claimed bound is `(γ̂ − η + 6)(|r_1| + |r_2|) + γ̂²·2^{ρ+1} = 1920`. -/
theorem paper_trunc_mult_false :
    ¬ ∀ (p η ρ ν g : ℕ) (x0 q0 r0 : ℤ) (qs rs : Fin (ν + g) → Fin (ν + g) → ℤ)
      (c₁ c₂ Q₁ Q₂ r₁ r₂ : ℤ) (m₁ m₂ : ZMod 2), Nat.Prime p → 2 ^ (η - 1) ≤ p → p < 2 ^ η →
      x0 = q0 * p + r0 → |r0| < 2 ^ ρ → (∀ i j, |rs i j| < 2 ^ ρ) →
      (∀ i j, |multKey p qs rs i j| ≤ x0) →
      c₁ = Q₁ * p + r₁ + halfP p * (m₁.val : ℤ) → c₂ = Q₂ * p + r₂ + halfP p * (m₂.val : ℤ) →
      |c₁| < 2 ^ (ν + g) → |c₂| < 2 ^ (ν + g) → 2 * |r₁| + 1 < p → 2 * |r₂| + 1 < p →
      ∃ q r : ℤ, mult (trunc (2 ^ ν) x0) (shiftKey (multKey p qs rs)) (trunc (2 ^ ν) c₁)
          (trunc (2 ^ ν) c₂) = q * p + r + halfP p * ((m₁ * m₂).val : ℤ) ∧
        (|r| : ℚ) < ((g : ℚ) - η + 6) * (|(r₁ : ℚ)| + |(r₂ : ℚ)|) + g ^ 2 * 2 ^ (ρ + 1) := by
  intro h
  -- `|y_{i,j}| ≤ x_0`
  have hu : ∀ i : ℕ, |u 65521 i| ≤ 1 := fun i => by
    have := abs_cmod_le (by norm_num : (0 : ℚ) < 2) ((2 : ℚ) ^ (i + 1) / (65521 : ℕ))
    unfold u; linarith
  have hY : ∀ i j : Fin (4 + 20),
      |multKey 65521 (fun _ _ => 77) (fun _ _ => 0) i j| ≤ 203 * (65521 : ℕ) + 0 := by
    intro i j
    unfold multKey
    have h1 : |((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j)| ≤ 65521 / 2 := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (hu i) (hu j) (abs_nonneg _) (by norm_num)
      norm_num at this ⊢; nlinarith [abs_nonneg (u 65521 i), abs_nonneg (u 65521 j)]
    have h2 := abs_sub_round (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j))
    have h3 : |(round (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j)) : ℚ)| ≤ 32761 := by
      have := abs_sub_abs_le_abs_sub
        (round (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j)) : ℚ)
        (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j))
      rw [abs_sub_comm] at this; linarith
    have h4 : |round (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j))| ≤ 32761 := by
      exact_mod_cast h3
    calc _ ≤ |77 * ((65521 : ℕ) : ℤ) + 0| + |round (((65521 : ℕ) : ℚ) / 2 * (u 65521 i * u 65521 j))| :=
          abs_add_le _ _
      _ ≤ _ := by norm_num at h4 ⊢; linarith
  obtain ⟨q, r, hq, hr⟩ := h 65521 16 1 4 20 (203 * (65521 : ℕ) + 0) 203 0 (fun _ _ => 77)
    (fun _ _ => 0) 16 16 0 0 16 16 0 0 (by norm_num) (by norm_num) (by norm_num) rfl
    (by norm_num) (fun _ _ => by norm_num) hY (by simp [halfP]) (by simp [halfP]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  -- evaluate
  have ht16 : trunc (2 ^ 4) 16 = 1 := by rw [trunc, round_eq, Int.floor_eq_iff]; norm_num
  have htx : trunc (2 ^ 4) (203 * ((65521 : ℕ) : ℤ) + 0) = 831298 := by
    rw [trunc, round_eq, Int.floor_eq_iff]; norm_num
  have hu4 : u 65521 4 = 32 / 65521 := by
    unfold u; rw [cmod_eq_self] <;> norm_num
  have hy44 : multKey (γ := 4 + 20) 65521 (fun _ _ => 77) (fun _ _ => 0) (Fin.natAdd 4 (0 : Fin 20))
      (Fin.natAdd 4 (0 : Fin 20)) = 77 * 65521 := by
    unfold multKey
    simp only [Fin.val_natAdd, Fin.val_zero, add_zero, hu4]
    have : round (((65521 : ℕ) : ℚ) / 2 * (32 / 65521 * (32 / 65521))) = 0 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    rw [this]; norm_num
  have hsum : ∑ i : Fin 20, ∑ j : Fin 20, bd 20 1 i * bd 20 1 j *
      shiftKey (ν := 4) (g := 20) (multKey (γ := 4 + 20) 65521 (fun _ _ => 77) (fun _ _ => 0)) i j
        = 77 * 65521 := by
    rw [Finset.sum_eq_single (0 : Fin 20), Finset.sum_eq_single (0 : Fin 20)]
    · simp only [bd_one, Fin.val_zero, ite_true, one_mul, shiftKey, hy44]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [bd_one j, hj']
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [bd_one i, hi']
    · simp
  rw [ht16, htx] at hq
  unfold mult at hq
  rw [hsum] at hq
  obtain ⟨k, hk, hk1, hk2⟩ := centered_x0 (by norm_num : (0 : ℤ) < 831298) (77 * 65521)
  rw [hk] at hq hk1 hk2
  have hm : ((0 * 0 : ZMod 2).val : ℤ) = 0 := by decide
  rw [hm, mul_zero, add_zero] at hq
  have hr' : |r| < 1920 := by
    have : (|r| : ℚ) < 1920 := by norm_num at hr; linarith
    exact_mod_cast this
  rw [abs_lt] at hr'
  omega

end FheSchemes.CS15
