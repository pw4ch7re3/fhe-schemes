/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Algorithms
import FheSchemes.Common.Rounding

/-!
# Correctness of AHE ([CS15, §3.2])

* `dec_correct` — **Lemma 6** (decryption noise).
* `add_noise` — **Lemma 5** (addition noise).
* `enc_noise` — **Lemma 4** (encryption noise).
* `theorem_2` — **Theorem 2** (correctness of sums of fresh ciphertexts).
-/

namespace FheSchemes.CS15

open scoped Classical

/-- `[x]_{x_0} = x + k·x_0` with `−x_0 < 2[x]_{x_0} ≤ x_0`. -/
lemma centered_x0 {x0 : ℤ} (hx0 : 0 < x0) (v : ℤ) :
    ∃ k : ℤ, centered ((v : ℤ) : ZMod x0.toNat) = v + k * x0 ∧
      -x0 < 2 * centered ((v : ℤ) : ZMod x0.toNat) ∧ 2 * centered ((v : ℤ) : ZMod x0.toNat) ≤ x0 := by
  haveI : NeZero x0.toNat := ⟨by omega⟩
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := x0.toNat) v
  have hc : ((x0.toNat : ℕ) : ℤ) = x0 := Int.toNat_of_nonneg hx0.le
  rw [hc] at hk
  have hm := centered_mul_two_mem_Ioc (q := x0.toNat) (v : ZMod x0.toNat)
  rw [hc] at hm
  exact ⟨k, hk, by linarith [hm.1], by linarith [hm.2]⟩

lemma val_le_one (m : ZMod 2) : m.val ≤ 1 := by fin_cases m <;> decide

lemma zmod2_cases (m : ZMod 2) : m = 0 ∨ m = 1 := by fin_cases m; exacts [Or.inl rfl, Or.inr rfl]

/-- **Lemma 6** (decryption noise, [CS15, §3.2]): "Let `p` be a positive integer and
`m ∈ {0, 1}`. Given an integer `c`, we have `AHE.Dec_p(c) = m` if `c = r + ⌊p/2⌉·m mod p` with
`|r| < p/4 − 1/2`." -/
theorem dec_correct {p : ℕ} (hp : 0 < p) {c r : ℤ} {m : ZMod 2} (h : IsEncOf p c r m)
    (hr : (|r| : ℚ) < p / 4 - 1 / 2) : dec p c = m := by
  obtain ⟨Q, rfl⟩ := h
  have hb := two_mul_halfP p
  have hb0 : 0 ≤ (p : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
  have hb1 : (p : ℤ) % 2 ≤ 1 := by omega
  set b := (p : ℤ) % 2
  set mv : ℤ := (m.val : ℤ)
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by simp only [mv]; exact_mod_cast val_le_one m
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have key : 2 * ((Q * p + r + halfP p * mv : ℤ) : ℚ) / p
      = ((2 * Q + mv : ℤ) : ℚ) + (2 * r + b * mv : ℤ) / p := by
    have : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
    field_simp
    push_cast
    linear_combination (mv : ℚ) * this
  unfold dec
  rw [key, round_intCast_add_of_abs_lt]
  · push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    simp [mv]
  · rw [abs_div, abs_of_pos hpq, div_lt_iff₀ hpq]
    have h1 : |((2 * r + b * mv : ℤ) : ℚ)| ≤ 2 * |(r : ℚ)| + 1 := by
      push_cast
      have : |(b : ℚ) * mv| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast hb0), abs_of_nonneg (by exact_mod_cast hmv0)]
        exact mul_le_one₀ (by exact_mod_cast hb1) (by exact_mod_cast hmv0) (by exact_mod_cast hmv1)
      calc _ ≤ |2 * (r : ℚ)| + |(b : ℚ) * mv| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul, abs_two]; linarith
    push_cast at hr h1 ⊢
    linarith

/-- **Lemma 5** (addition noise, [CS15, §3.2]): "If `c_add ← AHE.Add_{x_0}(c_1, c_2)` then
`c_add = r + ⌊p/2⌉·[m_1 + m_2]_2 mod p` for some `r` with `|r| ≤ |r_1 + r_2| + 2^ρ`." The inputs
are reduced ciphertexts (`c_i ∈ (−x_0/2, x_0/2]`, as output by Enc and Add); of the key only
`x_0 = q_0 p + r_0` with `|r_0| < 2^ρ` is used. -/
theorem add_noise {ρ p : ℕ} {x0 q0 r0 : ℤ} (hx0 : 0 < x0) (h0 : x0 = q0 * p + r0)
    (hr0 : |r0| < 2 ^ ρ) {c₁ c₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2} (h₁ : IsEncOf p c₁ r₁ m₁)
    (h₂ : IsEncOf p c₂ r₂ m₂) (hc₁ : -x0 < 2 * c₁ ∧ 2 * c₁ ≤ x0) (hc₂ : -x0 < 2 * c₂ ∧ 2 * c₂ ≤ x0) :
    ∃ r, IsEncOf p (add x0 c₁ c₂) r (m₁ + m₂) ∧ |r| ≤ |r₁ + r₂| + 2 ^ ρ := by
  obtain ⟨k, hk, hk1, hk2⟩ := centered_x0 hx0 (c₁ + c₂)
  obtain ⟨Q₁, hQ₁⟩ := h₁
  obtain ⟨Q₂, hQ₂⟩ := h₂
  have hkb : |k| ≤ 1 := by
    rw [abs_le]; constructor <;> by_contra hc <;> push Not at hc
    · have : k * x0 ≤ -2 * x0 := by nlinarith
      linarith
    · have : 2 * x0 ≤ k * x0 := by nlinarith
      linarith
  have hb := two_mul_halfP p
  set b := (p : ℤ) % 2 with hbdef
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by omega
  have hkr : |k * r0| ≤ 2 ^ ρ - 1 := by
    rw [abs_mul]
    have : |r0| ≤ 2 ^ ρ - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
    nlinarith [abs_nonneg r0, abs_nonneg k]
  -- case on the messages
  unfold add
  rw [hk]
  rcases zmod2_cases m₁ with rfl | rfl <;> rcases zmod2_cases m₂ with rfl | rfl
  all_goals
    simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero] at hQ₁ hQ₂
  · refine ⟨r₁ + r₂ + k * r0, ⟨Q₁ + Q₂ + k * q0, ?_⟩, ?_⟩
    · simp only [zero_add, add_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]; rw [hQ₁, hQ₂, h0]; ring
    · calc _ ≤ |r₁ + r₂| + |k * r0| := abs_add_le _ _
        _ ≤ _ := by linarith
  · refine ⟨r₁ + r₂ + k * r0, ⟨Q₁ + Q₂ + k * q0, ?_⟩, ?_⟩
    · simp only [zero_add, add_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]; rw [hQ₁, hQ₂, h0]; ring
    · calc _ ≤ |r₁ + r₂| + |k * r0| := abs_add_le _ _
        _ ≤ _ := by linarith
  · refine ⟨r₁ + r₂ + k * r0, ⟨Q₁ + Q₂ + k * q0, ?_⟩, ?_⟩
    · simp only [zero_add, add_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]; rw [hQ₁, hQ₂, h0]; ring
    · calc _ ≤ |r₁ + r₂| + |k * r0| := abs_add_le _ _
        _ ≤ _ := by linarith
  · refine ⟨r₁ + r₂ + k * r0 + b, ⟨Q₁ + Q₂ + k * q0 + 1, ?_⟩, ?_⟩
    · have : (1 : ZMod 2) + 1 = 0 := rfl
      rw [this]; simp only [zero_add, add_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]; rw [hQ₁, hQ₂, h0]; linear_combination hb
    · calc _ ≤ |r₁ + r₂ + k * r0| + |b| := abs_add_le _ _
        _ ≤ |r₁ + r₂| + |k * r0| + |b| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg hb0]; linarith

/-- Two near-multiples of `p` with the same value and small remainders have the same
remainder. -/
lemma rem_eq_of_eq {p : ℕ} {q q' r r' B : ℤ} (h : q * p + r = q' * p + r') (hr : |r| ≤ B - 1)
    (hr' : |r'| ≤ B - 1) (hp : 2 * (B - 1) < p) : r = r' := by
  have hpp : (0 : ℤ) < p := by
    have := abs_nonneg r; linarith
  have hqq : q = q' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (q + 1) * (p : ℤ) ≤ q' * p := mul_le_mul_of_nonneg_right (by omega) hpp.le
      rw [abs_le] at hr hr'; nlinarith
    · have : (q' + 1) * (p : ℤ) ≤ q * p := mul_le_mul_of_nonneg_right (by omega) hpp.le
      rw [abs_le] at hr hr'; nlinarith
  subst hqq; linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 4** (encryption noise, [CS15, §3.2]): "Let `(sk = p, pk = (x_0, …, x_τ)) ←
AHE.KeyGen(λ)` and `c ← AHE.Enc_pk(m)` for a message `m ∈ {0, 1}`. Then `c = r + ⌊p/2⌉·m mod p`
for some `r` with `|r| ≤ (2τ + 1/2)(2^ρ − 1) + 1/2`."

The paper's proof takes the reduction multiple `k` of `x_0` in `[0, τ]`; in fact `k` can be
`τ + 1` (when `S = {1, …, τ}`, `m = 1` and every `x_i` equals `x_0`), and then the noise is
`e − r_0` (the `r_i` cancel), still within the bound. We use `p ≥ (2τ + 1)·2^ρ`, which the
paper's correctness condition `η − ρ ≥ log(24τ + 6)` ([CS15, Theorem 2]) implies for an
`η`-bit `p`. -/
theorem enc_noise {τ : ℕ} [NeZero τ] {ρ p : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hp : (2 * τ + 1) * 2 ^ ρ ≤ p) (m : ZMod 2) (S : Finset (Fin τ)) :
    ∃ r, IsEncOf p (enc pk m S) r m ∧ (|r| : ℚ) ≤ (2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2 := by
  obtain ⟨q0, r0, h0, hr0⟩ := hk.near0
  obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
  choose q r hx hq hr using hk.near
  have hτ : (1 : ℤ) ≤ τ := by exact_mod_cast NeZero.one_le
  set B : ℤ := 2 ^ ρ with hBdef
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hpB : (2 * τ + 1) * B ≤ p := by rw [hBdef]; exact_mod_cast hp
  have hr0' : |r0| ≤ B - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
  have hr1' : |r1| ≤ B - 1 := by linarith [Int.lt_iff_add_one_le.mp hr1]
  have hr' : ∀ i, |r i| ≤ B - 1 := fun i => by linarith [Int.lt_iff_add_one_le.mp (hr i)]
  set x0 := pk.x0
  have hx1 : (p : ℤ) - (B - 1) ≤ pk.x 0 := by
    have ht0 : 0 ≤ t := by omega
    rw [h1, ht]; rw [abs_le] at hr1'; nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p)]
  have hx0 : 2 * τ * B + 1 ≤ x0 := by have := hk.le_x0 0; nlinarith
  have hx0pos : 0 < x0 := by nlinarith
  set mv : ℤ := (m.val : ℤ) with hmv
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by simp only [mv]; exact_mod_cast val_le_one m
  set h1v : ℤ := round ((pk.x1 : ℚ) / 2) with hh1v
  have hh1v' : h1v = (pk.x 0 + 1) / 2 := round_intCast_div_two _
  set v : ℤ := (∑ i ∈ S, pk.x i) + h1v * mv with hv
  obtain ⟨k, hk', hc1, hc2⟩ := centered_x0 hx0pos v
  set e : ℤ := ((p : ℤ) + r1 + 1) / 2 - ((p : ℤ) + 1) / 2 with he
  have he' : 2 * |e| ≤ |r1| + 1 := by
    rcases abs_cases r1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases e with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h, h'] <;> omega
  have hh : h1v = t * p + halfP p + e := by
    have hx1' : pk.x 0 = 2 * (t * p) + p + r1 := by rw [h1, ht]; ring
    rw [hh1v', halfP_eq, hx1', he]
    generalize t * (p : ℤ) = u
    omega
  set s : ℤ := (S.card : ℤ) with hs
  have hsτ : s ≤ τ := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; rw [hs]; exact_mod_cast this
  have hs0 : 0 ≤ s := by positivity
  -- the shifted sum `A = Σ_{i∈S} (x_i − x_0)`
  set A : ℤ := ∑ i ∈ S, (pk.x i - x0) with hA
  have hA0 : A ≤ 0 := Finset.sum_nonpos fun i _ => by linarith [hk.le_x0 i]
  have hAlo : -(s * (x0 + B - 1)) ≤ A := by
    have : ∀ i ∈ S, -(x0 + B - 1) ≤ pk.x i - x0 := fun i _ => by
      have := hr' i; rw [abs_le] at this; rw [hx i]; nlinarith [hq i]
    have := Finset.card_nsmul_le_sum S _ _ this
    simp only [nsmul_eq_mul] at this; rw [hs]; linarith
  have hvA : v = A + s * x0 + h1v * mv := by
    rw [hv, hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs]; ring
  have hx1pos : 0 ≤ pk.x 0 := by nlinarith
  have hh1v0 : 0 ≤ h1v := by rw [hh1v']; omega
  have hh1vx : 2 * h1v ≤ x0 + 1 := by rw [hh1v']; have := hk.le_x0 0; omega
  have hhm0 : 0 ≤ h1v * mv := mul_nonneg hh1v0 hmv0
  have hhm1 : 2 * (h1v * mv) ≤ x0 + 1 := by
    have := mul_le_mul_of_nonneg_left hmv1 hh1v0; linarith
  set j := k + s with hj
  have hc : centered ((v : ℤ) : ZMod x0.toNat) = A + h1v * mv + j * x0 := by rw [hk', hvA, hj]; ring
  rw [hc] at hc1 hc2
  have hjlo : -1 ≤ j := by
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_right (show j ≤ -2 by omega) hx0pos.le
    linarith only [this, hc1, hhm1, hA0, hx0pos]
  have hjhi : j ≤ s := by
    by_contra hlt; push Not at hlt
    have h1 := mul_le_mul_of_nonneg_right (show s + 1 ≤ j by omega) hx0pos.le
    have h2 : s * (B - 1) ≤ τ * B := mul_le_mul hsτ (by linarith) (by linarith) (by positivity)
    have h3 : s * (x0 + B - 1) = s * x0 + s * (B - 1) := by ring
    linarith only [h1, h2, h3, hc2, hAlo, hhm0, hx0]
  -- the noise
  have hrS : |∑ i ∈ S, r i| ≤ s * (B - 1) := by
    calc _ ≤ ∑ i ∈ S, |r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (B - 1) := Finset.sum_le_sum fun i _ => hr' i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hs]
  have hem : |e * mv| ≤ |e| := by
    rw [abs_mul, abs_of_nonneg hmv0]; exact mul_le_of_le_one_right (abs_nonneg e) hmv1
  refine ⟨∑ i ∈ S, r i + e * mv + k * r0, ⟨∑ i ∈ S, q i + t * mv + k * q0, ?_⟩, ?_⟩
  · unfold enc
    rw [show ((∑ i ∈ S, pk.x i) + round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ) = v from rfl, hk', hv,
      hh, Finset.sum_congr rfl fun i _ => hx i, Finset.sum_add_distrib, ← Finset.sum_mul]
    show _ = _ + _ + halfP p * mv
    rw [h0]; ring
  · have key : 2 * |∑ i ∈ S, r i + e * mv + k * r0| ≤ 4 * τ * (B - 1) + B := by
      rcases eq_or_lt_of_le hjlo with hj1 | hj0
      · -- `j = −1`: every `x_i` with `i ∈ S` equals `x_0`
        have hA' : A = 0 := by
          have : -1 < 2 * A := by nlinarith
          omega
        have hxi : ∀ i ∈ S, r i = r0 := by
          intro i hi
          have hz := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => by linarith [hk.le_x0 i]).mp hA' i hi
          refine rem_eq_of_eq (p := p) (B := B) (q := q i) (q' := q0) ?_ (hr' i) hr0' (by nlinarith)
          rw [← hx i, ← h0]; linarith
        rw [Finset.sum_congr rfl hxi, Finset.sum_const, nsmul_eq_mul, ← hs,
          show k = -1 - s by omega]
        have : s * r0 + e * mv + (-1 - s) * r0 = e * mv - r0 := by ring
        rw [this]
        calc 2 * |e * mv - r0| ≤ 2 * (|e * mv| + |r0|) := by gcongr; exact abs_sub _ _
          _ ≤ _ := by nlinarith
      · -- `j ≥ 0`, so `|k| ≤ |S|`
        have hk2 : |k| ≤ s := by rw [abs_le]; omega
        have hkr : |k * r0| ≤ s * (B - 1) := by
          rw [abs_mul]; exact mul_le_mul hk2 hr0' (abs_nonneg _) hs0
        calc 2 * |∑ i ∈ S, r i + e * mv + k * r0|
            ≤ 2 * (|∑ i ∈ S, r i| + |e * mv| + |k * r0|) := by
              gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
          _ ≤ _ := by nlinarith
    have hq : ((2 * |∑ i ∈ S, r i + e * mv + k * r0| : ℤ) : ℚ) ≤ ((4 * τ * (B - 1) + B : ℤ) : ℚ) := by
      exact_mod_cast key
    push_cast [hBdef] at hq
    push_cast
    linarith

/-- The value `[Σ_{i=1}^ℓ c_i]_{x_0}` of [CS15, Theorem 2]: `ℓ − 1` additions with a single
reduction (reducing after each addition is `add` iterated, covered by `add_noise`). -/
def sumReduce {ℓ : ℕ} (x0 : ℤ) (c : Fin ℓ → ℤ) : ℤ := centered ((∑ i, c i : ℤ) : ZMod x0.toNat)

/-- The noise of `[Σ c_i]_{x_0}` (the computation in the proof of [CS15, Theorem 2]): if
`c_i = r_i + ⌊p/2⌉m_i mod p` with `|r_i| ≤ R` and `c_i ∈ (−x_0/2, x_0/2]`, then
`[Σ c_i]_{x_0} = r + ⌊p/2⌉[Σ m_i]_2 mod p` with `|r| ≤ ℓR + (ℓ/2)(2^ρ − 1) + ℓ/2`: the reduction
multiple `k` satisfies `|k| ≤ ℓ/2`, and `⌊p/2⌉·2j ≡ (p mod 2)·j` with `2j = Σ m_i − [Σ m_i]_2`. -/
theorem sum_noise {ℓ ρ p : ℕ} {x0 q0 r0 : ℤ} (hx0 : 0 < x0) (h0 : x0 = q0 * p + r0)
    (hr0 : |r0| < 2 ^ ρ) {c r : Fin ℓ → ℤ} {m : Fin ℓ → ZMod 2} {R : ℚ}
    (hc : ∀ i, IsEncOf p (c i) (r i) (m i)) (hcr : ∀ i, -x0 < 2 * c i ∧ 2 * c i ≤ x0)
    (hR : ∀ i, (|r i| : ℚ) ≤ R) :
    ∃ r', IsEncOf p (sumReduce x0 c) r' (∑ i, m i) ∧
      (|r'| : ℚ) ≤ ℓ * R + (ℓ / 2) * (2 ^ ρ - 1) + ℓ / 2 := by
  choose Q hQ using hc
  obtain ⟨k, hk, hk1, hk2⟩ := centered_x0 hx0 (∑ i, c i)
  have hsum1 : -(ℓ * x0) < 2 * ∑ i, c i ∨ ℓ = 0 := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · exact Or.inr h
    · left
      haveI : NeZero ℓ := ⟨by omega⟩
      have : ∑ _i : Fin ℓ, -x0 < ∑ i, 2 * c i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (hcr i).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum] at this
      linarith
  have hsum2 : 2 * ∑ i, c i ≤ ℓ * x0 := by
    have : ∑ i, 2 * c i ≤ ∑ _i : Fin ℓ, x0 := Finset.sum_le_sum fun i _ => (hcr i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at this
    linarith
  have hkb : 2 * |k| ≤ ℓ := by
    rcases hsum1 with hs1 | hs1
    · rw [show 2 * |k| ≤ (ℓ : ℤ) ↔ -(ℓ : ℤ) ≤ 2 * k ∧ 2 * k ≤ ℓ by
        constructor
        · intro h; constructor <;> cases abs_cases k <;> linarith
        · intro h; cases abs_cases k <;> linarith]
      constructor <;> by_contra hc <;> push Not at hc
      · have := mul_le_mul_of_nonneg_right (show 2 * k ≤ -(ℓ : ℤ) - 1 by omega) hx0.le
        rw [hk] at hk1; nlinarith
      · have := mul_le_mul_of_nonneg_right (show (ℓ : ℤ) + 1 ≤ 2 * k by omega) hx0.le
        rw [hk] at hk2; nlinarith
    · subst hs1
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hk hk1 hk2
      rw [hk] at hk1 hk2
      have : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      simp [this]
  set M : ℕ := ∑ i, (m i).val with hM
  have hMval : (∑ i, m i).val = M % 2 := by
    have : (∑ i, m i) = ((M : ℕ) : ZMod 2) := by rw [hM]; push_cast; simp [ZMod.natCast_val]
    rw [this, ZMod.val_natCast]
  have hMle : M ≤ ℓ := by
    calc M ≤ ∑ _i : Fin ℓ, 1 := Finset.sum_le_sum fun i _ => val_le_one (m i)
      _ = ℓ := by simp
  set J : ℤ := (M : ℤ) / 2 with hJ
  have hMJ : (M : ℤ) = 2 * J + ((M % 2 : ℕ) : ℤ) := by push_cast; omega
  have hb := two_mul_halfP p
  set b := (p : ℤ) % 2 with hbdef
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by omega
  have hJ0 : 0 ≤ J := by omega
  have h2J : 2 * J ≤ ℓ := by omega
  refine ⟨∑ i, r i + k * r0 + b * J, ⟨∑ i, Q i + k * q0 + J, ?_⟩, ?_⟩
  · unfold sumReduce
    rw [hk, Finset.sum_congr rfl fun i _ => hQ i, hMval]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have : (∑ i, ((m i).val : ℤ)) = (M : ℤ) := by rw [hM]; push_cast; rfl
    rw [this, hMJ, h0]
    linear_combination J * hb
  · have hr0' : |r0| ≤ 2 ^ ρ - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
    have h1 : (|∑ i, r i| : ℚ) ≤ ℓ * R := by
      push_cast
      calc |∑ i, (r i : ℚ)| ≤ ∑ i, |(r i : ℚ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin ℓ, R := Finset.sum_le_sum fun i _ => by exact_mod_cast hR i
        _ = _ := by simp
    have h2 : 2 * |k * r0| ≤ ℓ * (2 ^ ρ - 1) := by
      rw [abs_mul]
      have := mul_le_mul hkb hr0' (abs_nonneg _) (by positivity)
      linarith
    have h3 : 2 * |b * J| ≤ ℓ := by
      rw [abs_mul, abs_of_nonneg hb0, abs_of_nonneg hJ0]; nlinarith
    have h2' : (2 * |k * r0| : ℚ) ≤ ℓ * (2 ^ ρ - 1) := by exact_mod_cast h2
    have h3' : (2 * |b * J| : ℚ) ≤ ℓ := by exact_mod_cast h3
    have := abs_add_le ((∑ i, r i + k * r0 : ℤ) : ℚ) ((b * J : ℤ) : ℚ)
    have := abs_add_le ((∑ i, r i : ℤ) : ℚ) ((k * r0 : ℤ) : ℚ)
    push_cast at *
    linarith

/-- **Theorem 2** (correctness, [CS15, §3.2]): "Let `ℓ ≥ 1`. Let `(sk = p, pk) ← AHE.KeyGen(λ)`
and `c_i ← AHE.Enc_pk(m_i)` for `i = 1, …, ℓ`. Let `c = [Σ c_i]_{x_0}`. Then
`AHE.Dec_p(c) = [Σ m_i]_2` when `ℓ ≤ 2^{η−ρ}/(6(4τ + 1))`."

`p` is an `η`-bit integer (`2^{η−1} ≤ p`). The paper's proof bounds the noise by
`(3ℓ/2)·R_0 + ℓ/2` with `R_0` the bound of Lemma 4; with `p` only `≥ 2^{η−1}` that bound does
not reach `p/4 − 1/2`. The sharper count `ℓ·R_0 + (ℓ/2)(2^ρ − 1) + ℓ/2` of `sum_noise` does, so
the statement holds as written. -/
theorem theorem_2 {τ : ℕ} [NeZero τ] {ρ η p ℓ : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hp : (2 : ℚ) ^ η ≤ 2 * p) (hℓ1 : 1 ≤ ℓ)
    (hℓ : (ℓ : ℚ) ≤ (2 : ℚ) ^ η / 2 ^ ρ / (6 * (4 * τ + 1)))
    (m : Fin ℓ → ZMod 2) (S : Fin ℓ → Finset (Fin τ)) :
    dec p (sumReduce pk.x0 fun i => enc pk (m i) (S i)) = ∑ i, m i := by
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
  have hℓ1' : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓ' : ℓ * (6 * (4 * τ + 1)) * (2 : ℚ) ^ ρ ≤ 2 ^ η := by
    rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)] at hℓ; linarith
  have hpBq : ((2 * τ + 1) * 2 ^ ρ : ℚ) ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hℓ1' (show 0 ≤ 6 * (4 * τ + 1) * (2 : ℚ) ^ ρ by positivity)]
  have hpB : (2 * τ + 1) * 2 ^ ρ ≤ p := by exact_mod_cast hpBq
  have hp3 : (3 * ℓ * (4 * τ + 1) * 2 ^ ρ : ℚ) ≤ p := by linarith
  obtain ⟨q0, r0, h0, hr0⟩ := hk.near0
  have hx0 : 0 < pk.x0 := by
    obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
    have := hk.le_x0 0
    have ht0 : 0 ≤ t := by omega
    have hpB' : (2 * τ + 1) * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast hpB
    rw [h1, ht] at this; rw [abs_lt] at hr1
    nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p), pow_pos (two_pos (α := ℤ)) ρ]
  have hfresh := fun i => enc_noise hk hpB (m i) (S i)
  choose r hr hrb using hfresh
  have hcr : ∀ i, -pk.x0 < 2 * enc pk (m i) (S i) ∧ 2 * enc pk (m i) (S i) ≤ pk.x0 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0
      ((∑ j ∈ S i, pk.x j) + round ((pk.x1 : ℚ) / 2) * ((m i).val : ℤ))
    exact ⟨h1, h2⟩
  obtain ⟨r', hr', hr'b⟩ := sum_noise hx0 h0 hr0 hr hcr hrb
  have hp0 : (0 : ℚ) < p := lt_of_lt_of_le (by positivity) hpBq
  refine dec_correct (by exact_mod_cast hp0) hr' ?_
  refine lt_of_le_of_lt hr'b ?_
  have hu : (1 : ℚ) ≤ ℓ * 2 ^ ρ := one_le_mul_of_one_le_of_one_le hℓ1' hB
  have hv : (1 : ℚ) ≤ ℓ * τ := one_le_mul_of_one_le_of_one_le hℓ1' hτ
  have hw : (ℓ * 2 ^ ρ : ℚ) ≤ ℓ * 2 ^ ρ * τ := le_mul_of_one_le_right (by positivity) hτ
  nlinarith

/-- [CS15, Theorem 2], last sentence: "a fresh ciphertext (i.e., with `ℓ = 1`) decrypts
correctly if `η − ρ ≥ log(24τ + 6)`". -/
theorem dec_enc {τ : ℕ} [NeZero τ] {ρ η p : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hp : (2 : ℚ) ^ η ≤ 2 * p) (hη : (24 * τ + 6 : ℚ) ≤ (2 : ℚ) ^ η / 2 ^ ρ)
    (m : ZMod 2) (S : Finset (Fin τ)) : dec p (enc pk m S) = m := by
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
  have hη' : (24 * τ + 6) * (2 : ℚ) ^ ρ ≤ 2 ^ η := by
    rw [le_div_iff₀ (by positivity)] at hη; linarith
  have hpBq : ((2 * τ + 1) * 2 ^ ρ : ℚ) ≤ p := by nlinarith
  have hpB : (2 * τ + 1) * 2 ^ ρ ≤ p := by exact_mod_cast hpBq
  obtain ⟨r, hr, hrb⟩ := enc_noise hk hpB m S
  have hp0 : (0 : ℚ) < p := lt_of_lt_of_le (by positivity) hpBq
  have hw : (0 : ℚ) ≤ τ * 2 ^ ρ := by positivity
  exact dec_correct (by exact_mod_cast hp0) hr (by nlinarith)

end FheSchemes.CS15
