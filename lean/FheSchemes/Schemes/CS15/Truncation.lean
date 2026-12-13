/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Correctness

/-!
# Truncation of ciphertexts ([CS15, §5])

"Let `N = 2^ν` for a positive integer `ν < γ`. Given a ciphertext `c`, define `ĉ = ⌊c/N⌉` so
that `|Nĉ − c| ≤ N/2`. In the following, the quantity `ĉ` can play a similar role to that of
the corresponding ciphertext `c` in each component of SHE, for appropriate `ν`."

* `trunc N c = ⌊c/N⌉`, `trunc_err` (`|Nĉ − c| ≤ N/2`), `truncPk` (`x̂_i = ⌊x_i/N⌉`).
* **Item 1** (`trunc_enc_noise`): `ĉ := [Σ_{i∈S} x̂_i + ⌊x̂_1/2⌉m]_{x̂_0}` (AHE.Enc with the
  truncated key) satisfies `Nĉ = r + ⌊p/2⌉m mod p` with `|r| ≤ (2^{ρ+1} + N)(τ + 1)`. As in
  Lemma 4 the reduction multiple can be `τ + 1` (then `x̂_1 = x̂_0`, and the noise is small).
* **Item 2** (`trunc_dec`, corrected): `[⌊2ĉ/(p/N)⌉]_2 = m` when `2(2|r| + N + 1) < p`, i.e.
  `|r| < p/4 − (N + 1)/2`. The paper's `|r| < (p − N)/4 − 1/2` is not enough
  (`paper_trunc_dec_false`: `p = 101`, `N = 16`, `c = 424 = 4·101 + 20`, `r = 20 < 20.75`,
  `m = 0`, but `ĉ = 27` and `⌊2·27·16/101⌉ = 9` is odd): rounding `c/N` moves `2c/p` by up to
  `N/p`, not `N/(2p)`.
* **Item 3** (`trunc_add_noise`): `N[ĉ_1 + ĉ_2]_{x̂_0} = r + ⌊p/2⌉[m_1 + m_2]_2 mod p` with
  `|r| ≤ |r_1| + |r_2| + 2^ρ + 3N/2`.
* **Item 5** (`trunc_boot`): for `z` with `|z − 2/p| < 2^{−(γ+η−ρ)}`, `|Nĉz − 2c/p| <
  (2^{ρ+1} + N)/p` (for `p ≤ 2^η`, `N ≤ 2^γ`, `|c| < 2^γ`), so `[⌊Nĉz⌉]_2 = m` when
  `(2|r| + 1 + 2^{ρ+1} + N)/p ≤ 1/2` (the paper: `|r| < p/4 − 2^ρ − (N + 1)/2`).
* Item 4 (multiplication) is in `Schemes/CS15/TruncationMult`.
-/

namespace FheSchemes.CS15

/-- **Definition** (truncation `ĉ = ⌊c/N⌉`, [CS15, §5]). -/
def trunc (N : ℕ) (c : ℤ) : ℤ := round ((c : ℚ) / N)

/-- `|Nĉ − c| ≤ N/2`. -/
lemma trunc_err {N : ℕ} (hN : 0 < N) (c : ℤ) : 2 * |N * trunc N c - c| ≤ N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have h := abs_sub_round ((c : ℚ) / N)
  have e : ((N * trunc N c - c : ℤ) : ℚ) = -(N * ((c : ℚ) / N - round ((c : ℚ) / N))) := by
    unfold trunc; push_cast; field_simp; ring
  have h2 : |((N * trunc N c - c : ℤ) : ℚ)| ≤ (N : ℚ) / 2 := by
    rw [e, abs_neg, abs_mul, abs_of_pos hNq]; nlinarith
  rw [← Int.cast_abs] at h2
  generalize |(N : ℤ) * trunc N c - c| = w at h2 ⊢
  have : ((2 * w : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

lemma trunc_mono {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : a ≤ b) : trunc N a ≤ trunc N b := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hab : (a : ℚ) ≤ b := by exact_mod_cast h
  have : (a : ℚ) / N ≤ (b : ℚ) / N := div_le_div_of_nonneg_right hab hNq.le
  simp only [trunc, round_eq]
  exact Int.floor_mono (by linarith)

/-- **Definition** (the truncated public key `x̂_i = ⌊x_i/N⌉`). -/
def truncPk {τ : ℕ} (N : ℕ) (pk : PublicKey τ) : PublicKey τ :=
  ⟨trunc N pk.x0, fun i => trunc N (pk.x i)⟩

/-- A centered representative modulo `p`: every integer is `Qp + r` with `2|r| ≤ p`. -/
lemma exists_centered_rem {p : ℕ} (hp : 0 < p) (t : ℤ) : ∃ Q r : ℤ, t = Q * p + r ∧ 2 * |r| ≤ p := by
  have hp2 : (0 : ℤ) < 2 * p := by positivity
  have h := Int.mul_ediv_add_emod (2 * t + p) (2 * p)
  have h0 := Int.emod_nonneg (2 * t + p) hp2.ne'
  have h1 := Int.emod_lt_of_pos (2 * t + p) hp2
  set Q := (2 * t + p) / (2 * p)
  set R := (2 * t + p) % (2 * p)
  refine ⟨Q, t - Q * p, by ring, ?_⟩
  have : 2 * (t - Q * p) = R - p := by linarith
  rcases abs_cases (t - Q * p) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith

/-- Adding two encryptions: the noises add, plus a carry `e ∈ {0, 1}` (`2⌊p/2⌉ = p + (p mod 2)`
when both messages are `1`). -/
lemma isEncOf_add {p : ℕ} {c₁ c₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2} (h₁ : IsEncOf p c₁ r₁ m₁)
    (h₂ : IsEncOf p c₂ r₂ m₂) : ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ IsEncOf p (c₁ + c₂) (r₁ + r₂ + e) (m₁ + m₂) := by
  obtain ⟨Q₁, hQ₁⟩ := h₁
  obtain ⟨Q₂, hQ₂⟩ := h₂
  have hb := two_mul_halfP p
  have hb0 : 0 ≤ (p : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
  have hb1 : (p : ℤ) % 2 ≤ 1 := by
    have := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 2); omega
  rcases zmod2_cases m₁ with rfl | rfl <;> rcases zmod2_cases m₂ with rfl | rfl
  all_goals simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero] at hQ₁ hQ₂
  · refine ⟨0, le_rfl, by norm_num, Q₁ + Q₂, ?_⟩
    simp only [zero_add, add_zero, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero]
    rw [hQ₁, hQ₂]; ring
  · refine ⟨0, le_rfl, by norm_num, Q₁ + Q₂, ?_⟩
    simp only [zero_add, add_zero, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero]
    rw [hQ₁, hQ₂]; ring
  · refine ⟨0, le_rfl, by norm_num, Q₁ + Q₂, ?_⟩
    simp only [zero_add, add_zero, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero]
    rw [hQ₁, hQ₂]; ring
  · refine ⟨(p : ℤ) % 2, hb0, hb1, Q₁ + Q₂ + 1, ?_⟩
    have : (1 : ZMod 2) + 1 = 0 := rfl
    rw [this]; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    rw [hQ₁, hQ₂]; linear_combination hb

/-- **[CS15, §5, item 2], corrected** (decryption of a truncated ciphertext):
`[⌊2ĉ/(p/N)⌉]_2 = m` when `c = r + ⌊p/2⌉m mod p` and `2(2|r| + N + 1) < p`
(i.e. `|r| < p/4 − (N + 1)/2`). -/
theorem trunc_dec {p N : ℕ} (hp : 0 < p) (hN : 0 < N) {c r : ℤ} {m : ZMod 2} (hc : IsEncOf p c r m)
    (hr : 2 * (2 * |r| + N + 1) < p) :
    ((round (2 * (trunc N c : ℚ) / ((p : ℚ) / N)) : ℤ) : ZMod 2) = m := by
  have hNq : (N : ℚ) ≠ 0 := by positivity
  have hpq : (p : ℚ) ≠ 0 := by positivity
  have e : 2 * (trunc N c : ℚ) / ((p : ℚ) / N) = 2 * ((N * trunc N c : ℤ) : ℚ) / p := by
    push_cast; field_simp
  rw [e]
  obtain ⟨Q, hQ⟩ := hc
  have hd := trunc_err hN c
  have h' : IsEncOf p (N * trunc N c) (r + (N * trunc N c - c)) m := ⟨Q, by linear_combination hQ⟩
  have := dec_correct hp h' (by
    have h3 : 2 * |r + (N * trunc N c - c)| ≤ 2 * |r| + N := by
      have := abs_add_le r (N * trunc N c - c); linarith
    have h4 : (4 * |r + (N * trunc N c - c)| + 2 : ℤ) < p := by linarith
    have h5 : ((4 * |r + (N * trunc N c - c)| + 2 : ℤ) : ℚ) < p := by exact_mod_cast h4
    push_cast at h5 ⊢
    linarith)
  exact this

/-- **The paper's condition in item 2 does not suffice** ([CS15, §5, item 2]: "`[⌊2ĉ/(p/N)⌉]_2
= m` if `|r| < (p − N)/4 − 1/2`"): `p = 101`, `N = 2^4`, `c = 424 = 4·101 + 20` (`r = 20 <
20.75`, `m = 0`), `ĉ = ⌊26.5⌉ = 27` and `⌊2·27/(101/16)⌉ = ⌊8.55…⌉ = 9`. -/
theorem paper_trunc_dec_false :
    ¬ ∀ (p ν : ℕ) (c Q r : ℤ) (m : ZMod 2), Nat.Prime p → 0 < ν →
      c = Q * p + r + halfP p * (m.val : ℤ) → (|r| : ℚ) < (p - 2 ^ ν) / 4 - 1 / 2 →
      ((round (2 * (trunc (2 ^ ν) c : ℚ) / ((p : ℚ) / (2 ^ ν : ℕ))) : ℤ) : ZMod 2) = m := by
  intro h
  have := h 101 4 424 4 20 0 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have ht : trunc (2 ^ 4) 424 = 27 := by
    rw [trunc, round_eq, Int.floor_eq_iff]; norm_num
  rw [ht] at this
  have hr : round (2 * ((27 : ℤ) : ℚ) / ((101 : ℕ) / ((2 ^ 4 : ℕ) : ℚ))) = 9 := by
    rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [hr] at this
  exact absurd this (by decide)

/-- **[CS15, §5, item 3]** (addition of truncated ciphertexts): if `c_i = r_i + ⌊p/2⌉m_i mod p`
and `ĉ_i = ⌊c_i/N⌉ ∈ (−x̂_0/2, x̂_0/2]`, then `N[ĉ_1 + ĉ_2]_{x̂_0} = r + ⌊p/2⌉[m_1 + m_2]_2 mod p`
with `|r| ≤ |r_1| + |r_2| + 2^ρ + 3N/2`. -/
theorem trunc_add_noise {ρ p N : ℕ} (hN : 0 < N) {x0 q0 r0 : ℤ} (h0 : x0 = q0 * p + r0)
    (hr0 : |r0| < 2 ^ ρ) (hX0 : 0 < trunc N x0) {c₁ c₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2}
    (h₁ : IsEncOf p c₁ r₁ m₁) (h₂ : IsEncOf p c₂ r₂ m₂)
    (hc₁ : -trunc N x0 < 2 * trunc N c₁ ∧ 2 * trunc N c₁ ≤ trunc N x0)
    (hc₂ : -trunc N x0 < 2 * trunc N c₂ ∧ 2 * trunc N c₂ ≤ trunc N x0) :
    ∃ r, IsEncOf p (N * add (trunc N x0) (trunc N c₁) (trunc N c₂)) r (m₁ + m₂) ∧
      2 * |r| ≤ 2 * |r₁| + 2 * |r₂| + 2 ^ (ρ + 1) + 3 * N := by
  set X0 := trunc N x0
  obtain ⟨k, hk, hk1, hk2⟩ := centered_x0 hX0 (trunc N c₁ + trunc N c₂)
  have hkb : |k| ≤ 1 := by
    rw [abs_le]; constructor <;> by_contra hc <;> push Not at hc
    · have : k * X0 ≤ -2 * X0 := by nlinarith
      linarith
    · have : 2 * X0 ≤ k * X0 := by nlinarith
      linarith
  obtain ⟨e, he0, he1, Q, hQ⟩ := isEncOf_add h₁ h₂
  set d₁ := (N : ℤ) * trunc N c₁ - c₁
  set d₂ := (N : ℤ) * trunc N c₂ - c₂
  set d0 := (N : ℤ) * X0 - x0
  have hd₁ := trunc_err hN c₁
  have hd₂ := trunc_err hN c₂
  have hd0 := trunc_err hN x0
  refine ⟨r₁ + r₂ + e + d₁ + d₂ + k * (r0 + d0), ⟨Q + k * q0, ?_⟩, ?_⟩
  · have : add X0 (trunc N c₁) (trunc N c₂) = trunc N c₁ + trunc N c₂ + k * X0 := hk
    rw [this]
    have e1 : (N : ℤ) * (trunc N c₁ + trunc N c₂ + k * X0) =
        (c₁ + c₂) + d₁ + d₂ + k * (x0 + d0) := by simp only [d₁, d₂, d0]; ring
    rw [e1, hQ, h0]; ring
  · have hkr : 2 * |k * (r0 + d0)| ≤ 2 * (2 ^ ρ - 1) + N := by
      rw [abs_mul]
      have h2 : 2 * |r0 + d0| ≤ 2 * (2 ^ ρ - 1) + N := by
        have := abs_add_le r0 d0
        have : |r0| ≤ 2 ^ ρ - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
        linarith
      have : |k| * (2 * |r0 + d0|) ≤ 1 * (2 * (2 ^ ρ - 1) + N) :=
        mul_le_mul hkb h2 (by positivity) (by norm_num)
      linarith
    have htri : |r₁ + r₂ + e + d₁ + d₂ + k * (r0 + d0)| ≤
        |r₁| + |r₂| + |e| + |d₁| + |d₂| + |k * (r0 + d0)| := by
      refine (abs_add_le _ _).trans ?_; gcongr
      refine (abs_add_le _ _).trans ?_; gcongr
      refine (abs_add_le _ _).trans ?_; gcongr
      refine (abs_add_le _ _).trans ?_; gcongr
      exact abs_add_le _ _
    rw [abs_of_nonneg he0] at htri
    rw [pow_succ]
    linarith

/-- **[CS15, §5, item 5]** (bootstrapping a truncated ciphertext): for `z` with
`|z − 2/p| < 2^{−(γ+η−ρ)}`, `|c| < 2^γ`, `N ≤ 2^γ` and `p ≤ 2^η`,
`|Nĉz − 2c/p| < (2^{ρ+1} + N)/p`. -/
theorem trunc_boot_err {γ η ρ p N : ℕ} (hp : 0 < p) (hpη : p ≤ 2 ^ η) (hN : 0 < N)
    (hNγ : N ≤ 2 ^ γ) (hρ : ρ ≤ γ + η) {z : ℚ} (hz : |z - 2 / p| < 1 / 2 ^ (γ + η - ρ)) {c : ℤ}
    (hcγ : |c| < 2 ^ γ) :
    |N * (trunc N c : ℚ) * z - 2 * c / p| < (2 ^ (ρ + 1) + N) / p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  set E : ℚ := 1 / 2 ^ (γ + η - ρ)
  set e := z - 2 / p
  set d : ℚ := ((N * trunc N c - c : ℤ) : ℚ)
  have hd : 2 * |d| ≤ N := by
    have := trunc_err hN c
    have : ((2 * |N * trunc N c - c| : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at this; simpa [d] using this
  have hE : (2 : ℚ) ^ γ * E ≤ 2 ^ ρ / p := by
    have h1 : (2 : ℚ) ^ γ * E = 2 ^ ρ / 2 ^ η := by
      simp only [E]
      have : (2 : ℚ) ^ (γ + η - ρ) * 2 ^ ρ = 2 ^ γ * 2 ^ η := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      field_simp; linarith
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) hpq (by exact_mod_cast hpη)
  have hcq : |(c : ℚ)| < 2 ^ γ := by exact_mod_cast hcγ
  have hNq : (N : ℚ) ≤ 2 ^ γ := by exact_mod_cast hNγ
  have hE0 : 0 < E := by positivity
  have key : N * (trunc N c : ℚ) * z - 2 * c / p = d * (2 / p) + d * e + c * e := by
    simp only [d, e]; push_cast; ring
  rw [key]
  have h1 : |d * (2 / p)| ≤ N / p := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 / p)]
    have : |d| * (2 / p) ≤ (N / 2) * (2 / p) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |d| * (2 / p) ≤ (N / 2) * (2 / p) := this
      _ = N / p := by field_simp
  have h2 : |d * e| ≤ N / 2 * E := by
    rw [abs_mul]; exact mul_le_mul (by linarith) hz.le (abs_nonneg _) (by positivity)
  have h3 : |(c : ℚ) * e| < 2 ^ γ * E := by
    rw [abs_mul]
    calc |(c : ℚ)| * |e| ≤ |(c : ℚ)| * E := mul_le_mul_of_nonneg_left hz.le (abs_nonneg _)
      _ < 2 ^ γ * E := mul_lt_mul_of_pos_right hcq hE0
  have h4 : N / 2 * E ≤ 2 ^ γ / 2 * E := by gcongr
  have htri := abs_add_three (d * (2 / p)) (d * e) ((c : ℚ) * e)
  have : (2 : ℚ) ^ (ρ + 1) = 2 * 2 ^ ρ := by ring
  rw [this, add_div]
  have h5 : (2 : ℚ) ^ ρ / p ≥ 0 := by positivity
  have h6 : (2 : ℚ) ^ γ / 2 * E = (2 ^ γ * E) / 2 := by ring
  have h7 : 2 * (2 : ℚ) ^ ρ / p = 2 * (2 ^ ρ / p) := by ring
  rw [h7]
  linarith

/-- **[CS15, §5, item 5]**: `[⌊Nĉz⌉]_2 = m` when `c = Qp + r + ⌊p/2⌉m` and
`(2|r| + 1 + 2^{ρ+1} + N)/p ≤ 1/2` (the paper: `|r| < p/4 − 2^ρ − (N + 1)/2`). -/
theorem trunc_boot {γ η ρ p N : ℕ} (hp : 0 < p) (hpη : p ≤ 2 ^ η) (hN : 0 < N)
    (hNγ : N ≤ 2 ^ γ) (hρ : ρ ≤ γ + η) {z : ℚ} (hz : |z - 2 / p| < 1 / 2 ^ (γ + η - ρ)) {c Q r : ℤ}
    {m : ZMod 2} (hc : c = Q * p + r + halfP p * (m.val : ℤ)) (hcγ : |c| < 2 ^ γ)
    (hr : (2 * |(r : ℚ)| + 1 + 2 ^ (ρ + 1) + N) / p ≤ 1 / 2) :
    ((round (N * (trunc N c : ℚ) * z) : ℤ) : ZMod 2) = m := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have herr := trunc_boot_err hp hpη hN hNγ hρ hz hcγ
  have hb := two_mul_halfP p
  set b : ℤ := (p : ℤ) % 2
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by have := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 2); omega
  set mv : ℤ := (m.val : ℤ)
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by have := ZMod.val_lt m; simp only [mv]; omega
  set w := N * (trunc N c : ℚ) * z - 2 * c / p
  have h2c : 2 * (c : ℚ) / p = (2 * Q + mv : ℤ) + ((2 * r + b * mv : ℤ) : ℚ) / p := by
    have hb' : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
    rw [hc]; push_cast; field_simp
    linear_combination (↑mv : ℚ) * hb'
  have hδ : |((2 * r + b * mv : ℤ) : ℚ) / p| ≤ (2 * |(r : ℚ)| + 1) / p := by
    rw [abs_div, abs_of_pos hpq]
    apply div_le_div_of_nonneg_right _ hpq.le
    have : |b * mv| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have : |((b * mv : ℤ) : ℚ)| ≤ 1 := by exact_mod_cast this
    push_cast at this ⊢
    calc |2 * (r : ℚ) + b * mv| ≤ |2 * (r : ℚ)| + |(b : ℚ) * mv| := abs_add_le _ _
      _ ≤ 2 * |(r : ℚ)| + 1 := by rw [abs_mul, abs_two]; linarith
  have hround : round (N * (trunc N c : ℚ) * z) = 2 * Q + mv := by
    rw [round_eq, Int.floor_eq_iff, show N * (trunc N c : ℚ) * z = 2 * c / p + w by simp [w],
      h2c]
    rw [abs_le] at hδ; rw [abs_lt] at herr
    have : (2 * |(r : ℚ)| + 1 + 2 ^ (ρ + 1) + N) / p =
        (2 * |(r : ℚ)| + 1) / p + (2 ^ (ρ + 1) + N) / p := by ring
    push_cast at hδ ⊢
    constructor <;> linarith
  rw [hround]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  exact ZMod.natCast_zmod_val m

end FheSchemes.CS15
