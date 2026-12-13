/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Correctness

/-!
# Decryption with an approximation of `2/p` ([CS15, §4.3])

"We take an approximation `z` to `2/p` such that `|z − 2/p| < 2^{−(γ+η)}`. Write
`z = Σ_{i=0}^{γ+η} z_{−i} 2^{−i}` ... As `c ∈ [0, 2^γ − 2]`, we have `|cz − 2c/p| < 2^{−η}`.
Therefore, we have `[⌊cz⌉]_2 = m` when `c = pq + r + ⌊p/2⌉m` and `|r| < p/4 − 1/2`."

* `round_mul_approx`: the corrected statement. The error `|cz − 2c/p| < 2^{−η}` must be
  absorbed too, so the condition is `(2|r| + 1)/p + 2^{−η} ≤ 1/2` (for `p ≤ 2^η` it suffices
  that `|r| ≤ p/4 − 1`).
* `paper_round_mul_approx_false`: the paper's condition `|r| < p/4 − 1/2` does not suffice:
  `η = 3`, `γ = 5`, `p = 7` (an `η`-bit prime), `z = 37/128` (`γ + η` fractional bits,
  `|z − 2/7| = 3/896 < 2^{−8}`), `c = 26 = 3·7 + 1 + 4·1 ∈ [0, 2^5 − 2]` (`r = 1 < 7/4 − 1/2`,
  `m = 1`), but `cz = 7.515625` rounds to `8`, which is even.
* `round_natAbs_mul_approx`: the version for `|c|` (ciphertexts `[·]_{x_0}` are centered, so
  they may be negative; the decryption circuit works on the bits of `|c|`): `|c|` encrypts `m`
  with noise of size `≤ |r| + 1`.
-/

namespace FheSchemes.CS15

/-- **[CS15, §4.3], corrected**: if `|z − 2/p| < 2^{−(γ+η)}`, `|c| < 2^γ`, `c = Qp + r + ⌊p/2⌉m`
and `(2|r| + 1)/p + 2^{−η} ≤ 1/2`, then `[⌊cz⌉]_2 = m`. -/
theorem round_mul_approx {γ η p : ℕ} (hp : 0 < p) {z : ℚ}
    (hz : |z - 2 / p| < 1 / 2 ^ (γ + η)) {c Q r : ℤ} {m : ZMod 2}
    (hc : c = Q * p + r + halfP p * (m.val : ℤ)) (hcγ : |c| < 2 ^ γ)
    (hr : (2 * |(r : ℚ)| + 1) / p + 1 / 2 ^ η ≤ 1 / 2) :
    ((round ((c : ℚ) * z) : ℤ) : ZMod 2) = m := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  set e := z - 2 / p
  have hcγ' : |(c : ℚ)| < 2 ^ γ := by exact_mod_cast hcγ
  have he : |(c : ℚ) * e| < 1 / 2 ^ η := by
    rw [abs_mul]
    calc |(c : ℚ)| * |e| ≤ 2 ^ γ * |e| := mul_le_mul_of_nonneg_right hcγ'.le (abs_nonneg _)
      _ < 2 ^ γ * (1 / 2 ^ (γ + η)) := mul_lt_mul_of_pos_left hz (by positivity)
      _ = 1 / 2 ^ η := by rw [pow_add]; field_simp
  have hb := two_mul_halfP p
  set b : ℤ := (p : ℤ) % 2
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by have := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 2); omega
  set mv : ℤ := (m.val : ℤ)
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by
    have := ZMod.val_lt m; simp only [mv]; omega
  -- `cz = 2Q + m + (2r + b m)/p + c e`
  have hcz : (c : ℚ) * z = (2 * Q + mv : ℤ) + ((2 * r + b * mv : ℤ) : ℚ) / p + c * e := by
    have hb' : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
    have hz' : z = 2 / p + e := by simp only [e]; ring
    rw [hz', hc]; push_cast
    field_simp
    linear_combination (↑mv : ℚ) * hb'
  have hδ : |((2 * r + b * mv : ℤ) : ℚ) / p| ≤ (2 * |(r : ℚ)| + 1) / p := by
    rw [abs_div, abs_of_pos hpq]
    apply div_le_div_of_nonneg_right _ hpq.le
    have : |((b * mv : ℤ) : ℚ)| ≤ 1 := by
      have : |b * mv| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      exact_mod_cast this
    push_cast at this ⊢
    calc |2 * (r : ℚ) + b * mv| ≤ |2 * (r : ℚ)| + |(b : ℚ) * mv| := abs_add_le _ _
      _ ≤ 2 * |(r : ℚ)| + 1 := by rw [abs_mul, abs_two]; linarith
  have hround : round ((c : ℚ) * z) = 2 * Q + mv := by
    rw [round_eq, Int.floor_eq_iff, hcz]
    rw [abs_le] at hδ; rw [abs_lt] at he
    push_cast at hδ ⊢
    constructor <;> linarith
  rw [hround]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]
  exact ZMod.natCast_zmod_val m

/-- **The paper's condition does not suffice** ([CS15, §4.3]): with `η = 3`, `γ = 5`, the
`η`-bit prime `p = 7`, the `(γ + η)`-bit approximation `z = 37/128` of `2/7`, and
`c = 26 = 3·7 + 1 + ⌊7/2⌉·1 ∈ [0, 2^γ − 2]` with `|r| = 1 < p/4 − 1/2`, we get
`[⌊cz⌉]_2 = 0 ≠ 1 = m`. -/
theorem paper_round_mul_approx_false :
    ¬ ∀ (γ η p : ℕ) (z : ℚ) (c Q r : ℤ) (m : ZMod 2), Nat.Prime p → 2 ^ (η - 1) ≤ p →
      p < 2 ^ η → |z - 2 / p| < 1 / 2 ^ (γ + η) → (2 ^ (γ + η) * z).den = 1 →
      0 ≤ c → c ≤ 2 ^ γ - 2 → c = Q * p + r + halfP p * (m.val : ℤ) →
      (|r| : ℚ) < p / 4 - 1 / 2 → ((round ((c : ℚ) * z) : ℤ) : ZMod 2) = m := by
  intro h
  have hz : |(37 / 128 : ℚ) - 2 / (7 : ℕ)| < 1 / 2 ^ (5 + 3) := by
    rw [abs_lt]; constructor <;> norm_num
  have hhalf : halfP 7 = 4 := by rw [halfP_eq]; norm_num
  have := h 5 3 7 (37 / 128) 26 3 1 1 (by norm_num) (by norm_num) (by norm_num) hz
    (by norm_num) (by norm_num) (by norm_num) (by rw [hhalf]; decide) (by norm_num)
  have hr : round ((26 : ℤ) * (37 / 128 : ℚ)) = 8 := by
    rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [hr] at this
  exact absurd this (by decide)

/-- **The negated ciphertext**: if `c = Qp + r + ⌊p/2⌉m` then
`−c = (−Q − m)p + (−r − (p mod 2)m) + ⌊p/2⌉m`, so `|c|` encrypts `m` with noise
`≤ |r| + 1`. -/
lemma isEncOf_neg {p : ℕ} {c r : ℤ} {m : ZMod 2} (h : IsEncOf p c r m) :
    ∃ r', IsEncOf p (-c) r' m ∧ |r'| ≤ |r| + 1 := by
  obtain ⟨Q, hQ⟩ := h
  have hb := two_mul_halfP p
  have hb0 : 0 ≤ (p : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
  have hb1 : (p : ℤ) % 2 ≤ 1 := by
    have := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 2); omega
  have hm1 : (m.val : ℤ) ≤ 1 := by have := ZMod.val_lt m; omega
  have hm0 : (0 : ℤ) ≤ m.val := by positivity
  refine ⟨-r - (p : ℤ) % 2 * m.val, ⟨-Q - m.val, ?_⟩, ?_⟩
  · rw [hQ]; linear_combination (-(m.val : ℤ)) * hb
  · have : |(p : ℤ) % 2 * m.val| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    calc |-r - (p : ℤ) % 2 * m.val| ≤ |-r| + |(p : ℤ) % 2 * m.val| := abs_sub _ _
      _ ≤ |r| + 1 := by rw [abs_neg]; linarith

/-- **[CS15, §4.3], corrected, for `|c|`**: if `|z − 2/p| < 2^{−(γ+η)}`, `c` encrypts `m` with
noise `r`, `|c| < 2^γ` and `(2|r| + 3)/p + 2^{−η} ≤ 1/2`, then `[⌊|c| z⌉]_2 = m`. -/
theorem round_natAbs_mul_approx {γ η p : ℕ} (hp : 0 < p) {z : ℚ}
    (hz : |z - 2 / p| < 1 / 2 ^ (γ + η)) {c r : ℤ} {m : ZMod 2} (hc : IsEncOf p c r m)
    (hcγ : |c| < 2 ^ γ) (hr : (2 * |(r : ℚ)| + 3) / p + 1 / 2 ^ η ≤ 1 / 2) :
    ((round (((c.natAbs : ℤ) : ℚ) * z) : ℤ) : ZMod 2) = m := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  rcases le_or_gt 0 c with h0 | h0
  · obtain ⟨Q, hQ⟩ := hc
    rw [Int.natAbs_of_nonneg h0]
    exact round_mul_approx hp hz hQ hcγ (le_trans (by gcongr; linarith) hr)
  · obtain ⟨r', ⟨Q, hQ⟩, hr'⟩ := isEncOf_neg hc
    rw [Int.ofNat_natAbs_of_nonpos h0.le]
    refine round_mul_approx hp hz hQ (by rwa [abs_neg]) (le_trans ?_ hr)
    have : (|r'| : ℚ) ≤ |r| + 1 := by exact_mod_cast hr'
    have h3 : (2 * |(r' : ℚ)| + 1) / p ≤ (2 * |(r : ℚ)| + 3) / p :=
      div_le_div_of_nonneg_right (by push_cast at this; linarith) hpq.le
    linarith
