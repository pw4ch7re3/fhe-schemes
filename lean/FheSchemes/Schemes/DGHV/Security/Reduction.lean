/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Defs
import FheSchemes.Common.Rounding

/-!
# The deterministic core of the reduction to approximate GCD ([DGHV10, §4.1, Thm 4.2])

Theorem 4.2 turns an attacker `A` with advantage `ε` into an approximate-GCD solver. Its proof
has a probabilistic part (Lemma 4.3, given as a proof sketch, majority votes, and the counting
argument of §4.1.1) and a deterministic part, which we formalize here:

* `qp`, `rp_eq_sub` — [DGHV10, §2]: `q_p(z) = ⌊z/p⌉`, `r_p(z) = z − q_p(z)·p`;
  `qp_mul_add`: `z = q·p + r` with `2|r| < p` gives `q_p(z) = q`.
* `qp_parity` — "since `p` is odd, we always have `[q_p(z)]_2 = [r_p(z)]_2 ⊕ parity(z)`".
* `learnLSB_bit` — Learn-LSB, line 5: if `A` predicts the bit `[r_p(z)]_2 ⊕ m_j` encrypted
  by `c_j`, then `b_j = a_j ⊕ parity(z) ⊕ m_j` is `[q_p(z)]_2`.
* `halve`, `halve_sub` — Binary GCD, lines 3–4: "`q_p(z'_i) = q_p(z_i)/2` and
  `r_p(z'_i) = (r_p(z_i) − parity(z_i))/2`", and the noise never grows:
  `|r_p(z'_i)| ≤ |r_p(z_i)|`, `|r_p(z''_1)| ≤ max(|r_p(z_1)|, |r_p(z_2)|)`.
* `recover_p` — Step 4: "`B` recovers `p = ⌊z*_1 / q_p(z*_1)⌉`".

Parity is `z mod 2 ∈ {0, 1}` (`Int.emod`).
-/

namespace FheSchemes.DGHV

/-- **Definition** (`q_p(z) = ⌊z/p⌉`, [DGHV10, §2]). -/
noncomputable def qp (p : ℕ) (z : ℤ) : ℤ := round ((z : ℚ) / p)

/-- For `z = q·p + r` with `2|r| < p`, `q_p(z) = q`. -/
theorem qp_mul_add {p : ℕ} (hp : 0 < p) (q r : ℤ) (hr : 2 * |r| < p) : qp p (q * p + r) = q := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  rw [qp, show (((q * p + r : ℤ) : ℚ) / p) = (q : ℚ) + r / p by push_cast; field_simp]
  refine round_intCast_add_of_abs_lt q ?_
  rw [abs_div, abs_of_pos hpQ, div_lt_iff₀ hpQ]
  have : 2 * |(r : ℚ)| < p := by rw [← Int.cast_abs]; exact_mod_cast hr
  linarith

/-- For odd `p`: `r_p(z) = z − q_p(z)·p` ([DGHV10, §2]; `p` odd excludes ties). -/
theorem rp_eq_sub {p : ℕ} (hp : Odd p) (z : ℤ) : rp p z = z - qp p z * p := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := p) z
  have h2 := centered_mul_two_mem_Ioc (z : ZMod p)
  -- `2|r| < p` since `p` is odd
  have hr : 2 * |centered (z : ZMod p)| < p := by
    obtain ⟨h1, h3⟩ := h2
    have h4 : centered (z : ZMod p) * 2 ≠ p := by
      intro h; obtain ⟨u, hu⟩ := hp; omega
    rcases abs_cases (centered (z : ZMod p)) with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;> omega
  have hz : z = (-k) * p + centered (z : ZMod p) := by linarith
  have hq : qp p z = -k := by
    have := qp_mul_add hp0 (-k) _ hr
    rwa [← hz] at this
  rw [rp, hq]; linarith

/-- "Since `p` is odd, `[q_p(z)]_2 = [r_p(z)]_2 ⊕ parity(z)`" ([DGHV10, §4.1, Step 2]),
for any decomposition `z = q·p + r`. -/
theorem qp_parity {p : ℕ} (hp : Odd p) (q r : ℤ) :
    (q : ZMod 2) = (r : ZMod 2) + ((q * p + r : ℤ) : ZMod 2) := by
  obtain ⟨u, hu⟩ := hp
  rw [hu]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

/-- **Learn-LSB, line 5** ([DGHV10, §4.1]): a correct prediction `a = [r_p(z)]_2 ⊕ m` of the
bit encrypted by `c_j` yields `b = a ⊕ parity(z) ⊕ m = [q_p(z)]_2`. -/
theorem learnLSB_bit {p : ℕ} (hp : Odd p) (q r : ℤ) (m : ZMod 2) {a : ZMod 2}
    (ha : a = (r : ZMod 2) + m) : a + ((q * p + r : ℤ) : ZMod 2) + m = (q : ZMod 2) := by
  rw [ha, qp_parity hp q r]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

/-- **Binary GCD, line 4** ([DGHV10, §4.1, Step 3]): if `z = q·p + r` with `q` even, then
`z' = (z − parity(z))/2 = (q/2)·p + r'` with `r' = (r − parity(z))/2` and `|r'| ≤ |r|`. -/
theorem halve {p : ℕ} (q' r : ℤ) :
    let z := (2 * q') * p + r
    (z - z % 2) / 2 = q' * p + (r - r % 2) / 2 ∧ |(r - r % 2) / 2| ≤ |r| := by
  intro z
  have hz2 : z % 2 = r % 2 := by
    simp only [z]; rw [Int.add_emod, show (2 * q' * p) % 2 = 0 by
      rw [mul_assoc]; exact Int.mul_emod_right _ _]; simp
  have h0 := Int.emod_nonneg r (two_ne_zero)
  have h1 := Int.emod_lt_of_pos r two_pos
  have hdiv : (2 : ℤ) ∣ r - r % 2 := ⟨r / 2, by omega⟩
  obtain ⟨t, ht⟩ := hdiv
  constructor
  · rw [hz2]
    simp only [z]
    rw [show 2 * q' * p + r - r % 2 = 2 * (q' * p + t) by linarith, ht]
    simp
  · rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]
    rcases abs_cases t with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rcases abs_cases r with ⟨h', h's⟩ | ⟨h', h's⟩ <;>
      omega

/-- **Binary GCD, lines 3–4** ([DGHV10, §4.1, Step 3]): if `q_1, q_2` are both odd, then
`z''_1 = (z'_1 − parity(z'_1))/2` with `z'_1 = z_1 − z_2` has quotient `(q_1 − q_2)/2` and
noise `|r''| ≤ max(|r_1|, |r_2|)`. -/
theorem halve_sub {p : ℕ} (q₁ q₂ r₁ r₂ : ℤ) (hq : (2 : ℤ) ∣ q₁ - q₂) :
    let z' := (q₁ * p + r₁) - (q₂ * p + r₂)
    let r := r₁ - r₂
    (z' - z' % 2) / 2 = ((q₁ - q₂) / 2) * p + (r - r % 2) / 2 ∧
      |(r - r % 2) / 2| ≤ max |r₁| |r₂| := by
  intro z' r
  obtain ⟨q', hq'⟩ := hq
  have hz : z' = (2 * q') * p + r := by simp only [z', r]; rw [← hq']; ring
  obtain ⟨h1, -⟩ := halve (p := p) q' r
  refine ⟨by rw [hz, h1, hq', Int.mul_ediv_cancel_left _ two_ne_zero], ?_⟩
  have h0 := Int.emod_nonneg r (two_ne_zero)
  have h2 := Int.emod_lt_of_pos r two_pos
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ r - r % 2 := ⟨r / 2, by omega⟩
  rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]
  simp only [r] at ht
  rcases le_total |r₁| |r₂| with h | h
  · rw [max_eq_right h]
    rcases abs_cases t with ⟨ht', ht's⟩ | ⟨ht', ht's⟩ <;> rcases abs_cases r₁ with ⟨a, as⟩ | ⟨a, as⟩ <;>
      rcases abs_cases r₂ with ⟨b, bs⟩ | ⟨b, bs⟩ <;> omega
  · rw [max_eq_left h]
    rcases abs_cases t with ⟨ht', ht's⟩ | ⟨ht', ht's⟩ <;> rcases abs_cases r₁ with ⟨a, as⟩ | ⟨a, as⟩ <;>
      rcases abs_cases r₂ with ⟨b, bs⟩ | ⟨b, bs⟩ <;> omega

/-- **Step 4** ([DGHV10, §4.1]): from `z = q·p + r` with `q ≥ 1` and `2|r| < q`,
`p = ⌊z/q⌉`. -/
theorem recover_p {p : ℕ} {q r : ℤ} (hq : 0 < q) (hr : 2 * |r| < q) :
    round (((q * p + r : ℤ) : ℚ) / q) = p := by
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  rw [show (((q * p + r : ℤ) : ℚ) / q) = ((p : ℤ) : ℚ) + r / q by push_cast; field_simp]
  refine round_intCast_add_of_abs_lt _ ?_
  rw [abs_div, abs_of_pos hqQ, div_lt_iff₀ hqQ]
  have : 2 * |(r : ℚ)| < q := by rw [← Int.cast_abs]; exact_mod_cast hr
  linarith

end FheSchemes.DGHV
