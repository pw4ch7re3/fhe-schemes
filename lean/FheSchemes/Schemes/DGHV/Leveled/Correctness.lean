/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Leveled.ModSwitch

/-!
# Leveled DGHV: noise stays bounded across the moduli ladder ([CNT12, §5.4–5.5])

[CNT12, §5.4] FHE.Mult: "First compute `c_3 ← c_1·c_2`. Then output
`c_4 ← FHE.Refresh(τ_{pk_j→pk_{j−1}}, c_3)`", where Refresh is SwitchKey.

[CNT12, Theorem 3, proof]: "pick a 'universal' bound `B` on the ciphertext noise ... The first
step in FHE.Mult is an integer multiplication, which gives a ciphertext noise at most `B²`.
Then from Lemma 5 after modulus switching one gets a ciphertext `c'` with noise at most
`B²·p_{j−1}/p_j + 2^{ρ+2}·Θ·(η_{j−1}+1)`. If we choose `B` and our ladder of moduli such that
Property 1: `B ≥ 2·2^{ρ'+2}·Θ·(η_{j−1}+1)` and Property 2: `p_j/p_{j−1} ≥ 2·B` ... then we
obtain as required `≤ B`."

* `mult_refresh`: the induction step: if `c_1, c_2` have noise `≤ B` under `p` and encrypt
  `m_1, m_2`, then `Refresh(c_1·c_2)` has noise `≤ B` under `p'` and encrypts `m_1·m_2`.
  (Lemma 5 is stated with the noise size `ρ` of `σ`; the paper's Property 1 uses `ρ'`.)
* `ladder_props`: with `η_j = (j+1)·μ`-bit moduli and `2^μ ≥ 8·B`, Property 2 holds and
  `p_j ≥ 2·B²` ("which ensures the scheme's correctness").
-/

namespace FheSchemes.DGHV.CNT12

variable {Θ : ℕ}

/-- **Theorem 3, induction step** ([CNT12, §5.5]). -/
theorem mult_refresh {k κ p p' ρ : ℕ} (hp : Odd p) (hp' : Odd p') (hp'k : p' < 2 ^ k)
    (hρ : 1 ≤ ρ) (hΘ : 1 ≤ Θ) {S : Finset (Fin Θ)} {y : Fin Θ → ℚ}
    (hy : IsSharing k κ p S y) (Q R : Fin Θ × Fin (k + 1) → ℤ) (hR : ∀ j, |R j| < 2 ^ ρ)
    {B : ℚ} (hprop1 : 2 * (2 ^ (ρ + 2) * Θ * (k + 1)) ≤ B) (hprop2 : 2 * B * p' ≤ p)
    {c₁ c₂ q₁ q₂ r₁ r₂ : ℤ} (h₁ : c₁ = q₁ * p + r₁) (h₂ : c₂ = q₂ * p + r₂)
    (hr₁ : |(r₁ : ℚ)| ≤ B) (hr₂ : |(r₂ : ℚ)| ≤ B) (hcκ : |c₁ * c₂| < 2 ^ κ) :
    ∃ q'' r'' : ℤ, switchKey k y (sigma k p' S Q R) (c₁ * c₂) = q'' * p' + r'' ∧
      (r'' : ZMod 2) = (r₁ : ZMod 2) * r₂ ∧ |(r'' : ℚ)| ≤ B := by
  have hc : c₁ * c₂ = (q₁ * q₂ * p + q₁ * r₂ + r₁ * q₂) * p + r₁ * r₂ := by rw [h₁, h₂]; ring
  obtain ⟨q'', r'', e, hpar, hb⟩ := lemma5 hp hp' hp'k hρ hΘ hy hc hcκ Q R hR
  refine ⟨q'', r'', e, by rw [hpar]; push_cast; ring, ?_⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hr₁
  have hrr : |((r₁ * r₂ : ℤ) : ℚ)| ≤ B * B := by
    push_cast; rw [abs_mul]; exact mul_le_mul hr₁ hr₂ (abs_nonneg _) hB0
  have hfrac : |((r₁ * r₂ : ℤ) : ℚ) * p' / p| ≤ B / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpQ, Nat.abs_cast, div_le_iff₀ hpQ]
    have hp'0 : (0 : ℚ) ≤ p' := by positivity
    calc |((r₁ * r₂ : ℤ) : ℚ)| * p' ≤ B * B * p' := mul_le_mul_of_nonneg_right hrr hp'0
      _ = B / 2 * (2 * B * p') := by ring
      _ ≤ B / 2 * p := mul_le_mul_of_nonneg_left hprop2 (by linarith)
  have := abs_sub_abs_le_abs_sub (r'' : ℚ) (((r₁ * r₂ : ℤ) : ℚ) * p' / p)
  linarith

/-- **Theorem 3, parameters** ([CNT12, §5.5]): moduli `p_j` of `(j+1)·μ` bits with
`2^μ ≥ 8·B` satisfy Property 2 (`p_j ≥ 2·B·p_{j−1}`) and `p_j ≥ 2·B²`. -/
theorem ladder_props {μ B j : ℕ} (hμ : 8 * B ≤ 2 ^ μ) (hj : 1 ≤ j) {p pPrev : ℕ}
    (hp : 2 ^ ((j + 1) * μ - 1) ≤ p) (hpPrev : pPrev < 2 ^ (j * μ)) :
    2 * B * pPrev ≤ p ∧ 2 * B ^ 2 ≤ p := by
  rcases Nat.eq_zero_or_pos μ with h0 | hμ0
  · subst h0
    have hB : B = 0 := by simp at hμ; omega
    subst hB; simp
  have e1 : 2 ^ ((j + 1) * μ - 1) = 2 ^ (j * μ) * 2 ^ (μ - 1) := by
    rw [← pow_add]; congr 1
    have : 1 ≤ j * μ + μ := by nlinarith
    rw [add_mul, one_mul]; omega
  have e2 : 2 ^ μ = 2 * 2 ^ (μ - 1) := by rw [← pow_succ']; congr 1; omega
  constructor
  · rw [e1] at hp
    have : 2 * B ≤ 2 ^ (μ - 1) := by omega
    calc 2 * B * pPrev ≤ 2 ^ (μ - 1) * 2 ^ (j * μ) := Nat.mul_le_mul this hpPrev.le
      _ ≤ p := by rw [mul_comm]; exact hp
  · have h2 : 2 ^ μ * 2 ^ (μ - 1) ≤ 2 ^ ((j + 1) * μ - 1) := by
      rw [← pow_add]; apply Nat.pow_le_pow_right two_pos
      have : 2 * μ ≤ (j + 1) * μ := Nat.mul_le_mul_right μ (by omega)
      omega
    have : 2 * B ^ 2 ≤ 2 ^ μ * 2 ^ (μ - 1) := by nlinarith
    omega

end FheSchemes.DGHV.CNT12
