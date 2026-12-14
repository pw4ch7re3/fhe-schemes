/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Bootstrapping.DecCircuitCS

/-!
# Squashed decryption after Evaluate ([DGHV10, §6.1–6.2])

Lemma 6.1 (`squash_correct`) is stated for a ciphertext `c* = a·p + N` with `8|N| ≤ p` and
`16|c*| ≤ 2^κ`. [DGHV10, §6.1] applies it to "`c* ← Evaluate(pk, C, c⃗)` for a permitted
circuit `C`" with `κ = γη/ρ'`. This file proves that both hypotheses hold there:

* `abs_eval_enc_le`: if `x_0 ≤ 2^γ` and `ρ' + 2 ≤ γ`, the output of a permitted `f` on fresh
  ciphertexts has `|c*| ≤ 2^{γ(η−4)/(ρ'+2)}` (Definition 3.2 with `α = γ/(ρ'+2)`).
* `sixteen_abs_eval_enc_le`: hence `16|c*| ≤ 2^κ` once `κ ≥ γη/ρ'` (the paper's choice).
* `squashDec_eval_enc`: Encrypt, Evaluate a permitted `f`, then the squashed Decrypt
  returns `f(m) mod 2`.
* `decPolyCS_eval_enc`, `decPoly_eval_enc`: the same for the decryption circuits of
  Theorem 6.2 (`DecCircuitCS`, three-for-two; `DecCircuit`, boolean interpolation).
-/

namespace FheSchemes.DGHV.Squash

open Finset

variable {τ t Θ : ℕ}

/-- **[DGHV10, §6.1]**: the size of `c* = Evaluate(pk, f, c⃗)` on fresh ciphertexts. -/
theorem abs_eval_enc_le {ρ' η γ : ℕ} {pk : PublicKey τ} (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 ≤ 2 ^ γ) (hγ : ρ' + 2 ≤ γ) {f : MvPolynomial (Fin t) ℤ}
    (hf : Permitted ρ' η f) (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) (r : Fin t → ℤ) :
    |((eval f fun i => enc pk (m i) (S i) (r i) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ ((γ : ℝ) / ((ρ' : ℝ) + 2) * ((η : ℝ) - 4)) := by
  have hρ2 : (0 : ℝ) < (ρ' : ℝ) + 2 := by positivity
  have hα : 1 ≤ (γ : ℝ) / ((ρ' : ℝ) + 2) := by
    rw [le_div_iff₀ hρ2, one_mul]; exact_mod_cast hγ
  refine hf _ hα _ fun i => ?_
  rw [div_mul_cancel₀ _ hρ2.ne', Real.rpow_natCast]
  have : NeZero pk.x0.toNat := ⟨by omega⟩
  have h1 := natAbs_centered_le
    ((((m i).val : ℤ) + 2 * r i + 2 * ∑ j ∈ S i, pk.x j : ℤ) : ZMod pk.x0.toNat)
  have h2 : pk.x0.toNat / 2 < 2 ^ γ := by
    have : pk.x0.toNat ≤ 2 ^ γ := by
      have := Int.toNat_le_toNat hx0; simpa using this
    have : 0 < pk.x0.toNat := by omega
    omega
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  have : (enc pk (m i) (S i) (r i)).natAbs < 2 ^ γ := lt_of_le_of_lt h1 h2
  exact_mod_cast this

/-- **[DGHV10, §6.1]**: with the paper's `κ ≥ γη/ρ'`, `16|c*| ≤ 2^κ` (the hypothesis of
Lemma 6.1). -/
theorem sixteen_abs_eval_enc_le {ρ' η γ κ : ℕ} {pk : PublicKey τ} (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 ≤ 2 ^ γ) (hγ : ρ' + 2 ≤ γ) (hρ' : 1 ≤ ρ')
    (hκ : (γ : ℝ) * η / ρ' ≤ κ) {f : MvPolynomial (Fin t) ℤ}
    (hf : Permitted ρ' η f) (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) (r : Fin t → ℤ) :
    16 * |eval f fun i => enc pk (m i) (S i) (r i)| ≤ 2 ^ κ := by
  have h := abs_eval_enc_le hx0pos hx0 hγ hf m S r
  have hρ2 : (0 : ℝ) < (ρ' : ℝ) + 2 := by positivity
  have hρ0 : (0 : ℝ) < (ρ' : ℝ) := by exact_mod_cast hρ'
  -- `γ(η−4)/(ρ'+2) + 4 ≤ γη/ρ'`
  have hexp : (γ : ℝ) / ((ρ' : ℝ) + 2) * ((η : ℝ) - 4) + 4 ≤ κ := by
    refine le_trans ?_ hκ
    have hγ' : ((ρ' : ℝ) + 2) ≤ γ := by exact_mod_cast hγ
    have hη : (0 : ℝ) ≤ η := Nat.cast_nonneg η
    rw [div_mul_eq_mul_div, div_add' _ _ _ hρ2.ne', div_le_div_iff₀ hρ2 hρ0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ') hρ0.le, mul_nonneg hη (Nat.cast_nonneg γ)]
  have : (16 : ℝ) * |((eval f fun i => enc pk (m i) (S i) (r i) : ℤ) : ℝ)| ≤ 2 ^ κ := by
    calc (16 : ℝ) * _ ≤ 2 ^ (4 : ℝ) * (2 : ℝ) ^ ((γ : ℝ) / ((ρ' : ℝ) + 2) * ((η : ℝ) - 4)) := by
          rw [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]; gcongr
      _ = (2 : ℝ) ^ ((γ : ℝ) / ((ρ' : ℝ) + 2) * ((η : ℝ) - 4) + 4) := by
          rw [Real.rpow_add (by norm_num)]; ring
      _ ≤ (2 : ℝ) ^ (κ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 ^ κ := Real.rpow_natCast _ _
  rw [← Int.cast_abs] at this
  exact_mod_cast this

/-- **[DGHV10, §6.1]** (Lemma 6.1 applied to Evaluate): encrypt `m_i`, evaluate a permitted
`f`, then the squashed Decrypt returns `f(m) mod 2`. -/
theorem squashDec_eval_enc {ρ ρ' η γ κ n θ p : ℕ} [NeZero p] (hpodd : Odd p)
    {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hτ : (4 * τ + 1) * 2 ^ ρ ≤ 2 ^ (ρ' + 1)) (hx0lo : 2 ^ (ρ' + 2) ≤ pk.x0)
    (hx0 : pk.x0 ≤ 2 ^ γ) (hγ : ρ' + 2 ≤ γ) (hρ' : 1 ≤ ρ') (hκ : (γ : ℝ) * η / ρ' ≤ κ)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) {r : Fin t → ℤ}
    (hr : ∀ i, |r i| < 2 ^ ρ') {Sk : Finset (Fin Θ)} (hSk : #Sk ≤ θ) (hn : 8 * θ ≤ 2 ^ n)
    {u : Fin Θ → ℤ} (hu : HintValid κ p Sk u) :
    let c := eval f fun i => enc pk (m i) (S i) (r i)
    squashDec Sk (expand n κ u c) c = evalPlain f m := by
  intro c
  have hx0pos : 0 < pk.x0 := lt_of_lt_of_le (by positivity) hx0lo
  choose a nn h1 h2 h3 using fun i => enc_noise_lt hk hτ hx0lo (m i) (S i) (hr i)
  obtain ⟨A, hA, h8⟩ := eval_noise hf h1 h3 hp
  have hcκ := sixteen_abs_eval_enc_le (κ := κ) hx0pos hx0 hγ hρ' hκ hf m S r
  obtain ⟨-, hsq⟩ := squash_correct hpodd hSk hn hu hA (by exact_mod_cast h8) hcκ
  rw [hsq]
  exact dec_eval_enc hk hτ hx0lo hp hf m S hr

/-- **[DGHV10, Theorem 6.2]** end to end, with the paper's three-for-two circuit: on the bits
of `(Sk, expandBits …, c*)`, `decPolyCS` returns `f(m) mod 2`. -/
theorem decPolyCS_eval_enc (n K : ℕ) (hn2 : 2 ≤ n) {ρ ρ' η γ κ θ p : ℕ} [NeZero p]
    (hpodd : Odd p) {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hτ : (4 * τ + 1) * 2 ^ ρ ≤ 2 ^ (ρ' + 1)) (hx0lo : 2 ^ (ρ' + 2) ≤ pk.x0)
    (hx0 : pk.x0 ≤ 2 ^ γ) (hγ : ρ' + 2 ≤ γ) (hρ' : 1 ≤ ρ') (hκ : (γ : ℝ) * η / ρ' ≤ κ)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) {r : Fin t → ℤ}
    (hr : ∀ i, |r i| < 2 ^ ρ') {Sk : Finset (Fin Θ)} (hSk : #Sk ≤ θ) (hSK : #Sk < 2 ^ K)
    (hn : 8 * θ ≤ 2 ^ n) {u : Fin Θ → ℤ} (hu : HintValid κ p Sk u) :
    let c := eval f fun i => enc pk (m i) (S i) (r i)
    ((MvPolynomial.eval (decInput n Sk (expandBits n κ u c) c) (decPolyCS n K) : ℤ) : ZMod 2) =
      evalPlain f m := by
  intro c
  have hx0pos : 0 < pk.x0 := lt_of_lt_of_le (by positivity) hx0lo
  choose a nn h1 h2 h3 using fun i => enc_noise_lt hk hτ hx0lo (m i) (S i) (hr i)
  obtain ⟨A, hA, h8⟩ := eval_noise hf h1 h3 hp
  have hcκ := sixteen_abs_eval_enc_le (κ := κ) hx0pos hx0 hγ hρ' hκ hf m S r
  rw [decPolyCS_dec n K hn2 hpodd hSk hSK hn hu hA (by exact_mod_cast h8) hcκ]
  exact dec_eval_enc hk hτ hx0lo hp hf m S hr

/-- **[DGHV10, Theorem 6.2]** end to end, with the boolean-interpolation circuit `decPoly`. -/
theorem decPoly_eval_enc (n K : ℕ) {ρ ρ' η γ κ θ p : ℕ} [NeZero p]
    (hpodd : Odd p) {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hτ : (4 * τ + 1) * 2 ^ ρ ≤ 2 ^ (ρ' + 1)) (hx0lo : 2 ^ (ρ' + 2) ≤ pk.x0)
    (hx0 : pk.x0 ≤ 2 ^ γ) (hγ : ρ' + 2 ≤ γ) (hρ' : 1 ≤ ρ') (hκ : (γ : ℝ) * η / ρ' ≤ κ)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) {r : Fin t → ℤ}
    (hr : ∀ i, |r i| < 2 ^ ρ') {Sk : Finset (Fin Θ)} (hSk : #Sk ≤ θ) (hSK : #Sk < 2 ^ K)
    (hn : 8 * θ ≤ 2 ^ n) {u : Fin Θ → ℤ} (hu : HintValid κ p Sk u) :
    let c := eval f fun i => enc pk (m i) (S i) (r i)
    ((MvPolynomial.eval (decInput n Sk (expandBits n κ u c) c) (decPoly n K) : ℤ) : ZMod 2) =
      evalPlain f m := by
  intro c
  rw [decPoly_expand n K Sk hSK κ u c]
  exact squashDec_eval_enc hpodd hk hτ hx0lo hx0 hγ hρ' hκ hp hf m S hr hSk hn hu

end FheSchemes.DGHV.Squash
