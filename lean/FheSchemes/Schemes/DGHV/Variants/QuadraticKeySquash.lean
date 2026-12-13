/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKey
import FheSchemes.Schemes.DGHV.Bootstrapping.Squash

/-!
# The squashed CMNT11 scheme is correct ([CMNT11, §5.1, Lemma 5.1, App. E])

[CMNT11, §5.1]: KeyGen adds `y_i = u_i/2^κ` with `Σ_{i∈S} u_i = x_p mod 2^{κ+1}`
(`x_p = ⌊2^κ/p⌉`, `s_1 = 1`, the other `u_i` from a PRNG), `κ = γ + 2 + n`,
`n = ⌈log₂(θ+1)⌉`; Encrypt/Evaluate output `z_i = [c*·y_i]_2` with `n` bits of precision;
Decrypt outputs `[c* − ⌊Σ s_i z_i⌉]_2`. This is `Squash.hintGen` / `Squash.expand` /
`Squash.squashDec` with these parameters (the PRNG values are the coins `v`).

**Lemma 5.1**: "The modified scheme is correct for the set `C(P_E)` of circuits that compute
permitted polynomials." The proof (App. E) uses Remark 3.2 (`|c*/p − ⌊c*/p⌉| ≤ 1/(4(θ+1))`),
`|δ_i| ≤ 2^{−(n+1)} ≤ 1/(2(θ+1))` and `|c*·Δ_p| < 2^{γ−κ} = 2^{−n−2}`.

* `squash_correct_cmnt`: the analytic core, for `c* = a·p + N` with `4(θ+1)|N| ≤ p`,
  `|c*| ≤ 2^γ`. (`x_p` is a rounding, so `|Δ_p| ≤ 2^{−κ−1}`, half the paper's bound.)
* `lemma_5_1`: for a circuit with permitted polynomial evaluated on fresh ciphertexts
  (`dec_evalC_enc`), squashed decryption returns `C(m)`, given `θ = λ`, `|x_0| ≤ 2^{γ+1}`
  (so the centered output of Evaluate has `|c*| ≤ 2^γ`) and `p` odd.
-/

namespace FheSchemes.DGHV.CMNT11

open FheSchemes.DGHV.Squash

variable {Θ β : ℕ}

/-- **Lemma 5.1, core** ([CMNT11, App. E]). -/
theorem squash_correct_cmnt {p κ n θ γ : ℕ} (hp : Odd p) {S : Finset (Fin Θ)}
    (hS : S.card ≤ θ) (hn : θ + 1 ≤ 2 ^ n) (hκ : γ + 2 + n ≤ κ) {u : Fin Θ → ℤ}
    (hu : HintValid κ p S u) {c a N : ℤ} (hc : c = a * p + N) (hN : 4 * (θ + 1) * |N| ≤ p)
    (hcγ : |c| ≤ 2 ^ γ) :
    squashDec S (expand n κ u c) c = dec p c := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp0
  obtain ⟨J, hJ⟩ := hu.2
  set Δ : ℚ := 1 / p - xp κ p / 2 ^ κ with hΔ
  set L : ℤ := ∑ i ∈ S, ⌊(c : ℚ) * hint κ u i / 2⌋ with hL
  set e : Fin Θ → ℚ := fun i => expand n κ u c i - frac2 ((c : ℚ) * hint κ u i) with he
  set Mi : ℤ := a + 2 * c * J - 2 * L with hMi
  have key : ∑ i ∈ S, expand n κ u c i - Mi = N / p - c * Δ + ∑ i ∈ S, e i := by
    have h1 : ∀ i ∈ S, expand n κ u c i = (c : ℚ) * (u i) / 2 ^ κ
        - 2 * ⌊(c : ℚ) * hint κ u i / 2⌋ + e i := fun i _ => by
      simp only [he, frac2, hint]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum : (∑ i ∈ S, (u i : ℚ)) = xp κ p + M κ * J := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hJ
      push_cast at this ⊢; linarith
    rw [hsum, hMi, hL, hΔ, hc]
    push_cast
    field_simp
    ring
  have hθ : (0 : ℚ) < θ + 1 := by positivity
  have h2n : ((θ : ℚ) + 1) ≤ 2 ^ n := by exact_mod_cast hn
  -- Remark 3.2
  have hNp : |(N : ℚ) / p| ≤ 1 / (4 * (θ + 1)) := by
    rw [abs_div, abs_of_pos hpQ, div_le_div_iff₀ hpQ (by positivity)]
    have : (4 * ((θ : ℚ) + 1) * |(N : ℚ)| : ℚ) ≤ p := by
      rw [← Int.cast_abs]; exact_mod_cast hN
    linarith
  have hΔb : |Δ| ≤ 1 / 2 ^ (κ + 1) := by
    have h := abs_sub_round ((2 ^ κ : ℚ) / p)
    have e2 : Δ = ((2 ^ κ : ℚ) / p - xp κ p) / 2 ^ κ := by
      rw [hΔ]; field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ κ), div_le_div_iff₀
      (by positivity) (by positivity), pow_succ]
    rw [xp]; nlinarith [pow_pos (two_pos (α := ℚ)) κ]
  -- `|c*·Δ_p| ≤ 2^γ/2^{κ+1} ≤ 2^{−n−3} ≤ 1/(8(θ+1))`
  have hcΔ : |(c : ℚ) * Δ| ≤ 1 / (8 * (θ + 1)) := by
    rw [abs_mul]
    have hc' : |(c : ℚ)| ≤ 2 ^ γ := by rw [← Int.cast_abs]; exact_mod_cast hcγ
    have hk : (2 : ℚ) ^ (γ + n + 3) ≤ 2 ^ (κ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |(c : ℚ)| * |Δ| ≤ 2 ^ γ * (1 / 2 ^ (κ + 1)) :=
          mul_le_mul hc' hΔb (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ γ * (1 / 2 ^ (γ + n + 3)) := by gcongr
      _ = 1 / (8 * 2 ^ n) := by rw [pow_add, pow_add]; field_simp; norm_num
      _ ≤ 1 / (8 * (θ + 1)) := by gcongr
  -- `|Σ s_i δ_i| ≤ θ/2^{n+1} ≤ θ/(2(θ+1))`
  have hE : |∑ i ∈ S, e i| ≤ θ / (2 * (θ + 1)) := by
    calc |∑ i ∈ S, e i| ≤ ∑ i ∈ S, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (1 : ℚ) / 2 ^ (n + 1) :=
          Finset.sum_le_sum fun i _ => abs_roundBits_sub_le n _
      _ = S.card / 2 ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ θ / (2 * (θ + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
          have : (S.card : ℚ) ≤ θ := by exact_mod_cast hS
          nlinarith
  have herr : |∑ i ∈ S, expand n κ u c i - Mi| < 1 / 2 := by
    rw [key]
    have h1 := abs_add_le ((N : ℚ) / p - c * Δ) (∑ i ∈ S, e i)
    have h2 := abs_sub ((N : ℚ) / p) (c * Δ)
    have : 1 / (4 * ((θ : ℚ) + 1)) + 1 / (8 * (θ + 1)) + θ / (2 * (θ + 1)) < 1 / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
        (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hround : round (∑ i ∈ S, expand n κ u c i) = Mi := by
    have := round_intCast_add_of_abs_lt Mi (δ := ∑ i ∈ S, expand n κ u c i - Mi) herr
    rwa [add_sub_cancel] at this
  have hsmall : 2 * |N| < p := by
    have := abs_nonneg N
    have : (4 : ℤ) * (θ + 1) * |N| ≥ 4 * |N| := by nlinarith
    rcases (abs_nonneg N).eq_or_lt with h0 | h0
    · rw [← h0]; exact_mod_cast hp0
    · omega
  obtain ⟨k, hk⟩ := hp
  rw [squashDec, hround, dec, hc, rp_mul_add a N hsmall, hMi]
  have hk' : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rw [hk']
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

lemma abs_centered_le_pow {q γ : ℕ} [NeZero q] (hq : q ≤ 2 ^ (γ + 1)) (x : ZMod q) :
    |centered x| ≤ 2 ^ γ := by
  have h := natAbs_centered_le x
  have : q / 2 ≤ 2 ^ γ := by rw [pow_succ] at hq; omega
  rw [Int.abs_eq_natAbs]; exact_mod_cast h.trans this

/-- Evaluate outputs a centered residue mod `x_0` (inputs from Encrypt are centered too). -/
lemma abs_evalC_le {t γ p : ℕ} {q0 : ℤ} (hq0 : 0 < q0) (hp : 0 < p) (q rr : Fin β → Fin 2 → ℤ)
    (hx0 : (keyGen p q0 q rr).x0.toNat ≤ 2 ^ (γ + 1)) (c : Fin t → ℤ)
    (hc : ∀ k, |c k| ≤ 2 ^ γ) : ∀ C : ACirc t, |evalC (keyGen p q0 q rr) C c| ≤ 2 ^ γ := by
  have : NeZero (keyGen p q0 q rr).x0.toNat := ⟨by
    simp only [keyGen]; have : 0 < q0 * p := by positivity
    omega⟩
  intro C
  cases C with
  | input k => exact hc k
  | add a b => exact abs_centered_le_pow hx0 _
  | mul a b => exact abs_centered_le_pow hx0 _

/-- **Lemma 5.1** ([CMNT11, §5.1]): the squashed scheme is correct for permitted circuits on
fresh ciphertexts. Parameters as in `dec_evalC_enc`, with `λ = θ` (`n = ⌈log₂(θ+1)⌉`),
`κ ≥ γ + 2 + n`, `x_0 ≤ 2^{γ+1}`, `p` odd, and a valid hint for `S` with `|S| ≤ θ`. -/
theorem lemma_5_1 {t p α ρ ρ' η θ γ κ : ℕ} {q0 : ℤ} (hq0 : 0 < q0) (hβ : 1 ≤ β)
    (hρ' : 2 * ρ + α ≤ ρ') (q rr : Fin β → Fin 2 → ℤ) (hrr : ∀ i b, |rr i b| < 2 ^ ρ)
    (hpodd : Odd p) (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p)
    (hx0 : (keyGen p q0 q rr).x0.toNat ≤ 2 ^ (γ + 1)) (hκ : γ + 2 + nLam θ ≤ κ)
    (C : ACirc t) (hC : PermittedQ ρ' η (β ^ 2) θ C.toPoly)
    (m : Fin t → ZMod 2) {b : Fin t → Fin β → Fin β → ℤ} (hb : ∀ k i j, 0 ≤ b k i j ∧ b k i j < 2 ^ α)
    {r : Fin t → ℤ} (hr : ∀ k, |r k| < 2 ^ ρ') {S : Finset (Fin Θ)} (hS : S.card ≤ θ)
    {u : Fin Θ → ℤ} (hu : HintValid κ p S u) :
    let c := evalC (keyGen p q0 q rr) C fun k => enc (keyGen p q0 q rr) (m k) (b k) (r k)
    squashDec S (expand (nLam θ) κ u c) c = evalPlain C.toPoly m := by
  intro c
  have hp0 : 0 < p := hpodd.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hx0' : NeZero (keyGen p q0 q rr).x0.toNat := ⟨by
    simp only [keyGen]; have : 0 < q0 * p := by positivity
    omega⟩
  rw [← dec_evalC_enc hq0 hβ hρ' q rr hrr hp C hC m hb hr]
  choose a n h1 h2 h3 using fun k =>
    enc_noise_lt hq0 hp0 hβ hρ' q rr hrr (m k) (hb k) (hr k)
  set f := C.toPoly
  -- `c ≡ f(n) (mod p)`
  have hcong : (c : ZMod p) = ((MvPolynomial.eval n f : ℤ) : ZMod p) := by
    rw [evalC_cast hq0 q rr C _]
    exact eval_cast_eq f fun k => by rw [h1 k]; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
  obtain ⟨a', ha'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcong.symm
  have hc : c = a' * p + MvPolynomial.eval n f := by linarith
  -- Remark 3.2: `4(θ+1)|f(n)| ≤ p`
  have hb1 := hC 1 le_rfl n fun k => by
    rw [pow_one, one_mul]; exact_mod_cast h3 k
  rw [Nat.cast_one, one_mul] at hb1
  have hN : 4 * (θ + 1) * |MvPolynomial.eval n f| ≤ p := by
    have hcl : ((θ : ℝ) + 1) ≤ 2 ^ (nLam θ : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog (by norm_num) (θ + 1)
    have e : (2 : ℝ) ^ (nLam θ : ℝ) * 2 ^ ((η : ℝ) - 3 - nLam θ) * 4 = 2 ^ ((η : ℝ) - 1) := by
      rw [← Real.rpow_add (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num)]
      ring_nf
    have : (4 * (θ + 1) * |MvPolynomial.eval n f| : ℝ) ≤ p := by
      rw [← Int.cast_abs] at hb1
      have h0 : (0 : ℝ) ≤ |((MvPolynomial.eval n f : ℤ) : ℝ)| := abs_nonneg _
      calc (4 * (θ + 1) * |MvPolynomial.eval n f| : ℝ)
          ≤ 4 * 2 ^ (nLam θ : ℝ) * 2 ^ ((η : ℝ) - 3 - nLam θ) := by
            have := mul_le_mul hcl hb1 (by exact_mod_cast abs_nonneg _) (by positivity)
            nlinarith
        _ = 2 ^ ((η : ℝ) - 1) := by rw [← e]; ring
        _ ≤ p := hp
    exact_mod_cast this
  have hcγ : |c| ≤ 2 ^ γ := abs_evalC_le hq0 hp0 q rr hx0 _ (fun k => by
    simp only [enc]; exact abs_centered_le_pow hx0 _) C
  exact squash_correct_cmnt hpodd hS (Nat.le_pow_clog (by norm_num) _) hκ hu hc hN hcγ

end FheSchemes.DGHV.CMNT11
