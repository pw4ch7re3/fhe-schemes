/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Correctness
import FheSchemes.Common.Rounding

/-!
# Squashing the decryption circuit ([DGHV10, §6.1])

"Let `κ, θ, Θ` be three more parameters ... we add to the public key a set
`y⃗ = {y_1, …, y_Θ}` of rational numbers in `[0, 2)` with `κ` bits of precision, such that
there is a sparse subset `S ⊂ {1, …, Θ}` of size `θ` with `Σ_{i∈S} y_i ≈ 1/p (mod 2)`. We
also replace the secret key by the indicator vector of the subset `S`."

* **KeyGen**: "Set `x_p ← ⌊2^κ/p⌉`, choose at random a `Θ`-bit vector with Hamming weight
  `θ`, `s⃗`, and let `S = {i : s_i = 1}`. Choose at random integers `u_i ∈ ℤ ∩ [0, 2^{κ+1})`
  subject to the condition that `Σ_{i∈S} u_i = x_p (mod 2^{κ+1})`. Set `y_i = u_i/2^κ`."
  Algorithm `hintGen`: from arbitrary integer coins `v_i`, take `u_i = v_i mod 2^{κ+1}` and
  fix one coordinate `i_0 ∈ S` so that the condition holds.
* **Encrypt and Evaluate**: "set `z_i ← [c*·y_i]_2`, keeping only `n = ⌈log θ⌉ + 3` bits of
  precision after the binary point". `[w]_2 ∈ [0, 2)` is `frac2 w`; we round to `n` bits.
* **Decrypt**: "Output `m' ← [c* − ⌊Σ_i s_i z_i⌉]_2`." With `s⃗` the indicator of `S`,
  `Σ_i s_i z_i = Σ_{i∈S} z_i`.
* **Lemma 6.1** (`squash_correct`): for a ciphertext `c* = a·p + N` with `|N| ≤ p/8`
  (Lemma A.2) and `|c*| ≤ 2^{κ−4}`, `Σ s_i z_i` is within `1/4` of an integer and the
  squashed decryption agrees with `Decrypt`.

The paper states `|Δ_p| < 2^{−κ}` for `[Σ_{i∈S} y_i]_2 = 1/p − Δ_p`; rounding `x_p` to the
nearest integer gives `|Δ_p| ≤ 2^{−κ−1}`, which we use.
-/

namespace FheSchemes.DGHV.Squash

variable {Θ : ℕ}

/-- `x_p = ⌊2^κ/p⌉`. -/
noncomputable def xp (κ p : ℕ) : ℤ := round ((2 ^ κ : ℚ) / p)

/-- The modulus `2^{κ+1}` as an integer. -/
abbrev M (κ : ℕ) : ℤ := ((2 ^ (κ + 1) : ℕ) : ℤ)

/-- **Definition** (the hint, [DGHV10, §6.1]): `y_i = u_i / 2^κ`. -/
noncomputable def hint (κ : ℕ) (u : Fin Θ → ℤ) : Fin Θ → ℚ := fun i => (u i : ℚ) / 2 ^ κ

/-- **Definition** (KeyGen's condition on the `u_i`). -/
def HintValid (κ p : ℕ) (S : Finset (Fin Θ)) (u : Fin Θ → ℤ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i < M κ) ∧ M κ ∣ (∑ i ∈ S, u i - xp κ p)

/-- **Algorithm** (KeyGen of the hint, [DGHV10, §6.1]) from coins `v : Fin Θ → ℤ`, fixing
the coordinate `i₀ ∈ S`. -/
noncomputable def hintGen (κ p : ℕ) (S : Finset (Fin Θ)) (i₀ : Fin Θ) (v : Fin Θ → ℤ) :
    Fin Θ → ℤ := fun i =>
  if i = i₀ then (xp κ p - ∑ j ∈ S.erase i₀, v j % M κ) % M κ else v i % M κ

theorem hintGen_valid (κ p : ℕ) {S : Finset (Fin Θ)} {i₀ : Fin Θ} (hi₀ : i₀ ∈ S)
    (v : Fin Θ → ℤ) : HintValid κ p S (hintGen κ p S i₀ v) := by
  have hM : (0 : ℤ) < M κ := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · unfold hintGen
    split_ifs
    · exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
    · exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  · rw [M, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.add_sum_erase S _ hi₀]
    have h1 : ∀ j ∈ S.erase i₀, hintGen κ p S i₀ v j = v j % M κ := fun j hj => by
      simp [hintGen, (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl h1]
    have hmod : ∀ z : ℤ, ((z % M κ : ℤ) : ZMod (2 ^ (κ + 1))) = z := fun z =>
      ZMod.intCast_mod z _
    simp only [hintGen, ite_true, Int.cast_add, Int.cast_sub, Int.cast_sum, hmod]
    ring

/-- `[w]_2 ∈ [0, 2)`. -/
noncomputable def frac2 (w : ℚ) : ℚ := w - 2 * ⌊w / 2⌋

/-- Keep `n` bits after the binary point (round to the nearest multiple of `2^{−n}`). -/
noncomputable def roundBits (n : ℕ) (w : ℚ) : ℚ := round (w * 2 ^ n) / 2 ^ n

lemma abs_roundBits_sub_le (n : ℕ) (w : ℚ) : |roundBits n w - w| ≤ 1 / 2 ^ (n + 1) := by
  have h := abs_sub_round (w * 2 ^ n)
  have h2 : (0 : ℚ) < 2 ^ n := by positivity
  rw [roundBits, show (round (w * 2 ^ n) : ℚ) / 2 ^ n - w = -((w * 2 ^ n - round (w * 2 ^ n))
    / 2 ^ n) by field_simp; ring, abs_neg, abs_div, abs_of_pos h2, pow_succ,
    div_le_div_iff₀ h2 (by positivity)]
  nlinarith

/-- **Algorithm** (post-processing in Encrypt/Evaluate, [DGHV10, §6.1]):
`z_i ← [c*·y_i]_2` with `n` bits of precision. -/
noncomputable def expand (n κ : ℕ) (u : Fin Θ → ℤ) (c : ℤ) : Fin Θ → ℚ := fun i =>
  roundBits n (frac2 ((c : ℚ) * hint κ u i))

/-- **Algorithm** (squashed Decrypt, [DGHV10, §6.1]): `m' ← [c* − ⌊Σ_i s_i z_i⌉]_2` with
`s⃗` the indicator of `S`. -/
noncomputable def squashDec (S : Finset (Fin Θ)) (z : Fin Θ → ℚ) (c : ℤ) : ZMod 2 :=
  ((c - round (∑ i ∈ S, z i) : ℤ) : ZMod 2)

/-- **Lemma 6.1** ([DGHV10, §6.1]). Let `c* = a·p + N` with `8|N| ≤ p` (the output of
Evaluate on a permitted polynomial, `eval_noise`), `16|c*| ≤ 2^κ`, `|S| ≤ θ` and
`8θ ≤ 2^n` (`n = ⌈log θ⌉ + 3`). Then `Σ_{i∈S} z_i` is within `1/4` of an integer, and the
squashed decryption equals `Decrypt(p, c*)`. -/
theorem squash_correct {p κ n θ : ℕ} (hp : Odd p) {S : Finset (Fin Θ)} (hS : S.card ≤ θ)
    (hn : 8 * θ ≤ 2 ^ n) {u : Fin Θ → ℤ} (hu : HintValid κ p S u) {c a N : ℤ}
    (hc : c = a * p + N) (hN : 8 * |N| ≤ p) (hcκ : 16 * |c| ≤ 2 ^ κ) :
    (∃ Mi : ℤ, |∑ i ∈ S, expand n κ u c i - Mi| ≤ 1 / 4) ∧
      squashDec S (expand n κ u c) c = dec p c := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp0
  obtain ⟨J, hJ⟩ := hu.2
  -- the error terms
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
  -- bounds
  have hNp : |(N : ℚ) / p| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos hpQ, div_le_iff₀ hpQ]
    have : (8 * |(N : ℚ)| : ℚ) ≤ p := by rw [← Int.cast_abs]; exact_mod_cast hN
    linarith
  have hΔb : |Δ| ≤ 1 / 2 ^ (κ + 1) := by
    have h := abs_sub_round ((2 ^ κ : ℚ) / p)
    have e2 : Δ = ((2 ^ κ : ℚ) / p - xp κ p) / 2 ^ κ := by
      rw [hΔ]; field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ κ), div_le_div_iff₀
      (by positivity) (by positivity), pow_succ]
    rw [xp]; nlinarith [pow_pos (two_pos (α := ℚ)) κ]
  have hcΔ : |(c : ℚ) * Δ| ≤ 1 / 32 := by
    rw [abs_mul]
    have hc' : (16 * |c| : ℚ) ≤ 2 ^ κ := by exact_mod_cast hcκ
    calc |(c : ℚ)| * |Δ| ≤ (2 ^ κ / 16) * (1 / 2 ^ (κ + 1)) :=
          mul_le_mul (by rw [← Int.cast_abs]; linarith) hΔb (abs_nonneg _) (by positivity)
      _ = 1 / 32 := by rw [pow_succ]; field_simp; norm_num
  have hE : |∑ i ∈ S, e i| ≤ 1 / 16 := by
    calc |∑ i ∈ S, e i| ≤ ∑ i ∈ S, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (1 : ℚ) / 2 ^ (n + 1) :=
          Finset.sum_le_sum fun i _ => abs_roundBits_sub_le n _
      _ = S.card / 2 ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 / 16 := by
          rw [div_le_iff₀ (by positivity), pow_succ]
          have : (8 * S.card : ℚ) ≤ 2 ^ n := by exact_mod_cast (by omega : 8 * S.card ≤ 2 ^ n)
          linarith
  have herr : |∑ i ∈ S, expand n κ u c i - Mi| ≤ 7 / 32 := by
    rw [key]
    have := abs_add_le ((N : ℚ) / p - c * Δ) (∑ i ∈ S, e i)
    have := abs_sub ((N : ℚ) / p) (c * Δ)
    linarith
  refine ⟨⟨Mi, by linarith⟩, ?_⟩
  -- the rounding recovers `Mi`, and `c − Mi ≡ N (mod 2)` since `p` is odd
  have hround : round (∑ i ∈ S, expand n κ u c i) = Mi := by
    have := round_intCast_add_of_abs_lt Mi (δ := ∑ i ∈ S, expand n κ u c i - Mi)
      (by linarith)
    rwa [add_sub_cancel] at this
  have hsmall : 2 * |N| < p := by have := abs_nonneg N; omega
  obtain ⟨k, hk⟩ := hp
  rw [squashDec, hround, dec, hc, rp_mul_add a N hsmall, hMi]
  have hk' : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rw [hk']
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

end FheSchemes.DGHV.Squash
