/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Algorithms
import FheSchemes.Lattice.PubKeyRLWE.Correctness
import FheSchemes.Lattice.PolyEncoding.Correctness

/-!
# Correctness of BFV encryption, decryption and addition

* `dec_correct` ([KPZ21, §3.1, Eq. (8)]): noise `‖v‖_∞ < Q/(2t) - 1/2` decrypts correctly.
* `enc_encrypts` ([KPZ21, §3.1]): a fresh ciphertext has noise `≤ B_err(2δ_R B_key + 1)`.
* `add_encrypts` ([KPZ21, §3.1, Eq. (9)]): `‖v_add‖_∞ ≤ ‖v‖_∞ + ‖v'‖_∞ + 1`.
* `encrypts_of_FV12` : a ciphertext in the sense of [FV12] (`ct(s) = Δ·[m]_t + v`) is a
  [KPZ21] ciphertext with noise `‖v‖_∞ + (r_t(Q)+1)/2`. This is the source of the `r_t(Q)`
  term in [KPZ21, Eq. (2), (3)], which [KPZ21, §3.1] removes.
* `encFV12_encrypts`, `dec_encFV12` : the original scheme as a corollary.
-/

namespace FheSchemes.BFV

open PubKeyRLWE Rq

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

omit [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)] in
lemma eval_eq_encode_add_noise (s : Rq Q N) (m : Rq t N) (ct : Ct Q N) [NeZero N] :
    eval s ct = encodeRoundPoly Q m + noise s m ct := by
  simp [noise]

/-- **Theorem** (decryption correctness, [KPZ21, §3.1, Eq. (8)]). If `ct` encrypts `m` with
noise `≤ B` and `2t·B + t < Q`, then `dec ct = m`. -/
theorem dec_correct {s : Rq Q N} {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts s m ct B)
    (hB : 2 * t * B + t < Q) : dec t s ct = m := by
  rw [dec, eval_eq_encode_add_noise s m ct]
  refine decodeMSBPoly_encodeRoundPoly_add m _ ?_
  have : 2 * t * infNorm (noise s m ct) ≤ 2 * t * B := Nat.mul_le_mul_left _ h
  omega

omit [Fact (1 < t)] [NeZero t] [Fact (1 < Q)] [NeZero Q] in
/-- The noise of a fresh encryption is exactly `v_fresh = u·e + e₁·s + e₀` ([KPZ21, §3.1]). -/
theorem noise_enc (s a e : Rq Q N) (m : Rq t N) (u e₀ e₁ : Rq Q N) :
    noise s m (enc (keyGen s a e) m u e₀ e₁) = freshNoise s e u e₀ e₁ := by
  rw [noise, enc, keyGen, eval_enc]; simp

omit [Fact (1 < t)] [NeZero t] [Fact (1 < Q)] in
/-- **Theorem** (fresh ciphertexts, [KPZ21, §3.1]). -/
theorem enc_encrypts {δ Bkey Berr : ℕ} (hδ : ExpansionBound Q N δ) {s a e u e₀ e₁ : Rq Q N}
    (m : Rq t N) (hs : infNorm s ≤ Bkey) (hu : infNorm u ≤ Bkey) (he : infNorm e ≤ Berr)
    (he₀ : infNorm e₀ ≤ Berr) (he₁ : infNorm e₁ ≤ Berr) :
    Encrypts s m (enc (keyGen s a e) m u e₀ e₁) (Berr * (2 * δ * Bkey + 1)) := by
  rw [Encrypts, noise_enc]
  exact infNorm_freshNoise_le hδ hs hu he he₀ he₁

omit [Fact (1 < t)] in
/-- **Theorem** (addition, [KPZ21, §3.1, Eq. (9)]). -/
theorem add_encrypts {s : Rq Q N} {m m' : Rq t N} {ct ct' : Ct Q N} {B B' : ℕ}
    (h : Encrypts s m ct B) (h' : Encrypts s m' ct' B') :
    Encrypts s (m + m') (add ct ct') (B + B' + 1) := by
  obtain ⟨e, he, he1⟩ := encodeRoundPoly_add (Q := Q) m m'
  have hn : noise s (m + m') (add ct ct') = noise s m ct + noise s m' ct' + e := by
    simp only [noise, add, eval_add]
    linear_combination he
  rw [Encrypts, hn]
  calc infNorm (noise s m ct + noise s m' ct' + e)
      ≤ infNorm (noise s m ct) + infNorm (noise s m' ct') + infNorm e :=
        (infNorm_add_le _ _).trans (Nat.add_le_add_right (infNorm_add_le _ _) _)
    _ ≤ B + B' + 1 := Nat.add_le_add (Nat.add_le_add h h') he1

omit [Fact (1 < t)] in
/-- **Theorem** (from the [FV12] encoding to the [KPZ21] encoding). If
`ct(s) = Δ·[m]_t + v` with `‖v‖_∞ ≤ B`, then `ct` encrypts `m` with noise
`≤ B + (r_t(Q) + 1)/2` in the sense of `Encrypts`. -/
theorem encrypts_of_FV12 {s : Rq Q N} {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : infNorm (eval s ct - encodeScalePoly Q m) ≤ B) :
    Encrypts s m ct (B + (scaleRem Q t + 1) / 2) := by
  have h2 := encodeRoundPoly_sub_encodeScalePoly (Q := Q) m
  have hn : noise s m ct
      = (eval s ct - encodeScalePoly Q m) - (encodeRoundPoly Q m - encodeScalePoly Q m) := by
    simp only [noise]; ring
  rw [Encrypts, hn]
  refine (infNorm_sub_le _ _).trans ?_
  omega

omit [Fact (1 < t)] [Fact (1 < Q)] [NeZero t] [NeZero Q] in
lemma eval_encFV12 (s a e : Rq Q N) (m : Rq t N) (u e₀ e₁ : Rq Q N) :
    eval s (encFV12 (keyGen s a e) m u e₀ e₁) - encodeScalePoly Q m
      = freshNoise s e u e₀ e₁ := by
  rw [encFV12, keyGen, eval_enc]; simp

omit [Fact (1 < t)] in
/-- **Corollary** (original BFV, [FV12, §3.2] / [KPZ21, §2.2.2]): fresh FV12 ciphertexts
have noise `≤ B_err(2δ_R B_key + 1) + (r_t(Q)+1)/2` measured against `⌊Q·[m]_t/t⌉`. -/
theorem encFV12_encrypts {δ Bkey Berr : ℕ} (hδ : ExpansionBound Q N δ)
    {s a e u e₀ e₁ : Rq Q N} (m : Rq t N) (hs : infNorm s ≤ Bkey) (hu : infNorm u ≤ Bkey)
    (he : infNorm e ≤ Berr) (he₀ : infNorm e₀ ≤ Berr) (he₁ : infNorm e₁ ≤ Berr) :
    Encrypts s m (encFV12 (keyGen s a e) m u e₀ e₁)
      (Berr * (2 * δ * Bkey + 1) + (scaleRem Q t + 1) / 2) := by
  refine encrypts_of_FV12 ?_
  rw [eval_encFV12]
  exact infNorm_freshNoise_le hδ hs hu he he₀ he₁

end FheSchemes.BFV
