/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Mult.Correctness
import FheSchemes.Schemes.BFV.KeySwitch

/-!
# BFV degree-2 decryption and relinearization ([KPZ21, §2.2.2, §3.1, Remark 2.1])

* `dec2_correct`: a degree-2 ciphertext with noise `‖v‖_∞ ≤ B`, `2tB + t < Q`, decrypts
  correctly ([KPZ21, Eq. (8)] applied to `ct(s) = d₀ + d₁s + d₂s²`);
* `relin_encrypts`: relinearization with a key from `s²` to `s` and `τ = 1` adds the key-switching
  noise `≤ ℓ·δ·(ω-1)·B_err` ([KPZ21, Remark 2.1, App. B.1.1]);
* `mulRelin_encrypts`: multiplication (`BFV.mul_noise_le`, [KPZ21, Eq. (10)]) followed by
  relinearization.
-/

namespace FheSchemes.BFV

open PubKeyRLWE Rq KeySwitch NegacyclicRing

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

/-- **Theorem** (decryption of a degree-2 BFV ciphertext, [KPZ21, Eq. (8)]). -/
theorem dec2_correct {s : Rq Q N} {m : Rq t N} {ct : Ct2 Q N} {B : ℕ}
    (h : infNorm (noise2 s m ct) ≤ B) (hB : 2 * t * B + t < Q) : dec2 t s ct = m := by
  have he : eval2 s ct = encodeRoundPoly Q m + noise2 s m ct := by simp [noise2]
  rw [dec2, he]
  refine decodeMSBPoly_encodeRoundPoly_add m _ ?_
  have : 2 * t * infNorm (noise2 s m ct) ≤ 2 * t * B := Nat.mul_le_mul_left _ h
  omega

omit [NeZero t] [Fact (1 < t)] in
/-- **Theorem** (BFV relinearization, [KPZ21, Remark 2.1] with `τ = 1`). -/
theorem relin_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {s : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m : Rq t N} {ct : Ct2 Q N} {B : ℕ} (h : infNorm (noise2 s m ct) ≤ B) :
    Encrypts s m (relin ω ℓ (KeySwitch.keyGen 1 ω ℓ (s ^ 2) s a e) ct)
      (B + ℓ * (δ * (ω - 1) * Berr)) := by
  have hn : noise s m (relin ω ℓ (KeySwitch.keyGen 1 ω ℓ (s ^ 2) s a e) ct)
      = noise2 s m ct + ksNoise ω ℓ ct.d2 e := by
    simp only [noise, noise2]; rw [eval_relin 1 hω]; simp; ring
  rw [Encrypts, hn]
  exact (infNorm_add_le _ _).trans (Nat.add_le_add h (infNorm_ksNoise_le hδ hω0 _ he))

/-- **Theorem** (BFV multiplication followed by relinearization, [KPZ21, Eq. (10)] and
[KPZ21, Remark 2.1]). The secret is the reduction of an integer key `S` with `‖S‖_∞ ≤ B_key`;
`Bm` is any bound dominating the right-hand side of `BFV.mul_noise_le`. -/
theorem mulRelin_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {S : NegacyclicRing ℤ N} {Bkey : ℕ} (hS : CoeffLe S (Bkey : ℤ))
    {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m m' : Rq t N} {ct ct' : Ct Q N} {V V' : ℕ}
    (h : Encrypts ((NegacyclicRing.map (Int.castRingHom (ZMod Q))) S) m ct V)
    (h' : Encrypts ((NegacyclicRing.map (Int.castRingHom (ZMod Q))) S) m' ct' V')
    (hV : 2 * V + 1 ≤ Q) (hV' : 2 * V' + 1 ≤ Q) {Bm : ℕ}
    (hBm : (N : ℚ) * (t / 2) * (1 / 2 + V') + N * (1 / 2 + V) * (t / 2)
        + (t / Q) * (N * (1 / 2 + V) * (1 / 2 + V'))
        + t * (N * (1 / 2 + V) * ((3 + N * Bkey) / 2) + N * ((3 + N * Bkey) / 2) * (1 / 2 + V'))
        + (1 / 2 + (N * (1 / 2) * Bkey + N * (1 / 2) * (N * Bkey * Bkey))) + 1 / 2 ≤ Bm) :
    Encrypts ((NegacyclicRing.map (Int.castRingHom (ZMod Q))) S) (m * m')
      (relin ω ℓ (KeySwitch.keyGen 1 ω ℓ
        (((NegacyclicRing.map (Int.castRingHom (ZMod Q))) S) ^ 2)
        ((NegacyclicRing.map (Int.castRingHom (ZMod Q))) S) a e) (mul t ct ct'))
      (Bm + ℓ * (δ * (ω - 1) * Berr)) :=
  relin_encrypts hδ hω hω0 he (mul_noise_le hS h h' hV hV' hBm)

end FheSchemes.BFV
