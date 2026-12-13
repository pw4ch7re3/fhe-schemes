/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Correctness
import FheSchemes.Lattice.KeySwitch.Correctness

/-!
# BGV key switching and relinearization

Instances of `Lattice.KeySwitch` with `τ = t` ([KPZ21, App. B], stated there for BGV):

* `keySwitch_encrypts` : a ciphertext of `m` under `s_A` with noise `B` becomes one under `s_B`
  with noise `B + ℓ·δ·(ω-1)·B_err`;
* `relin_encrypts` : a degree-2 ciphertext under `s` becomes a degree-1 ciphertext with the
  same added noise;
* `mulRelin_encrypts` : multiplication followed by relinearization ([KPZ21, Remark 2.1]).
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq KeySwitch

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

omit [NeZero t] [Fact (1 < t)] in
/-- **Theorem** (BGV key switching, [KPZ21, App. B.1.1], [BGV12, Lemma 3]). -/
theorem keySwitch_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {sA sB : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t sA m ct B) :
    Encrypts t sB m (KeySwitch.keySwitch ω ℓ (KeySwitch.keyGen t ω ℓ sA sB a e) ct)
      (B + ℓ * (δ * (ω - 1) * Berr)) := by
  obtain ⟨v, hv, hvB⟩ := h
  refine ⟨v + ksNoise ω ℓ ct.c1 e, ?_, ?_⟩
  · rw [eval_keySwitch t hω, hv]; ring
  · exact (infNorm_add_le _ _).trans (Nat.add_le_add hvB (infNorm_ksNoise_le hδ hω0 _ he))

omit [NeZero t] [Fact (1 < t)] in
/-- **Theorem** (BGV relinearization, [KPZ21, Remark 2.1]). -/
theorem relin_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {s : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m : Rq t N} {ct : Ct2 Q N} {B : ℕ} (h : Encrypts2 t s m ct B) :
    Encrypts t s m (KeySwitch.relin ω ℓ (KeySwitch.keyGen t ω ℓ (s ^ 2) s a e) ct)
      (B + ℓ * (δ * (ω - 1) * Berr)) := by
  obtain ⟨v, hv, hvB⟩ := h
  refine ⟨v + ksNoise ω ℓ ct.d2 e, ?_, ?_⟩
  · rw [eval_relin t hω, hv]; ring
  · exact (infNorm_add_le _ _).trans (Nat.add_le_add hvB (infNorm_ksNoise_le hδ hω0 _ he))

/-- **Theorem** (multiplication followed by relinearization). -/
theorem mulRelin_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {s : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m m' : Rq t N} {ct ct' : Ct Q N} {B B' : ℕ} (h : Encrypts t s m ct B)
    (h' : Encrypts t s m' ct' B') :
    ∃ Bm, Encrypts t s (m * m')
        (KeySwitch.relin ω ℓ (KeySwitch.keyGen t ω ℓ (s ^ 2) s a e) (mul ct ct'))
        (Bm + ℓ * (δ * (ω - 1) * Berr)) ∧
      2 * Bm ≤ δ * t * (2 * B * B' + B + B') + N * t := by
  obtain ⟨Bm, hm, hBm⟩ := mul_encrypts hδ h h'
  exact ⟨Bm, relin_encrypts hδ hω hω0 he hm, hBm⟩

end FheSchemes.BGV
