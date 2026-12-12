/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Algorithms
import FheSchemes.Lattice.PubKeyRLWE.Correctness
import FheSchemes.Lattice.PolyEncoding.Correctness

/-!
# Correctness of BGV encryption, decryption and addition

* `dec_correct` ([KPZ21, §2.2.1]): "decryption remains correct as long as
  `‖v‖_∞ < Q₀/(2t) - 1/2`".
* `enc_encrypts` ([KPZ21, §2.2.1, Eq. (1)] with the bound of [KPZ21, §3.1]):
  fresh noise `v_fresh = u·e + e₁·s + e₀` with `‖v_fresh‖_∞ ≤ B_err(2δ_R B_key + 1)`.
* `add_encrypts` ([KPZ21, §2.2.1]): `‖v_add‖_∞ ≤ ‖v‖_∞ + ‖v'‖_∞ + 1`.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

/-- **Theorem** (decryption correctness, [KPZ21, §2.2.1]). -/
theorem dec_correct {s : Rq Q N} {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts t s m ct B) (hB : 2 * t * B + t < Q) : dec t s ct = m := by
  obtain ⟨v, hv, hvB⟩ := h
  rw [dec, hv]
  refine decodeLSBPoly_liftCentered_add m v ?_
  have : 2 * t * infNorm v ≤ 2 * t * B := Nat.mul_le_mul_left _ hvB
  omega

omit [Fact (1 < t)] [NeZero t] [Fact (1 < Q)] in
/-- **Theorem** (fresh ciphertexts, [KPZ21, §2.2.1, Eq. (1)], bound from [KPZ21, §3.1]). -/
theorem enc_encrypts {δ Bkey Berr : ℕ} (hδ : ExpansionBound Q N δ) {s a e u e₀ e₁ : Rq Q N}
    (m : Rq t N) (hs : infNorm s ≤ Bkey) (hu : infNorm u ≤ Bkey) (he : infNorm e ≤ Berr)
    (he₀ : infNorm e₀ ≤ Berr) (he₁ : infNorm e₁ ≤ Berr) :
    Encrypts t s m (enc (keyGen t s a e) m u e₀ e₁) (Berr * (2 * δ * Bkey + 1)) :=
  ⟨freshNoise s e u e₀ e₁, by rw [enc, keyGen, eval_enc],
    infNorm_freshNoise_le hδ hs hu he he₀ he₁⟩

omit [Fact (1 < t)] in
/-- **Theorem** (addition, [KPZ21, §2.2.1]). -/
theorem add_encrypts {s : Rq Q N} {m m' : Rq t N} {ct ct' : Ct Q N} {B B' : ℕ}
    (h : Encrypts t s m ct B) (h' : Encrypts t s m' ct' B') :
    Encrypts t s (m + m') (add ct ct') (B + B' + 1) := by
  obtain ⟨v, hv, hvB⟩ := h
  obtain ⟨v', hv', hvB'⟩ := h'
  obtain ⟨u, hu, hu1⟩ := liftCentered_add (Q := Q) m m'
  refine ⟨v + v' + u, ?_, ?_⟩
  · rw [add, eval_add, hv, hv']
    linear_combination hu
  · calc infNorm (v + v' + u) ≤ infNorm v + infNorm v' + infNorm u :=
          (infNorm_add_le _ _).trans (Nat.add_le_add_right (infNorm_add_le _ _) _)
      _ ≤ B + B' + 1 := Nat.add_le_add (Nat.add_le_add hvB hvB') hu1

end FheSchemes.BGV
