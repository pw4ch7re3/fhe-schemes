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
* `mul_encrypts` ([KPZ21, §2.2.1]): `‖v_mult‖_∞ ≤ (δ_R t/2)(2‖v‖_∞‖v'‖_∞ + ‖v‖_∞ + ‖v'‖_∞ + 1)`,
  stated as `2‖v_mult‖ ≤ δ·t·(2BB' + B + B') + N·t` for an expansion factor `δ`
  (with `δ = N` this is the paper's bound; `Rq.expansionBound_N`).
* `dec2_correct` : degree-2 ciphertexts decrypt under the same condition.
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

/-- **Theorem** (decryption of degree-2 ciphertexts). -/
theorem dec2_correct {s : Rq Q N} {m : Rq t N} {ct : PubKeyRLWE.Ct2 Q N} {B : ℕ}
    (h : Encrypts2 t s m ct B) (hB : 2 * t * B + t < Q) : dec2 t s ct = m := by
  obtain ⟨v, hv, hvB⟩ := h
  rw [dec2, hv]
  refine decodeLSBPoly_liftCentered_add m v ?_
  have : 2 * t * infNorm v ≤ 2 * t * B := Nat.mul_le_mul_left _ hvB
  omega

/-- **Theorem** (multiplication, [KPZ21, §2.2.1]). With
`v_mult = [m]_t·v' + v·[m']_t + t·v·v' + r_m`. -/
theorem mul_encrypts {δ : ℕ} (hδ : ExpansionBound Q N δ) {s : Rq Q N} {m m' : Rq t N}
    {ct ct' : Ct Q N} {B B' : ℕ} (h : Encrypts t s m ct B) (h' : Encrypts t s m' ct' B') :
    ∃ Bm, Encrypts2 t s (m * m') (mul ct ct') Bm ∧
      2 * Bm ≤ δ * t * (2 * B * B' + B + B') + N * t := by
  obtain ⟨v, hv, hvB⟩ := h
  obtain ⟨v', hv', hvB'⟩ := h'
  obtain ⟨r, hr, hrB⟩ := liftCentered_mul (Q := Q) m m'
  set w := r + liftCentered Q m * v' + v * liftCentered Q m' + (t : Rq Q N) * (v * v')
  refine ⟨infNorm w, ⟨w, ?_, le_rfl⟩, ?_⟩
  · rw [mul, eval2_tensor, hv, hv']
    linear_combination hr
  · have hm := infNorm_liftCentered_le (Q := Q) m
    have hm' := infNorm_liftCentered_le (Q := Q) m'
    have ht2 : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
    have h1 : 2 * infNorm (liftCentered Q m * v') ≤ δ * t * B' := by
      calc 2 * infNorm (liftCentered Q m * v')
          ≤ 2 * (δ * infNorm (liftCentered Q m) * infNorm v') := Nat.mul_le_mul_left _ (hδ _ _)
        _ ≤ 2 * (δ * (t / 2) * B') := by gcongr
        _ = δ * (2 * (t / 2)) * B' := by ring
        _ ≤ δ * t * B' := by gcongr
    have h2 : 2 * infNorm (v * liftCentered Q m') ≤ δ * t * B := by
      calc 2 * infNorm (v * liftCentered Q m')
          ≤ 2 * (δ * infNorm v * infNorm (liftCentered Q m')) := Nat.mul_le_mul_left _ (hδ _ _)
        _ ≤ 2 * (δ * B * (t / 2)) := by gcongr
        _ = δ * (2 * (t / 2)) * B := by ring
        _ ≤ δ * t * B := by gcongr
    have h3 : infNorm ((t : Rq Q N) * (v * v')) ≤ t * (δ * B * B') :=
      (infNorm_natCast_mul_le _ _).trans (Nat.mul_le_mul_left _
        ((hδ v v').trans (by gcongr)))
    have hw : infNorm w ≤ infNorm r + infNorm (liftCentered Q m * v')
        + infNorm (v * liftCentered Q m') + infNorm ((t : Rq Q N) * (v * v')) := by
      refine (infNorm_add_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (infNorm_add_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact infNorm_add_le _ _
    calc 2 * infNorm w ≤ 2 * infNorm r + 2 * infNorm (liftCentered Q m * v')
          + 2 * infNorm (v * liftCentered Q m') + 2 * infNorm ((t : Rq Q N) * (v * v')) := by
          omega
      _ ≤ N * t + δ * t * B' + δ * t * B + 2 * (t * (δ * B * B')) := by gcongr
      _ = δ * t * (2 * B * B' + B + B') + N * t := by ring

end FheSchemes.BGV
