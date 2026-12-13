/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Defs
import FheSchemes.Common.NegacyclicMap
import FheSchemes.Lattice.PolyEncoding.Correctness

/-!
# BGV: reducing the plaintext modulus from `p^{a+b}` to `p^b`

Digit extraction ([GV23, §6.1, Algorithm 1]) subtracts values living at different plaintext
moduli `p^{e−i}` (the `w_{k,0}` lose one digit per exact division), so a ciphertext under plaintext
modulus `p^{a+b}` must also be read under `p^b`. In the LSD encoding
`ct(s) = [m]_{p^{a+b}} + p^{a+b}·v` this needs no computation:
`[m]_{p^{a+b}} = [m mod p^b]_{p^b} + p^b·u` with `|u| ≤ (p^a + 1)/2`, so the same ciphertext
encrypts `m mod p^b` with noise `p^a·B + (p^a + 1)/2`.

* `reducePt`: the ring map `R_{p^{a+b}} → R_{p^b}`;
* `centered_sub_centered_cast`: the coefficient identity above;
* `reducePt_encrypts`.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing

variable {Q N : ℕ} [NeZero N]

/-- **Definition.** Reduction `R_{p^{a+b}} → R_{p^b}` of the plaintext modulus. -/
noncomputable def reducePt (p a b : ℕ) : Rq (p ^ (a + b)) N →+* Rq (p ^ b) N :=
  NegacyclicRing.map (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) _)

/-- `[c]_{p^{a+b}} − [c mod p^b]_{p^b} = p^b·u` with `2|u| ≤ p^a + 1`. -/
lemma centered_sub_centered_cast {p a b : ℕ} (hp : 0 < p) (c : ZMod (p ^ (a + b))) :
    ∃ u : ℤ, centered c - centered
        (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) (ZMod (p ^ b)) c) = p ^ b * u ∧
      2 * u.natAbs ≤ p ^ a + 1 := by
  have : NeZero (p ^ (a + b)) := ⟨by positivity⟩
  have : NeZero (p ^ b) := ⟨by positivity⟩
  set c' := ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) (ZMod (p ^ b)) c
  have hcast : (((centered c - centered c' : ℤ)) : ZMod (p ^ b)) = 0 := by
    have h1 : ((centered c : ℤ) : ZMod (p ^ b)) = c' := by
      rw [← map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) (ZMod (p ^ b))),
        centered_cast]
    push_cast
    rw [h1, centered_cast, sub_self]
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hcast
  refine ⟨u, by rw [hu]; push_cast; ring, ?_⟩
  have h1 := natAbs_centered_le c
  have h2 := natAbs_centered_le c'
  have h3 : (centered c - centered c').natAbs ≤ (centered c).natAbs + (centered c').natAbs :=
    Int.natAbs_sub_le _ _
  rw [hu, Int.natAbs_mul, Int.natAbs_natCast] at h3
  have hpb : 0 < p ^ b := by positivity
  have h4 : 2 * (p ^ (a + b) / 2) ≤ p ^ a * p ^ b := by rw [← pow_add]; exact Nat.mul_div_le _ 2
  have h5 : 2 * (p ^ b / 2) ≤ p ^ b := Nat.mul_div_le _ 2
  have : p ^ b * (2 * u.natAbs) ≤ p ^ b * (p ^ a + 1) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hpb

/-- **Theorem.** A ciphertext of `m` under plaintext modulus `p^{a+b}` with noise `B` is a
ciphertext of `m mod p^b` under plaintext modulus `p^b` with noise `p^a·B + (p^a + 1)/2`. -/
theorem reducePt_encrypts [Fact (1 < Q)] {p a b : ℕ} (hp : 1 < p) (hb : 0 < b) {s : Rq Q N}
    {m : Rq (p ^ (a + b)) N} {ct : Ct Q N} {B : ℕ} (h : Encrypts (p ^ (a + b)) s m ct B) :
    Encrypts (p ^ b) s (reducePt p a b m) ct (p ^ a * B + (p ^ a + 1) / 2) := by
  have hp0 : 0 < p := by omega
  have : Nontrivial (ZMod (p ^ (a + b))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow (by omega) hp).ne'
  have : Nontrivial (ZMod (p ^ b)) := ZMod.nontrivial_iff.2 (Nat.one_lt_pow hb.ne' hp).ne'
  have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < Q).ne'
  have : NeZero Q := ⟨by have := (Fact.out : 1 < Q); omega⟩
  obtain ⟨v, hv, hvB⟩ := h
  choose u hu hu2 using fun i => centered_sub_centered_cast (a := a) (b := b) hp0 (coeff m i)
  set U : Rq Q N := ofCoeffs fun i => ((u i : ℤ) : ZMod Q)
  have hU : infNorm U ≤ (p ^ a + 1) / 2 :=
    infNorm_le_of_coeff u (fun i => by rw [coeff_ofCoeffs]) fun i =>
      (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith [hu2 i])
  have hlift : liftCentered Q m = liftCentered Q (reducePt p a b m) + ((p ^ b : ℕ) : Rq Q N) * U := by
    refine coeff_injective (funext fun i => ?_)
    rw [map_add, Pi.add_apply, coeff_liftCentered, coeff_liftCentered, coeff_natCast_mul,
      reducePt, coeff_map, coeff_ofCoeffs]
    have := congrArg (fun z : ℤ => (z : ZMod Q)) (hu i)
    push_cast at this ⊢
    linear_combination this
  refine ⟨U + ((p ^ a : ℕ) : Rq Q N) * v, ?_, ?_⟩
  · rw [hv, hlift]; push_cast; ring
  · calc infNorm (U + ((p ^ a : ℕ) : Rq Q N) * v) ≤ infNorm U + infNorm (((p ^ a : ℕ) : Rq Q N) * v) :=
          infNorm_add_le _ _
      _ ≤ (p ^ a + 1) / 2 + p ^ a * B :=
          Nat.add_le_add hU ((infNorm_natCast_mul_le _ _).trans (Nat.mul_le_mul_left _ hvB))
      _ = p ^ a * B + (p ^ a + 1) / 2 := by ring

end FheSchemes.BGV
