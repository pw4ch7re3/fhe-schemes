/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.KeySwitch
import FheSchemes.Common.NegacyclicRingAutCoeff

/-!
# BGV: homomorphic automorphisms `κ_k : X ↦ X^k`

[GV23, §2.4]: "automorphisms can be computed over the ciphertext space", followed by key
switching (GV23 cites Gentry–Halevi–Smart [23] for this). Applying `κ_k` to both ciphertext
components turns an encryption of `m` under `s` into an encryption of `κ_k(m)` under `κ_k(s)`,
and key switching from `κ_k(s)` back to `s` finishes the homomorphic automorphism.

* `centered_neg`, `liftCentered_autR`: `κ_k([m]_t) = [κ_k(m)]_t` for odd `t`;
* `autCt_encrypts`: `(κ_k c₀, κ_k c₁)` encrypts `κ_k(m)` under `κ_k(s)` with the same noise
  bound (`‖κ_k v‖_∞ ≤ ‖v‖_∞`);
* `homAut`, `homAut_encrypts`: the full homomorphic automorphism (key switch `κ_k(s) → s`).

The plaintext modulus must be odd: for even `t` the centered lift of `t/2` is not odd under
negation (`centered_neg` fails), and `κ_k([m]_t) ≠ [κ_k(m)]_t` in general. In [GV23] `t = p^r` with `p` odd.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing KeySwitch

variable {Q t N : ℕ} [NeZero N]

/-- `[−c]_t = −[c]_t` for odd `t`. -/
lemma centered_neg (ht : Odd t) (c : ZMod t) : centered (-c) = -centered c := by
  unfold centered
  refine ZMod.valMinAbs_neg_of_ne_half ?_
  intro h
  obtain ⟨r, rfl⟩ := ht
  omega

/-- **Lemma.** `κ_k([m]_t) = [κ_k(m)]_t` in `R_Q`, for odd `t` and odd `k` with
`gcd(k, N) = 1`. -/
theorem liftCentered_autR [Fact (1 < Q)] [Fact (1 < t)] (ht : Odd t) {k : ℕ} (hk : Odd k)
    (hcop : k.Coprime N) (m : Rq t N) :
    autR k hk (liftCentered Q m) = liftCentered Q (autR k hk m) := by
  have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < Q).ne'
  have : Nontrivial (ZMod t) := ZMod.nontrivial_iff.2 (Fact.out : 1 < t).ne'
  refine coeff_injective (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := (autIdx_bijective hcop).2 i
  rw [coeff_autR hk hcop, liftCentered, liftCentered, coeff_ofCoeffs, coeff_ofCoeffs,
    coeff_autR hk hcop]
  unfold autSign
  split_ifs
  · simp
  · simp [centered_neg ht]

/-- **Algorithm** ([GV23, §2.4]). Apply `κ_k` to both components of `ct`. -/
noncomputable def autCt (k : ℕ) (hk : Odd k) (ct : Ct Q N) : Ct Q N :=
  ⟨autR k hk ct.c0, autR k hk ct.c1⟩

omit [NeZero N] in
lemma eval_autCt (k : ℕ) (hk : Odd k) (s : Rq Q N) (ct : Ct Q N) :
    eval (autR k hk s) (autCt k hk ct) = autR k hk (eval s ct) := by
  simp [eval, autCt, map_add, map_mul]

/-- **Theorem** ([GV23, §2.4]). If `ct` encrypts `m` under `s` with noise `B`, then
`κ_k(ct)` encrypts `κ_k(m)` under `κ_k(s)` with noise `B`. -/
theorem autCt_encrypts [Fact (1 < Q)] [Fact (1 < t)] (ht : Odd t) {k : ℕ} (hk : Odd k)
    (hcop : k.Coprime N) {s : Rq Q N} {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts t s m ct B) :
    Encrypts t (autR k hk s) (autR k hk m) (autCt k hk ct) B := by
  obtain ⟨v, hv, hvB⟩ := h
  refine ⟨autR k hk v, ?_, (infNorm_autR_le hk hcop v).trans hvB⟩
  rw [eval_autCt, hv, map_add, map_mul, map_natCast, liftCentered_autR ht hk hcop]

variable [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)]

/-- **Algorithm** (homomorphic automorphism, [GV23, §2.4]). `κ_k` on both components,
then key switching with a key from `κ_k(s)` to `s`. -/
noncomputable def homAut (ω ℓ k : ℕ) (hk : Odd k) (ksk : Fin ℓ → Ct Q N) (ct : Ct Q N) :
    Ct Q N :=
  KeySwitch.keySwitch ω ℓ ksk (autCt k hk ct)

/-- **Theorem** ([GV23, §2.4]). With the key-switching key `κ_k(s) → s` of [KPZ21, App. B.1.1],
`homAut` maps an encryption of `m` under `s` with noise `B` to an encryption of `κ_k(m)`
under `s` with noise `B + ℓ·δ·(ω−1)·B_err`. -/
theorem homAut_encrypts (ht : Odd t) {δ ω ℓ Berr k : ℕ} (hδ : ExpansionBound Q N δ)
    (hω : Q ≤ ω ^ ℓ) (hω0 : 0 < ω) (hk : Odd k) (hcop : k.Coprime N) {s : Rq Q N}
    {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr) {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts t s m ct B) :
    Encrypts t s (autR k hk m) (homAut ω ℓ k hk (KeySwitch.keyGen t ω ℓ (autR k hk s) s a e) ct)
      (B + ℓ * (δ * (ω - 1) * Berr)) :=
  keySwitch_encrypts hδ hω hω0 he (autCt_encrypts ht hk hcop h)

end FheSchemes.BGV
