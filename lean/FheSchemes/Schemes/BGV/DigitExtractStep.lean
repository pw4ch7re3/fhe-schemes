/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.PolyEval
import FheSchemes.Schemes.BGV.ExactDivision
import FheSchemes.Schemes.BGV.PlaintextReduce
import FheSchemes.Schemes.BGV.Automorphism

/-!
# BGV: one inner step of Halevi/Shoup digit extraction on ciphertexts ([GV23, §6.1, Alg. 1])

Lines 6–7 of [GV23, Algorithm 1]:
```
w_{i,j+1} ← F_{j+1}(w_{i,j})
w_{i+j+1,0} ← (w_{i+j+1,0} − w_{i,j+1})/p
```
On BGV ciphertexts `w_{i,j}` lives under plaintext modulus `p^{d+(1+c)}` and `w_{i+j+1,0}` under
`p^{1+c}` (it has been divided by `p` fewer times than `d + …`): `F_{j+1}` is evaluated by Horner
(`homHorner`), the result is read under `p^{1+c}` (`reducePt_encrypts`, no computation), subtracted
(`negCt`, BGV addition) and divided exactly by `p` (`exactDiv`, [GV23, §2.3]).

* `negCt`, `neg_encrypts` (odd `t`): `−ct` encrypts `−m` with the same noise;
* `reducePt_eval₂`: reduction commutes with evaluating `F ∈ ℤ[X]`;
* `digitStepCt`, `digitStepCt_encrypts`: if `y − (F(x) mod p^{1+c}) = p·z`, the step encrypts `z`
  under `p^c`, with noise `B_y + p^d·H + (p^d + 1)/2 + 1` where `H` is the Horner noise.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing Polynomial

variable {Q N : ℕ} [NeZero N]

/-- **Algorithm.** Negation of both components. -/
noncomputable def negCt (ct : Ct Q N) : Ct Q N := ⟨-ct.c0, -ct.c1⟩

/-- `[−m]_t = −[m]_t` in `R_Q` for odd `t`. -/
lemma liftCentered_neg [Fact (1 < Q)] {t : ℕ} [Fact (1 < t)] (ht : Odd t) (m : Rq t N) :
    liftCentered Q (-m) = -liftCentered Q m := by
  have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < Q).ne'
  refine coeff_injective (funext fun i => ?_)
  rw [map_neg, Pi.neg_apply, liftCentered, liftCentered, coeff_ofCoeffs, coeff_ofCoeffs, map_neg,
    Pi.neg_apply, centered_neg ht]
  push_cast; ring

theorem neg_encrypts [Fact (1 < Q)] {t : ℕ} [Fact (1 < t)] (ht : Odd t) {s : Rq Q N}
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    Encrypts t s (-m) (negCt ct) B := by
  obtain ⟨v, hv, hvB⟩ := h
  refine ⟨-v, ?_, by rwa [infNorm_neg]⟩
  have : eval s (negCt ct) = -eval s ct := by simp only [PubKeyRLWE.eval, negCt]; ring
  rw [this, hv, liftCentered_neg ht]; ring

omit [NeZero N] in
/-- Reduction of the plaintext modulus commutes with evaluating an integer polynomial. -/
lemma reducePt_eval₂ (p a b : ℕ) (F : ℤ[X]) (x : Rq (p ^ (a + b)) N) :
    reducePt p a b (F.eval₂ (Int.castRingHom _) x)
      = F.eval₂ (Int.castRingHom _) (reducePt p a b x) := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- **Algorithm** ([GV23, Alg. 1, lines 6–7]). `ctX` encrypts `w_{i,j}` (plaintext modulus
`p^{d+(1+c)}`), `ctY` encrypts `w_{i+j+1,0}` (plaintext modulus `p^{1+c}`); `F` is evaluated with
`n` Horner steps and relinearization key `rlk`. Returns `(w_{i+j+1,0} − F(w_{i,j}))/p`. -/
noncomputable def digitStepCt (p d c ω ℓ : ℕ) (rlk : Fin ℓ → Ct Q N) (F : ℤ[X]) (n : ℕ)
    (ctY ctX : Ct Q N) : Ct Q N :=
  exactDiv p 1 (add ctY (negCt (homHorner (t := p ^ (d + (1 + c))) ω ℓ rlk ctX F n)))

/-- **Theorem** ([GV23, Alg. 1, lines 6–7] on BGV ciphertexts). Let `p` be odd with
`gcd(p, Q) = 1`, `ctX` encrypt `x` under `p^{d+(1+c)}` with noise `B_X`, `ctY` encrypt `y` under
`p^{1+c}` with noise `B_Y`, `F_i = 0` for `i ≥ n`, and `y − (F(x) mod p^{1+c}) = p·z`. Then
`digitStepCt` encrypts `z` under `p^c` with noise `B_Y + (p^d·H + (p^d + 1)/2) + 1`,
`H = hornerNoise δ p^{d+1+c} N K B_X n`. -/
theorem digitStepCt_encrypts [NeZero Q] [Fact (1 < Q)] {p d c : ℕ} (hp : Odd p) (hp1 : 1 < p)
    (hpQ : p.Coprime Q) {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {s : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {F : ℤ[X]} {n : ℕ} (hF : ∀ i, n ≤ i → F.coeff i = 0)
    {x : Rq (p ^ (d + (1 + c))) N} {y : Rq (p ^ (1 + c)) N} {z : Rq (p ^ c) N}
    {ctX ctY : Ct Q N} {BX BY : ℕ}
    (hX : Encrypts (p ^ (d + (1 + c))) s x ctX BX) (hY : Encrypts (p ^ (1 + c)) s y ctY BY)
    (hz : y - reducePt p d (1 + c) (F.eval₂ (Int.castRingHom _) x) = scalePow p 1 c z) :
    Encrypts (p ^ c) s z
      (digitStepCt p d c ω ℓ (KeySwitch.keyGen (p ^ (d + (1 + c))) ω ℓ (s ^ 2) s a e) F n ctY ctX)
      (BY + (p ^ d * hornerNoise δ (p ^ (d + (1 + c))) N (ℓ * (δ * (ω - 1) * Berr)) BX n
        + (p ^ d + 1) / 2) + 1) := by
  have hT : 1 < p ^ (d + (1 + c)) := Nat.one_lt_pow (by omega) hp1
  have hT' : 1 < p ^ (1 + c) := Nat.one_lt_pow (by omega) hp1
  have : Fact (1 < p ^ (d + (1 + c))) := ⟨hT⟩
  have : NeZero (p ^ (d + (1 + c))) := ⟨by omega⟩
  have : Fact (1 < p ^ (1 + c)) := ⟨hT'⟩
  have : NeZero (p ^ (1 + c)) := ⟨by omega⟩
  have hH := homHorner_encrypts hδ hω hω0 (a := a) he hX n F hF
  have hR := reducePt_encrypts (a := d) (b := 1 + c) hp1 (by omega) hH
  have hN := neg_encrypts hp.pow hR
  have hA := add_encrypts hY hN
  rw [← sub_eq_add_neg, hz] at hA
  exact exactDiv_encrypts hp (Nat.Coprime.pow_left 1 hpQ) hA

end FheSchemes.BGV
