/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Automorphism
import FheSchemes.Schemes.BGV.Correctness
import FheSchemes.Lattice.Bootstrapping.CoeffSelect

/-!
# BGV: homomorphic coefficient selection ([GV23, §5.2, "The inverse map"])

The plaintext loop `α_{i+1} = α_i + τ_{N/2^i+1}(α_i)` of `Bootstrapping.coeffSelect`, run on
BGV ciphertexts: each step is one ciphertext addition and one homomorphic automorphism
(`homAut`, [GV23, §2.4]) with a key-switching key `τ_{N/2^i+1}(s) → s`.

* `homSelStep`, `homCoeffSelect`: the algorithm on ciphertexts;
* `homCoeffSelect_encrypts`: the result encrypts `coeffSelect r m = d · Σ_{d∣j} m_j x^j`
  (`d = 2^r`, `coeffSelect_ofCoeffs`) under `s`, with noise `selNoise r B`, where each step maps
  `B ↦ 2B + ℓ·δ·(ω−1)·B_err + 1` (the `+1` is the BGV addition carry of [KPZ21, §2.2.1]).
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing Bootstrapping

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)]

/-- **Algorithm** ([GV23, §5.2]). One step `ct ↦ ct + τ_{N/2^i+1}(ct)` with key `ksk`. -/
noncomputable def homSelStep (ω ℓ i : ℕ) (h : 2 ^ (i + 1) ∣ N) (ksk : Fin ℓ → Ct Q N)
    (ct : Ct Q N) : Ct Q N :=
  add ct (homAut ω ℓ (selExp N i) (selExp_odd h) ksk ct)

/-- **Algorithm** ([GV23, §5.2]). The loop for `i = 0, …, r − 1`; `ksk i` is the key
`τ_{N/2^i+1}(s) → s`. -/
noncomputable def homCoeffSelect (ω ℓ : ℕ) (ksk : ℕ → Fin ℓ → Ct Q N) :
    (r : ℕ) → 2 ^ r ∣ N → Ct Q N → Ct Q N
  | 0, _, ct => ct
  | r + 1, h, ct =>
      homSelStep ω ℓ r h (ksk r)
        (homCoeffSelect ω ℓ ksk r (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) h) ct)

omit [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- `gcd(N/2^i + 1, N) = 1` when `2^{i+1} ∣ N`. -/
lemma selExp_coprime {i : ℕ} (h : 2 ^ (i + 1) ∣ N) : (selExp N i).Coprime N := by
  obtain ⟨c, hc⟩ := h
  have hM : N / 2 ^ i = 2 * c := by
    rw [hc, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have hN : N = 2 ^ i * (N / 2 ^ i) := by rw [hM, hc, pow_succ, mul_assoc]
  rw [selExp]
  conv_rhs => rw [hN]
  refine Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ?_)) (by simp)
  rw [hM]; exact even_two_mul c |>.add_one

/-- Noise after `r` steps: `B_0 = B`, `B_{i+1} = 2B_i + K + 1` with `K` the key-switching
noise. -/
def selNoise (K B : ℕ) : ℕ → ℕ
  | 0 => B
  | r + 1 => 2 * selNoise K B r + K + 1

/-- **Theorem** ([GV23, §5.2] on BGV ciphertexts). If `ct` encrypts `m` under `s` with noise
`B` and each `ksk i` is a key-switching key `τ_{N/2^i+1}(s) → s` ([KPZ21, App. B.1.1]), then
`homCoeffSelect r ct` encrypts `coeffSelect r m` under `s` with noise `selNoise K B r`,
`K = ℓ·δ·(ω−1)·B_err`. The plaintext modulus `t` must be odd (as `p^r` in [GV23]). -/
theorem homCoeffSelect_encrypts (ht : Odd t) {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ)
    (hω : Q ≤ ω ^ ℓ) (hω0 : 0 < ω) {s : Rq Q N} {a e : ℕ → Fin ℓ → Rq Q N}
    (he : ∀ i j, infNorm (e i j) ≤ Berr) {ksk : ℕ → Fin ℓ → Ct Q N}
    (hksk : ∀ i (hi : 2 ^ (i + 1) ∣ N),
      ksk i = KeySwitch.keyGen t ω ℓ (autR (selExp N i) (selExp_odd hi) s) s (a i) (e i))
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    ∀ (r : ℕ) (hr : 2 ^ r ∣ N), Encrypts t s (coeffSelect r hr m)
      (homCoeffSelect ω ℓ ksk r hr ct) (selNoise (ℓ * (δ * (ω - 1) * Berr)) B r)
  | 0, _ => h
  | r + 1, hr => by
      have ih := homCoeffSelect_encrypts ht hδ hω hω0 he hksk h r
        (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hr)
      have hcop := selExp_coprime hr
      have ha := homAut_encrypts ht hδ hω hω0 (selExp_odd hr) hcop (a := a r) (he r) ih
      rw [← hksk r hr] at ha
      have := add_encrypts ih ha
      simp only [homCoeffSelect, coeffSelect, homSelStep, selStep, selNoise]
      convert this using 2
      ring

end FheSchemes.BGV
