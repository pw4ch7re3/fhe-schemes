/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.MvPolyBound
import FheSchemes.Lattice.ApproxGCD.Defs

/-!
# DGHV: the somewhat homomorphic scheme over the integers (definitions)

[DGHV10] = van Dijk, Gentry, Halevi, Vaikuntanathan, *Fully Homomorphic Encryption over the
Integers* (ePrint 2009/616), §3.

* Parameters ([DGHV10, §3]): `γ` (bit-length of the public-key integers), `η` (bit-length
  of the secret key `p`), `ρ` (bit-length of the noise), `τ` (number of public-key
  integers), `ρ'` (secondary noise parameter used for encryption).
* `rp p z = r_p(z)`: [DGHV10, §2] "`q_p(z) = ⌊z/p⌉` and `r_p(z) = z − q_p(z)·p`. Note that
  `r_p(z) ∈ (−p/2, p/2]`" — the centered residue.
* A public key is `(x_0, x_1, …, x_τ)`; we store `x_0` separately.
* `KeyInv`: the properties of KeyGen's output that correctness uses (proved for KeyGen in
  `FheSchemes.Schemes.DGHV.Correctness`).
* `Permitted`: [DGHV10, §3.2] "a permitted circuit [is] one where for any `α ≥ 1` and any set
  of integer inputs all less than `2^{α(ρ'+2)}` in absolute value, it holds that the
  generalized circuit's output has absolute value at most `2^{α(η−4)}`". A circuit is
  represented by the integer polynomial it computes (its "generalization to the integers").
-/

namespace FheSchemes.DGHV

/-- **Definition** (`r_p(z)`, [DGHV10, §2]). -/
def rp (p : ℕ) (z : ℤ) : ℤ := centered (z : ZMod p)

/-- **Definition** (public key `pk = ⟨x_0, x_1, …, x_τ⟩`, [DGHV10, §3]). -/
structure PublicKey (τ : ℕ) where
  /-- `x_0`, the largest element, used to reduce fresh ciphertexts. -/
  x0 : ℤ
  /-- `x_1, …, x_τ`. -/
  x : Fin τ → ℤ

/-- **Definition** (what KeyGen guarantees, [DGHV10, §3 and App. A]): every `x_i` is close
to a multiple of `p` (`x_i = q_i·p + r_i`, `|r_i| < 2^ρ`), the remainder of `x_0` is even,
and `x_0 ≥ |x_i| > 0`. -/
structure KeyInv {τ : ℕ} (ρ p : ℕ) (pk : PublicKey τ) : Prop where
  x0_pos : 0 < pk.x0
  near0 : ∃ q0 r0 : ℤ, pk.x0 = q0 * p + r0 ∧ |r0| < 2 ^ ρ ∧ Even r0
  near : ∀ i, ∃ qi ri : ℤ, pk.x i = qi * p + ri ∧ |ri| < 2 ^ ρ
  le_x0 : ∀ i, |pk.x i| ≤ pk.x0

/-- **Definition** (permitted polynomial/circuit, [DGHV10, §3.2]). -/
def Permitted {t : ℕ} (ρ' η : ℕ) (f : MvPolynomial (Fin t) ℤ) : Prop :=
  ∀ α : ℝ, 1 ≤ α → ∀ x : Fin t → ℤ, (∀ i, |(x i : ℝ)| < (2 : ℝ) ^ (α * ((ρ' : ℝ) + 2))) →
    |((MvPolynomial.eval x f : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (α * ((η : ℝ) - 4))

end FheSchemes.DGHV
