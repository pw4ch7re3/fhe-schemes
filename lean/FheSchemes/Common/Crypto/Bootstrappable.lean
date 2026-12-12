/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Homomorphic and bootstrappable encryption ([DGHV10, §2.1–2.2], after Gentry)

[DGHV10, §2.1]: "we only consider encryption schemes that are homomorphic with respect to
boolean circuits consisting of gates for addition and multiplication mod 2 ... A homomorphic
public key encryption scheme `E` has four algorithms: the usual KeyGen, Encrypt, and Decrypt,
and an additional algorithm Evaluate."

Modelling choices.
* `BitHE`: a scheme with an abstract type of circuits `Circ t` (`t` inputs) and their
  semantics `run : Circ t → (Fin t → ZMod 2) → ZMod 2`. DGHV's circuits are integer
  polynomials; others may use gate lists.
* "`(sk, pk)` output by KeyGen" is the predicate `Valid pk sk`; Encrypt takes explicit coins.
* Sizes (Definition 2.4) are a function `size : Ct → ℕ`.
* Decryption "implemented by a circuit" (Definition 2.5) is a `DecCircuit`: a bit encoding
  of secret keys (`ℓ` bits) and ciphertexts (`n` bits) and two circuits on `ℓ + n + n`
  inputs that decrypt two ciphertexts and add or multiply the results.

Definitions:
* `CorrectFor` — **Definition 2.2** (correct homomorphic decryption for a circuit),
* `HomomorphicFor` — **Definition 2.3**,
* `Compact` — **Definition 2.4**,
* `DecCircuit` — **Definition 2.5** (augmented decryption circuits `D_E`),
* `Bootstrappable` — **Definition 2.6** (`D_E ⊆ C_E`).
-/

namespace FheSchemes.Bootstrap

/-- **Definition** (homomorphic bit encryption scheme, [DGHV10, §2.1]). -/
structure BitHE where
  /-- Public keys. -/
  PK : Type
  /-- Secret keys. -/
  SK : Type
  /-- Ciphertexts. -/
  Ct : Type
  /-- Encryption coins. -/
  Coins : Type
  /-- Circuits with `t` inputs. -/
  Circ : ℕ → Type
  /-- The boolean function a circuit computes. -/
  run : {t : ℕ} → Circ t → (Fin t → ZMod 2) → ZMod 2
  /-- `(sk, pk)` can be output by KeyGen. -/
  Valid : PK → SK → Prop
  /-- Encrypt. -/
  enc : PK → ZMod 2 → Coins → Ct
  /-- Decrypt. -/
  dec : SK → Ct → ZMod 2
  /-- Evaluate. -/
  eval : PK → {t : ℕ} → Circ t → (Fin t → Ct) → Ct

variable (E : BitHE)

/-- **Definition 2.2** (correct homomorphic decryption, [DGHV10, §2.1]): "for any key-pair
`(sk, pk)` output by KeyGen, any `t` plaintext bits `m_1, …, m_t`, and any ciphertexts
`c_i ← Encrypt(pk, m_i)`, `Decrypt(sk, Evaluate(pk, C, c⃗)) = C(m_1, …, m_t)`". -/
def BitHE.CorrectFor {t : ℕ} (C : E.Circ t) : Prop :=
  ∀ pk sk, E.Valid pk sk → ∀ (m : Fin t → ZMod 2) (r : Fin t → E.Coins),
    E.dec sk (E.eval pk C fun i => E.enc pk (m i) (r i)) = E.run C m

/-- **Definition 2.3** (homomorphic for a class `𝒞` of circuits). -/
def BitHE.HomomorphicFor (𝒞 : ∀ t, Set (E.Circ t)) : Prop :=
  ∀ t, ∀ C ∈ 𝒞 t, E.CorrectFor C

/-- **Definition 2.4** (compact): Evaluate's output has at most `b` bits, whatever the
circuit. -/
def BitHE.Compact (size : E.Ct → ℕ) (b : ℕ) : Prop :=
  ∀ pk sk, E.Valid pk sk → ∀ {t : ℕ} (C : E.Circ t) (c : Fin t → E.Ct), size (E.eval pk C c) ≤ b

/-- **Definition 2.5** (augmented decryption circuits, [DGHV10, §2.2]): with secret keys
encoded in `ℓ` bits and ciphertexts in `n` bits, `Dadd` and `Dmul` "take as input a secret
key and two ciphertexts: one circuit decrypts both ciphertexts and adds the resulting
plaintext bits mod 2, the other ... multiplies". -/
structure DecCircuit where
  /-- Bit length of secret keys. -/
  ℓ : ℕ
  /-- Bit length of ciphertexts. -/
  n : ℕ
  /-- Bit encoding of secret keys. -/
  skBits : E.SK → Fin ℓ → ZMod 2
  /-- Bit encoding of ciphertexts. -/
  ctBits : E.Ct → Fin n → ZMod 2
  /-- Decrypt-then-add. -/
  Dadd : E.Circ (ℓ + n + n)
  /-- Decrypt-then-multiply. -/
  Dmul : E.Circ (ℓ + n + n)
  run_Dadd : ∀ sk c₁ c₂, E.run Dadd (Fin.append (Fin.append (skBits sk) (ctBits c₁)) (ctBits c₂)) =
    E.dec sk c₁ + E.dec sk c₂
  run_Dmul : ∀ sk c₁ c₂, E.run Dmul (Fin.append (Fin.append (skBits sk) (ctBits c₁)) (ctBits c₂)) =
    E.dec sk c₁ * E.dec sk c₂

/-- **Definition 2.6** (bootstrappable, [DGHV10, §2.2]): "`D_E(λ) ⊆ C_E(λ)`", i.e. `E` is
correct for both augmented decryption circuits. -/
def Bootstrappable (D : DecCircuit E) : Prop := E.CorrectFor D.Dadd ∧ E.CorrectFor D.Dmul

lemma bootstrappable_iff_homomorphicFor (D : DecCircuit E) :
    Bootstrappable E D ↔ E.HomomorphicFor fun t => {C | ∃ h : t = D.ℓ + D.n + D.n,
      h ▸ C = D.Dadd ∨ h ▸ C = D.Dmul} := by
  constructor
  · rintro ⟨ha, hm⟩ t C ⟨h, hC⟩
    subst h
    rcases hC with rfl | rfl
    · exact ha
    · exact hm
  · intro h
    exact ⟨h _ _ ⟨rfl, Or.inl rfl⟩, h _ _ ⟨rfl, Or.inr rfl⟩⟩

end FheSchemes.Bootstrap
