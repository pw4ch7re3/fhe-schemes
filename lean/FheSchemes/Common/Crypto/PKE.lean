/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage

/-!
# Public-key encryption and IND-CPA security

The standard notion of semantic security against chosen-plaintext attacks, stated as a
concrete advantage. [FV12, §3.2] says `LPR.ES` is "semantically secure"; [BGV12, §3.1, §4.5]
discuss the security of `E` and `FHE`; IND-CPA is the formal version of these claims.

The adversary first sees the public key and outputs two messages and a state, then sees the
encryption of one of them and outputs a bit. Its advantage is the difference between the
probabilities of outputting `true` when `m₁` resp. `m₀` was encrypted.
-/

namespace FheSchemes

open PMF

/-- **Definition.** A public-key encryption scheme with randomized key generation and
encryption. -/
structure PKE (PK SK M C : Type*) where
  /-- key generation -/
  keyGen : PMF (PK × SK)
  /-- encryption -/
  enc : PK → M → PMF C

/-- **Definition.** A two-stage IND-CPA adversary with state type `σ`. -/
structure CPAAdversary (PK M C σ : Type*) where
  /-- first stage: from the public key, choose `(m₀, m₁)` and a state -/
  choose : PK → PMF (M × M × σ)
  /-- second stage: from the state and the challenge ciphertext, output a bit -/
  guess : σ → C → PMF Bool

variable {PK SK M C σ : Type*}

/-- **Definition.** The IND-CPA experiment with challenge bit `b`; returns the adversary's
output bit. -/
noncomputable def cpaExp (E : PKE PK SK M C) (A : CPAAdversary PK M C σ) (b : Bool) : PMF Bool :=
  E.keyGen.bind fun k =>
    (A.choose k.1).bind fun ch =>
      (E.enc k.1 (if b then ch.2.1 else ch.1)).bind fun c => A.guess ch.2.2 c

/-- **Definition** (IND-CPA advantage). -/
noncomputable def cpaAdv (E : PKE PK SK M C) (A : CPAAdversary PK M C σ) : ℝ :=
  |probTrue (cpaExp E A false) - probTrue (cpaExp E A true)|

end FheSchemes
