/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWE.Defs
import FheSchemes.Lattice.Encoding.Defs

/-!
# Secret-key LWE encryption (MSB and LSB variants)

Coins are explicit (see `FheSchemes.Lattice.LWE.Defs`).

* `encMSB` / `decMSB` : `Enc_s(m; a, e) = (a, ⟨a,s⟩ + e + Δ·m)`, decrypted by MSB decoding of the
  phase. Secret-key form of Regev's cryptosystem [Reg05, §5] (there `t = 2` and the
  ciphertext is a subset sum of public-key samples) and of `LPR.ES` [FV12, §3.2].
* `encLSB` / `decLSB` : `Enc_s(m; a, e) = (a, ⟨a,s⟩ + t·e + m)`, decrypted by `[[φ]_q]_t`:
  the LWE case (`R = ℤ`) of [BGV12, §3.1] (`E.Dec`), with the message encrypted as in
  [BGV12, §2.3] "`(a, ⟨a,s⟩ + 2e + m)`".

*Assumption.* Public-key encryption (subset sums of public samples, [Reg05, §5],
[BGV12, §3.1] `E.Enc`) is not formalized here; its output is again of the form above with
a larger error, so the correctness theorems apply to it once that error is bounded.
-/

namespace FheSchemes.LWE

variable {n q : ℕ}

/-- **Algorithm** (MSB encryption). -/
def encMSB (t : ℕ) (s : Secret n q) (m : ZMod t) (a : Fin n → ZMod q) (e : ℤ) :
    Ciphertext n q :=
  ⟨a, a ⬝ᵥ s + e + encodeMSB q t m⟩

/-- **Algorithm** (MSB decryption). -/
def decMSB (t : ℕ) (s : Secret n q) (c : Ciphertext n q) : ZMod t :=
  decodeMSB q t (phase s c)

/-- **Algorithm** (LSB encryption). The plaintext is lifted to `[0, t)`. -/
def encLSB (t : ℕ) (s : Secret n q) (m : ZMod t) (a : Fin n → ZMod q) (e : ℤ) :
    Ciphertext n q :=
  ⟨a, a ⬝ᵥ s + ((t * e + m.val : ℤ) : ZMod q)⟩

/-- **Algorithm** (LSB decryption). -/
def decLSB (t : ℕ) (s : Secret n q) (c : Ciphertext n q) : ZMod t :=
  decodeLSB q t (phase s c)

/-- **Definition** (noise of an MSB ciphertext). `v = [φ_s(c) - Δ·m]_q`. -/
def noiseMSB (t : ℕ) (s : Secret n q) (m : ZMod t) (c : Ciphertext n q) : ℤ :=
  centered (phase s c - encodeMSB q t m)

end FheSchemes.LWE
