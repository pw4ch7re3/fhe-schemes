/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Defs
import FheSchemes.Lattice.Encoding.Defs

/-!
# Secret-key RLWE encryption (MSB and LSB variants)

Plaintexts are elements of `R_t = ℤ_t[X]/(X^N+1)`, given by their coefficient vectors
`m : Fin N → ℤ_t`. Encoding and decoding act coefficientwise.

* `encMSB` / `decMSB` : `(a, a·s + e + Δ·m)`, the secret-key form of `LPR.ES` [FV12, §3.2]:
  there `ct = ([p₀·u + e₁ + Δ·m]_q, [p₁·u + e₂]_q)` and `c₀ + c₁·s = Δ·m + v`, which is our
  phase with `(c₀, c₁) = (b, -a)`.
* `encLSB` / `decLSB` : `(a, a·s + t·e + m)`, the RLWE case (`n = 1`) of [BGV12, §3.1],
  decrypted by `[[⟨c, s⟩]_q]_t`.
-/

namespace FheSchemes.RLWE

open NegacyclicRing

variable {q N : ℕ} [NeZero N]

/-- **Algorithm** (coefficientwise MSB encoding `R_t → R_q`, `m ↦ Δ·m`). -/
noncomputable def encodeMSBPoly (t : ℕ) (m : Fin N → ZMod t) : Rq q N :=
  ofCoeffs fun i => encodeMSB q t (m i)

/-- **Algorithm** (MSB encryption). -/
noncomputable def encMSB (t : ℕ) (s : Secret q N) (m : Fin N → ZMod t) (a : Rq q N)
    (e : Fin N → ℤ) : Ciphertext q N :=
  ⟨a, a * s + ofIntCoeffs e + encodeMSBPoly t m⟩

/-- **Algorithm** (MSB decryption, coefficientwise `⌊t·[φ_i]_q/q⌉ mod t`). -/
noncomputable def decMSB (t : ℕ) (s : Secret q N) (c : Ciphertext q N) : Fin N → ZMod t :=
  fun i => decodeMSB q t (coeff (phase s c) i)

/-- **Algorithm** (LSB encryption). -/
noncomputable def encLSB (t : ℕ) (s : Secret q N) (m : Fin N → ZMod t) (a : Rq q N)
    (e : Fin N → ℤ) : Ciphertext q N :=
  ⟨a, a * s + ofIntCoeffs (fun i => t * e i + (m i).val)⟩

/-- **Algorithm** (LSB decryption, coefficientwise `[φ_i]_q mod t`). -/
noncomputable def decLSB (t : ℕ) (s : Secret q N) (c : Ciphertext q N) : Fin N → ZMod t :=
  fun i => decodeLSB q t (coeff (phase s c) i)

/-- **Definition** (noise of an MSB ciphertext). `v = φ_s(c) - Δ·m ∈ R_q`; its size is
`Rq.infNorm v`. -/
noncomputable def noiseMSB (t : ℕ) (s : Secret q N) (m : Fin N → ZMod t) (c : Ciphertext q N) :
    Rq q N :=
  phase s c - encodeMSBPoly t m

end FheSchemes.RLWE
