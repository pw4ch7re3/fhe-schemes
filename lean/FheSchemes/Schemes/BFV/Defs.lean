/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PubKeyRLWE.Defs
import FheSchemes.Lattice.PolyEncoding.Defs

/-!
# BFV: ciphertexts and noise

We formalize the improved BFV of [KPZ21, §3] (the primary target, see the project plan,
§14) with the original BFV of [FV12, §3–4] (as presented in [KPZ21, §2.2.2]) as its root.
The two differ only in how the plaintext is encoded:

* [FV12, §3.2]: `ct(s) = Δ·[m]_t + v (mod Q)` with `Δ = ⌊Q/t⌋`;
* [KPZ21, §3.1]: `ct(s) = ⌊Q·[m]_t/t⌉ + v (mod Q)`.

The noise of a ciphertext is measured against the [KPZ21] encoding; `BFV.Correctness`
transfers bounds from the [FV12] encoding.
-/

namespace FheSchemes.BFV

open PubKeyRLWE

variable {Q t N : ℕ} [NeZero N]

/-- **Definition** (BFV ciphertext, [KPZ21, §2.2.2]). -/
abbrev Ct (Q N : ℕ) := PubKeyRLWE.Ct Q N

/-- **Definition** (noise, [KPZ21, §3.1]). `v = ct(s) - ⌊Q·[m]_t/t⌉ ∈ R_Q`. -/
noncomputable def noise (s : Rq Q N) (m : Rq t N) (ct : Ct Q N) : Rq Q N :=
  eval s ct - encodeRoundPoly Q m

/-- **Definition.** `ct` encrypts `m` under `s` with noise at most `B`: `‖v‖_∞ ≤ B`. -/
def Encrypts (s : Rq Q N) (m : Rq t N) (ct : Ct Q N) (B : ℕ) : Prop :=
  Rq.infNorm (noise s m ct) ≤ B

end FheSchemes.BFV
