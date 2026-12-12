/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PubKeyRLWE.Defs
import FheSchemes.Lattice.PolyEncoding.Defs

/-!
# BGV: ciphertexts and noise

BGV in the RLWE form of [KPZ21, §2.2.1] (the formalization target; [BGV12, §3] is the root,
in the more general GLWE form). The message sits in the least significant digits:
`ct(s) = [m]_t + t·v (mod Q)`.

Since `t` need not be invertible in `ℤ_Q` in our statements, the noise `v` is a witness
rather than a function of the ciphertext.
-/

namespace FheSchemes.BGV

open PubKeyRLWE

variable {Q t N : ℕ} [NeZero N]

/-- **Definition** (BGV ciphertext, [KPZ21, §2.2.1]). -/
abbrev Ct (Q N : ℕ) := PubKeyRLWE.Ct Q N

/-- **Definition** (noise, [KPZ21, §2.2.1, Eq. (1)]). `ct` encrypts `m` under `s` with noise
at most `B`: `ct(s) = [m]_t + t·v (mod Q)` for some `v` with `‖v‖_∞ ≤ B`. -/
def Encrypts (t : ℕ) (s : Rq Q N) (m : Rq t N) (ct : Ct Q N) (B : ℕ) : Prop :=
  ∃ v : Rq Q N, eval s ct = liftCentered Q m + (t : Rq Q N) * v ∧ Rq.infNorm v ≤ B

/-- **Definition** (degree-2 ciphertexts, [KPZ21, §2.2.1]). Same as `Encrypts` with
`ct(s) = d₀ + d₁·s + d₂·s²`. -/
def Encrypts2 (t : ℕ) (s : Rq Q N) (m : Rq t N) (ct : Ct2 Q N) (B : ℕ) : Prop :=
  ∃ v : Rq Q N, eval2 s ct = liftCentered Q m + (t : Rq Q N) * v ∧ Rq.infNorm v ≤ B

end FheSchemes.BGV
