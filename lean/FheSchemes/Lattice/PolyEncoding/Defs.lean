/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.InfNorm
import FheSchemes.Lattice.Encoding.Rounded.Defs

/-!
# Plaintext encodings `R_t → R_Q` and decodings `R_Q → R_t`

The plaintext space of BGV and BFV is `R_t = ℤ_t[X]/(X^N+1)` ([KPZ21, §2.1]: "both share the
same plaintext space `R_t` for some integer `t > 1`"). The scalar encodings of
`Lattice.Encoding` are applied coefficientwise:

* `liftCentered` : `m ↦ [m]_t ∈ R_Q`, the LSD encoding of BGV ([KPZ21, §2.2.1]);
* `encodeScalePoly` : `m ↦ Δ·[m]_t`, the MSD encoding of [FV12, §3.2] / [KPZ21, §2.2.2];
* `encodeRoundPoly` : `m ↦ ⌊Q·[m]_t/t⌉`, the rounded MSD encoding of [KPZ21, §3.1];
* `decodeLSBPoly` : `x ↦ [[x]_Q]_t` (BGV decryption, [KPZ21, §2.2.1]);
* `decodeMSBPoly` : `x ↦ [⌊t·[x]_Q/Q⌉]_t` (BFV decryption, [KPZ21, §2.2.2], [FV12, §3.2]).
-/

namespace FheSchemes

open NegacyclicRing

variable {t N : ℕ} [NeZero N]

/-- **Algorithm** (`[m]_t` as an element of `R_Q`, [KPZ21, §2.2.1]). -/
noncomputable def liftCentered (Q : ℕ) (m : Rq t N) : Rq Q N :=
  ofCoeffs fun i => ((centered (coeff m i) : ℤ) : ZMod Q)

/-- **Algorithm** (MSD encoding `Δ·[m]_t`, [FV12, §3.2], [KPZ21, §2.2.2]). -/
noncomputable def encodeScalePoly (Q : ℕ) (m : Rq t N) : Rq Q N :=
  ofCoeffs fun i => encodeMSB Q t (coeff m i)

/-- **Algorithm** (rounded MSD encoding `⌊Q·[m]_t/t⌉`, [KPZ21, §3.1]). -/
noncomputable def encodeRoundPoly (Q : ℕ) (m : Rq t N) : Rq Q N :=
  ofCoeffs fun i => encodeRound Q t (coeff m i)

/-- **Algorithm** (LSD decoding `[[x]_Q]_t`, [KPZ21, §2.2.1]). -/
noncomputable def decodeLSBPoly {Q : ℕ} (t : ℕ) (x : Rq Q N) : Rq t N :=
  ofCoeffs fun i => decodeLSB Q t (coeff x i)

/-- **Algorithm** (MSD decoding `[⌊t·[x]_Q/Q⌉]_t`, [KPZ21, §2.2.2], [FV12, §3.2]). -/
noncomputable def decodeMSBPoly {Q : ℕ} (t : ℕ) (x : Rq Q N) : Rq t N :=
  ofCoeffs fun i => decodeMSB Q t (coeff x i)

end FheSchemes
