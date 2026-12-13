/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Encoding.Defs

/-!
# The rounded MSD encoding of [KPZ21, §3.1]

[KPZ21, §3.1] replaces the BFV encoding `m ↦ Δ·[m]_t` (`Δ = ⌊Q/t⌋`, [FV12, §3.2]) by
"encoding `[m]_t` in the ciphertext in a more natural way as `⌊Q·[m]_t / t⌉` instead of
`Δ·[m]_t`". Decryption is unchanged (`decodeMSB`). The point of the change is that the
`r_t(Q)` term disappears from the decryption and addition noise bounds
([KPZ21, Eq. (8), (9)]); see `Lattice.Encoding.Rounded.Correctness`.
-/

namespace FheSchemes

/-- **Algorithm** (rounded MSD encoding, [KPZ21, §3.1]), as an integer:
`⌊Q·[m]_t / t⌉ ∈ ℤ`. -/
def encodeRoundInt (Q t : ℕ) (m : ZMod t) : ℤ := round ((Q : ℚ) * (centered m : ℚ) / t)

/-- **Algorithm** (rounded MSD encoding, [KPZ21, §3.1]). `m ↦ ⌊Q·[m]_t / t⌉ mod Q`. -/
def encodeRound (Q t : ℕ) (m : ZMod t) : ZMod Q := (encodeRoundInt Q t m : ZMod Q)

end FheSchemes
