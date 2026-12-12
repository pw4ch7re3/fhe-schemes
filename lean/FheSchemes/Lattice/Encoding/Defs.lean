/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Centered
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# Plaintext encodings into `ℤ_q`

Lattice-based FHE schemes place a plaintext `m ∈ ℤ_t` inside `ℤ_q` in one of two ways.

* **MSB encoding** (scaled by `Δ = ⌊q/t⌋`): `m ↦ Δ·m`, decoded by `[⌊t·[x]_q / q⌉]_t`.
  This is the encoding of `LPR.ES` in [FV12, §3.2] (`LPR.ES.Encrypt` adds `Δ·m`,
  `LPR.ES.Decrypt` outputs `[⌊t·[c₀ + c₁·s]_q / q⌉]_t`). Regev's cryptosystem
  [Reg05, §5] is the case `t = 2`, `Δ = ⌊p/2⌋` ("decrypt to 0 iff `b - ⟨a,s⟩` is closer
  to 0 than to `⌊p/2⌋`").
* **LSB encoding**: noise is a multiple of `t` and `m` sits in the low digits,
  decoded by `[[x]_q]_t`. This is `E.Dec` of [BGV12, §3.1] (`m ← [[⟨c, s⟩]_q]_2`, so
  `t = 2`); [BGV12, §2.3] notes that `(a, ⟨a,s⟩ + t·e)` is pseudorandom for any `t`
  coprime to `q`, which is what allows general `t`.

## Modelling choices

* [FV12, §2.1] treats `ℤ_q` as the *set* `(-q/2, q/2]` of integers; we use the ring
  `ZMod q` and recover the representative with `centered`. [BGV12, §2] uses `R_q = R/qR`,
  as we do.
* Decoders return an element of `ZMod t` rather than the representative `[·]_t`;
  the two carry the same information.
* `encodeMSB` lifts `m ∈ ℤ_t` to its centered representative in `(-t/2, t/2]`, because
  [FV12, §3.2] takes `m ∈ R_t` with coefficients in `ℤ_t = (-t/2, t/2]` (§2.1).
-/

namespace FheSchemes

/-- **Definition** ([FV12, §3.2]). `Δ = ⌊q/t⌋`. -/
def scale (q t : ℕ) : ℕ := q / t

/-- **Definition** ([FV12, §3.2]). `r_t(q) = q mod t`, so that `q = Δ·t + r_t(q)`. -/
def scaleRem (q t : ℕ) : ℕ := q % t

/-- `q = Δ·t + r_t(q)` ([FV12, §3.2]). -/
lemma scale_mul_add_scaleRem (q t : ℕ) : t * scale q t + scaleRem q t = q :=
  Nat.div_add_mod q t

/-- **Algorithm** (MSB encoding, [FV12, §3.2]). `m ↦ Δ·[m]_t ∈ ℤ_q`. -/
def encodeMSB (q t : ℕ) (m : ZMod t) : ZMod q := ((scale q t * centered m : ℤ) : ZMod q)

/-- **Algorithm** (MSB decoding, [FV12, §3.2] `LPR.ES.Decrypt`). `x ↦ ⌊t·[x]_q / q⌉ mod t`. -/
def decodeMSB (q t : ℕ) (x : ZMod q) : ZMod t :=
  ((round ((t : ℚ) * (centered x : ℚ) / q) : ℤ) : ZMod t)

/-- **Algorithm** (LSB decoding, [BGV12, §3.1] `E.Dec`). `x ↦ [x]_q mod t`. -/
def decodeLSB (q t : ℕ) (x : ZMod q) : ZMod t := ((centered x : ℤ) : ZMod t)

end FheSchemes
