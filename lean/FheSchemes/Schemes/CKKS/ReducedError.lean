/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Correctness

/-!
# Reduced-error CKKS: rescale before multiplying ([KPP22, §3.2])

[KPP22, §3.2]: "the rescaling operation does not necessarily need to be done right after the
multiplication, and instead can be done right before the next multiplication"; "we can
redefine the multiplication `Mult'` as a combination of rescaling operations and
multiplication: `ct_mult' = Mult'(ct₁, ct₂) = Mult(Rescale(ct₁, Δ), Rescale(ct₂, Δ))`".
Fresh messages are encrypted with scaling factor `Δ²`, so encryption and key-switching noise
(`B_clean`, `B_ks`) are divided by `Δ` before they meet the message, while the rescaling
rounding (`B_scale`) is introduced once, after all additions.

This refines the CKKS17 root (`CKKS.Correctness`): `mult'_valid` is `rescale_valid` twice
followed by `mult_valid`, with `r = q'/q` (`= 1/Δ` when `q = Δ·q'`):
the message becomes `(r·m₁)(r·m₂)` and the noise is
`ν₁'B₂' + ν₂'B₁' + B₁'B₂' + B_mult` with `ν_i' = r·ν_i`, `B_i' = r·B_i + B_scale`
(the paper's `f_mult'`, [KPP22, §3.2], in worst-case form).
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- `(r : S)` for `r : ℝ`. -/
local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

/-- **Algorithm** (`Mult'`, [KPP22, §3.2]). Rescale both inputs from `q` to `q'`, then multiply
at level `q'`. -/
noncomputable def mult' {q q' : ℕ} (P : ℕ) (evk : Ct (P * q') N) (c c' : Ct q N) : Ct q' N :=
  mult P evk (rescale q q' c) (rescale q q' c')

/-- **Theorem** (noise of `Mult'`, [KPP22, §3.2]). -/
theorem mult'_valid {q q' P : ℕ} [NeZero q] [NeZero q'] [NeZero P] [Fact (1 < q')]
    [Fact (1 < P * q')] {S E' : NegacyclicRing ℤ N} {h Be : ℝ} (hS : canNorm S ≤ h)
    (hE' : canNorm E' ≤ Be) (a' : Rq (P * q') N) {c c' : Ct q N} {m m' : NegacyclicRing ℝ N}
    {ν ν' B B' : ℝ} (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (mult' P (evkGen P ((π (P * q')) S) a' ((π (P * q')) E')) c c')
      ((⟪(q' : ℝ) / q⟫ * m) * (⟪(q' : ℝ) / q⟫ * m'))
      (((q' : ℝ) / q * ν) * ((q' : ℝ) / q * ν'))
      (((q' : ℝ) / q * ν) * ((q' : ℝ) / q * B' + N * (1 / 2) * (1 + h))
        + ((q' : ℝ) / q * ν') * ((q' : ℝ) / q * B + N * (1 / 2) * (1 + h))
        + ((q' : ℝ) / q * B + N * (1 / 2) * (1 + h)) * ((q' : ℝ) / q * B' + N * (1 / 2) * (1 + h))
        + ((P : ℝ)⁻¹ * q' * (N * (1 / 2) * Be) + N * (1 / 2) * (1 + h))) :=
  mult_valid hS hE' a' (rescale_valid (q' := q') hS hc) (rescale_valid (q' := q') hS hc')

end FheSchemes.CKKS
