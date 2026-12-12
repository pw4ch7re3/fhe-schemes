/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PubKeyRLWE.Algorithms
import FheSchemes.Lattice.Decomp.Defs

/-!
# Key switching and relinearization (Brakerski–Vaikuntanathan variant)

[KPZ21, Appendix B.1.1] (the RLWE form of [BGV12, §3.2] `SwitchKeyGen` / `SwitchKey`):
with the base-`ω` decomposition `D_{ω,Q}` and powers `P_{ω,Q}` ([BGV12, §3.2] `BitDecomp`,
`Powersof2`; `Lattice.Decomp`), the key-switching key from `s_A` to `s_B` is

  `ks_{A→B} = ([P_{ω,Q}(s_A) + a⃗·s_B + t·e⃗]_Q, -a⃗) ∈ R_Q^ℓ × R_Q^ℓ`,

and a ciphertext `(c₀, c₁)` under `s_A` becomes
`(c₀ + ⟨D_{ω,Q}(c₁), ks₀⟩, ⟨D_{ω,Q}(c₁), ks₁⟩)` under `s_B`.

The error scaling `τ` is `t` for BGV ([KPZ21, App. B]: "we detail them for BGV") and `1`
for BFV. Relinearization ([KPZ21, Remark 2.1]) is key switching of the `s²`-component of
a degree-2 ciphertext from `s_A = s²` to `s_B = s`.

*Deviation.* `Lattice.Decomp.digits` uses unsigned digits in `[0, ω)`, so our noise bound
has `ω - 1` where [KPZ21] (with balanced digits) has `ω/2`.
-/

namespace FheSchemes.KeySwitch

open PubKeyRLWE Decomp

variable {Q N : ℕ} [NeZero N]

/-- **Algorithm** (key-switching key, [KPZ21, App. B.1.1], [BGV12, §3.2] `SwitchKeyGen`).
`ks_j = ([ω^j·s_A + a_j·s_B + τ·e_j]_Q, -a_j)`. -/
noncomputable def keyGen (τ B ℓ : ℕ) (sA sB : Rq Q N) (a e : Fin ℓ → Rq Q N) : Fin ℓ → Ct Q N :=
  fun j => ⟨powers B ℓ sA j + a j * sB + (τ : Rq Q N) * e j, -a j⟩

/-- **Algorithm** (`(⟨D(c), ks₀⟩, ⟨D(c), ks₁⟩)`, the common step of key switching and
relinearization). -/
noncomputable def switchPoly (B ℓ : ℕ) (ks : Fin ℓ → Ct Q N) (c : Rq Q N) : Ct Q N :=
  ⟨∑ j, digits B ℓ c j * (ks j).c0, ∑ j, digits B ℓ c j * (ks j).c1⟩

/-- **Algorithm** (key switching, [KPZ21, App. B.1.1], [BGV12, §3.2] `SwitchKey`). -/
noncomputable def keySwitch (B ℓ : ℕ) (ks : Fin ℓ → Ct Q N) (ct : Ct Q N) : Ct Q N :=
  ⟨ct.c0 + (switchPoly B ℓ ks ct.c1).c0, (switchPoly B ℓ ks ct.c1).c1⟩

/-- **Algorithm** (relinearization, [KPZ21, Remark 2.1]: key switching of the `s²` part).
`(d₀, d₁, d₂) ↦ (d₀ + ⟨D(d₂), ks₀⟩, d₁ + ⟨D(d₂), ks₁⟩)`. -/
noncomputable def relin (B ℓ : ℕ) (ks : Fin ℓ → Ct Q N) (ct : Ct2 Q N) : Ct Q N :=
  ⟨ct.d0 + (switchPoly B ℓ ks ct.d2).c0, ct.d1 + (switchPoly B ℓ ks ct.d2).c1⟩

/-- **Definition** (key-switching noise, [KPZ21, App. B.1.1]). `v_BV = ⟨D_{ω,Q}(c), e⃗⟩`. -/
noncomputable def ksNoise (B ℓ : ℕ) (c : Rq Q N) (e : Fin ℓ → Rq Q N) : Rq Q N :=
  ∑ j, digits B ℓ c j * e j

end FheSchemes.KeySwitch
