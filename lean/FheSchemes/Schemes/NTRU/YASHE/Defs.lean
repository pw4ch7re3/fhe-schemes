/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.DSPR
import FheSchemes.Lattice.Decomp.IntLift
import FheSchemes.Lattice.RLWE.Algorithms
import FheSchemes.Lattice.Encoding.Correctness

/-!
# YASHE: scale-invariant NTRU ([LN14, §2.4], the practical variant of [BLLN13])

The scheme as stated by Lepoint and Naehrig ([LN14, §2.4]), over `R = ℤ[X]/(X^N+1)`:

* `KeyGen`: `f', g ← χ_key`, `f = [t f' + 1]_q` (resample until invertible),
  `h = [t g f⁻¹]_q`; `e, s ← χ_err^{ℓ_{w,q}}`, `γ = [PowersOf_{w,q}(f) + e + h·s]_q`;
* `Encrypt(h, m)`: `s, e ← χ_err`, `c = [Δ[m]_t + e + h s]_q`;
* `Decrypt(f, c)`: `m = [⌊t/q · [f c]_q⌉]_t`;
* `Add(c₁, c₂) = [c₁ + c₂]_q`;
* `KeySwitch(c̃, evk) = [⟨WordDecomp_{w,q}(c̃), evk⟩]_q`.

[LN14, §3.3]: the inherent noise of `c` is `v ∈ R` with `f c = Δ[m]_t + v (mod q)`; this is
`IsCt f c m V` below (with `‖v‖_∞ ≤ V`).

## Modelling choices

* Coins are explicit; invertibility of `f` modulo `q` is a hypothesis of the theorems.
* `Δ[m]_t` is `RLWE.encodeMSBPoly t m` (`Δ = ⌊q/t⌋`, `[m]_t` centered).
* `WordDecomp_{w,q}` uses the unsigned digits of `Decomp.digits` (coefficients in `[0, w)`)
  instead of the paper's balanced digits in `(-w/2, w/2]`; `ℓ` with `q ≤ w^ℓ` plays the role
  of `ℓ_{w,q} = ⌊log_w q⌋ + 1`. Only the digit bound (`w - 1` instead of `w/2`) changes.
* `Mult` (`c̃_mult = [⌊t/q · c₁c₂⌉]_q` followed by `KeySwitch`) is not formalized yet; its
  key-switching half is (`keySwitch` with `IsCt (f·f)` as input).
-/

namespace FheSchemes.NTRU.YASHE

open NegacyclicRing NTRU RLWE

variable {q N : ℕ} [NeZero N]

/-- **Definition** ([LN14, §2.4] `KeyGen`). The secret key `f = t f' + 1 ∈ R`. -/
noncomputable def secretKey (t : ℕ) (f' : Rz N) : Rz N := (t : Rz N) * f' + 1

/-- **Definition** ([LN14, §2.4] `KeyGen`). The public key `h = [t g f⁻¹]_q`. -/
noncomputable def publicKey (q t : ℕ) (f' g : Rz N) : Rq q N :=
  red q ((t : Rz N) * g) * Ring.inverse (red q (secretKey t f'))

/-- **Definition** ([LN14, §2.4] `KeyGen`). `γ = [PowersOf_{w,q}(f) + e + h·s]_q`. -/
noncomputable def evalKey (w ℓ : ℕ) (h : Rq q N) (f : Rz N) (e s : Fin ℓ → Rz N) :
    Fin ℓ → Rq q N := fun j =>
  Decomp.powers w ℓ (red q f) j + red q (e j) + h * red q (s j)

/-- **Algorithm** ([LN14, §2.4] `Encrypt`). `c = [Δ[m]_t + e + h s]_q`. -/
noncomputable def enc (t : ℕ) (h : Rq q N) (m : Fin N → ZMod t) (s e : Rz N) : Rq q N :=
  encodeMSBPoly t m + red q e + h * red q s

/-- **Algorithm** ([LN14, §2.4] `Decrypt`). `m = [⌊t/q · [f c]_q⌉]_t`, coefficient-wise. -/
noncomputable def dec (t : ℕ) (f : Rz N) (c : Rq q N) : Fin N → ZMod t := fun i =>
  decodeMSB q t (coeff (red q f * c) i)

/-- **Algorithm** ([LN14, §2.4] `Add`). -/
noncomputable def add (c c' : Rq q N) : Rq q N := c + c'

/-- **Algorithm** ([LN14, §2.4] `KeySwitch`). `[⟨WordDecomp_{w,q}(c̃), evk⟩]_q`. -/
noncomputable def keySwitch {w ℓ : ℕ} (evk : Fin ℓ → Rq q N) (c : Rq q N) : Rq q N :=
  ∑ j, Decomp.digits w ℓ c j * evk j

/-- **Definition** (inherent noise, [LN14, §3.3]). `F c = Δ[m]_t + v (mod q)` with
`‖v‖_∞ ≤ V`. -/
def IsCt (t : ℕ) (F : Rz N) (c : Rq q N) (m : Fin N → ZMod t) (V : ℤ) : Prop :=
  ∃ v : Rz N, red q F * c = encodeMSBPoly t m + red q v ∧ ∀ i, |coeff v i| ≤ V

end FheSchemes.NTRU.YASHE
