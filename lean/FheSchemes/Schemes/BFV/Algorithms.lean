/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Defs
import FheSchemes.Lattice.PubKeyRLWE.Algorithms

/-!
# BFV algorithms

* `keyGen` : `pk = ([a·s + e]_Q, -a)` ([KPZ21, §2.2.2]);
* `enc` : `ct = ([⌊Q·[m]_t/t⌉ + u·pk₀ + e₀]_Q, [u·pk₁ + e₁]_Q)` ([KPZ21, §3.1]);
* `encFV12` : the original encryption with `Δ·[m]_t` ([KPZ21, §2.2.2], [FV12, §3.2]);
* `dec` : `[⌊(t/Q)·[c₀ + c₁·s]_Q⌉]_t` ([KPZ21, §2.2.2]; unchanged in [KPZ21, §3.1]);
* `add` : componentwise addition ([KPZ21, §2.2.2]).
-/

namespace FheSchemes.BFV

variable {Q t N : ℕ} [NeZero N]

/-- **Algorithm** (BFV public key, [KPZ21, §2.2.2]). -/
noncomputable def keyGen (s a e : Rq Q N) : Ct Q N := PubKeyRLWE.keyGen 1 s a e

/-- **Algorithm** (improved BFV encryption, [KPZ21, §3.1]). -/
noncomputable def enc (pk : Ct Q N) (m : Rq t N) (u e₀ e₁ : Rq Q N) : Ct Q N :=
  PubKeyRLWE.enc 1 pk (encodeRoundPoly Q m) u e₀ e₁

/-- **Algorithm** (original BFV encryption, [FV12, §3.2] as in [KPZ21, §2.2.2]). -/
noncomputable def encFV12 (pk : Ct Q N) (m : Rq t N) (u e₀ e₁ : Rq Q N) : Ct Q N :=
  PubKeyRLWE.enc 1 pk (encodeScalePoly Q m) u e₀ e₁

/-- **Algorithm** (BFV decryption, [KPZ21, §2.2.2]). -/
noncomputable def dec (t : ℕ) (s : Rq Q N) (ct : Ct Q N) : Rq t N :=
  decodeMSBPoly t (PubKeyRLWE.eval s ct)

/-- **Algorithm** (homomorphic addition, [KPZ21, §2.2.2]). -/
noncomputable def add (ct ct' : Ct Q N) : Ct Q N := PubKeyRLWE.add ct ct'

end FheSchemes.BFV
