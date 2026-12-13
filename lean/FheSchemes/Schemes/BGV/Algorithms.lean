/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Defs
import FheSchemes.Lattice.PubKeyRLWE.Algorithms

/-!
# BGV algorithms ([KPZ21, §2.2.1])

* `keyGen` : `pk = ([a·s + t·e]_Q, -a)`;
* `enc` : `ct = ([[m]_t + u·pk₀ + t·e₀]_Q, [u·pk₁ + t·e₁]_Q)`;
* `dec` : `[[c₀ + c₁·s]_Q]_t`;
* `add` : componentwise addition;
* `mul`, `dec2` : tensoring into a degree-2 ciphertext and its decryption.

These are the RLWE (`n = 1`) instances of `E.PublicKeyGen`, `E.Enc`, `E.Dec` of
[BGV12, §3.1] with plaintext modulus `t` instead of `2` ([BGV12, §3.1]: "larger plaintext
spaces are certainly possible"), and with encryption randomness `(u, e₀, e₁)` as in
[KPZ21, §2.2.1] rather than `r ← R_2^N`.
-/

namespace FheSchemes.BGV

variable {Q t N : ℕ} [NeZero N]

/-- **Algorithm** (BGV public key, [KPZ21, §2.2.1]). -/
noncomputable def keyGen (t : ℕ) (s a e : Rq Q N) : Ct Q N := PubKeyRLWE.keyGen t s a e

/-- **Algorithm** (BGV encryption, [KPZ21, §2.2.1]). -/
noncomputable def enc (pk : Ct Q N) (m : Rq t N) (u e₀ e₁ : Rq Q N) : Ct Q N :=
  PubKeyRLWE.enc t pk (liftCentered Q m) u e₀ e₁

/-- **Algorithm** (BGV decryption, [KPZ21, §2.2.1]). -/
noncomputable def dec (t : ℕ) (s : Rq Q N) (ct : Ct Q N) : Rq t N :=
  decodeLSBPoly t (PubKeyRLWE.eval s ct)

/-- **Algorithm** (homomorphic addition, [KPZ21, §2.2.1]). -/
noncomputable def add (ct ct' : Ct Q N) : Ct Q N := PubKeyRLWE.add ct ct'

/-- **Algorithm** (homomorphic multiplication before relinearization, [KPZ21, §2.2.1]).
`ct_mult = ([c₀c₀']_Q, [c₀c₁' + c₁c₀']_Q, [c₁c₁']_Q)`. -/
noncomputable def mul (ct ct' : Ct Q N) : PubKeyRLWE.Ct2 Q N := PubKeyRLWE.tensor ct ct'

/-- **Algorithm** (decryption of a degree-2 ciphertext). `[[d₀ + d₁·s + d₂·s²]_Q]_t`. -/
noncomputable def dec2 (t : ℕ) (s : Rq Q N) (ct : PubKeyRLWE.Ct2 Q N) : Rq t N :=
  decodeLSBPoly t (PubKeyRLWE.eval2 s ct)

end FheSchemes.BGV
