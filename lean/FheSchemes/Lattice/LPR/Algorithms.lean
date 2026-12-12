/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LPR.Defs
import FheSchemes.Lattice.RLWE.Algorithms

/-!
# `LPR.ES` algorithms ([FV12, §3.2])

The four algorithms of `LPR.ES` as listed in [FV12, §3.2], with their random coins as
explicit arguments (see `FheSchemes.Lattice.LWE.Defs`). Small ring elements sampled from
`χ` are given by integer coefficient vectors `Fin N → ℤ`.

* `SecretKeyGen`: sample `s ← χ`, output `sk = s`.
* `PublicKeyGen(sk)`: sample `a ← R_q`, `e ← χ`, output `pk = ([-(a·s + e)]_q, a)`.
* `Encrypt(pk, m)`: for `m ∈ R_t`, sample `u, e₁, e₂ ← χ`, output
  `ct = ([p₀·u + e₁ + Δ·m]_q, [p₁·u + e₂]_q)`.
* `Decrypt(sk, ct)`: output `[⌊t·[c₀ + c₁·s]_q / q⌉]_t`.

The reductions `[·]_q` are implicit because we compute in `R_q = ZMod q [X]/(X^N+1)`.
-/

namespace FheSchemes.LPR

open NegacyclicRing RLWE

variable {q N : ℕ} [NeZero N]

/-- **Algorithm** (`LPR.ES.SecretKeyGen`, [FV12, §3.2]) with coins `s ← χ`. -/
noncomputable def secretKeyGen (s : Fin N → ℤ) : Rq q N := ofIntCoeffs s

/-- **Algorithm** (`LPR.ES.PublicKeyGen`, [FV12, §3.2]) with coins `a ← R_q`, `e ← χ`. -/
noncomputable def publicKeyGen (sk : Rq q N) (a : Rq q N) (e : Fin N → ℤ) : PublicKey q N :=
  (-(a * sk + ofIntCoeffs e), a)

/-- **Algorithm** (`LPR.ES.Encrypt`, [FV12, §3.2]) with coins `u, e₁, e₂ ← χ`. -/
noncomputable def encrypt (t : ℕ) (pk : PublicKey q N) (m : Fin N → ZMod t)
    (u e₁ e₂ : Fin N → ℤ) : Ciphertext q N :=
  (pk.1 * ofIntCoeffs u + ofIntCoeffs e₁ + encodeMSBPoly t m, pk.2 * ofIntCoeffs u + ofIntCoeffs e₂)

/-- **Algorithm** (`LPR.ES.Decrypt`, [FV12, §3.2]). -/
noncomputable def decrypt (t : ℕ) (sk : Rq q N) (ct : Ciphertext q N) : Fin N → ZMod t :=
  fun i => decodeMSB q t (coeff (phase sk ct) i)

/-- **Definition** (noise of a fresh encryption, [FV12, Lemma 1, proof]). For key coins
`(s, e)` and encryption coins `(u, e₁, e₂)`, `v = -e·u + e₁ + e₂·s ∈ ℤ[X]/(X^N+1)`.

*Remark.* [FV12, Lemma 1] writes `v = e·u + e₁ + e₂·s`; with `pk = (-(a·s+e), a)` the sign of
`e·u` is negative. The sign does not affect the norm bound. -/
def freshNoise (s e u e₁ e₂ : Fin N → ℤ) : Fin N → ℤ :=
  -negConv e u + e₁ + negConv e₂ s

end FheSchemes.LPR
