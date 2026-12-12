/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Defs

/-!
# CKKS algorithms ([CKKS17, §3.4])

The RLWE instantiation of [CKKS17, §3.4] (BGV with multiplication by raising the modulus to
`P·q_ℓ`). Randomness (`a`, `e`, `v`, `e₀`, `e₁`, `a'`, `e'`) is passed explicitly.

* `KeyGen`: `sk = (1, s)`, `pk = (b, a)` with `b = -a·s + e (mod q_L)`;
  `evk = (b', a')` with `b' = -a'·s + e' + P·s² (mod P·q_L)`.
* `Enc_pk(m) = v·pk + (m + e₀, e₁) (mod q_L)`.
* `Dec_sk(c) = b + a·s (mod q_ℓ)`.
* `Add(c₁, c₂) = c₁ + c₂ (mod q_ℓ)`.
* `Mult_evk(c₁, c₂)`: `(d₀, d₁, d₂) = (b₁b₂, a₁b₂ + a₂b₁, a₁a₂)` and
  `c_mult = (d₀, d₁) + ⌊P⁻¹·d₂·evk⌉ (mod q_ℓ)`.
* `RS_{ℓ→ℓ'}(c) = ⌊(q_ℓ'/q_ℓ)·c⌉ (mod q_ℓ')`.

`Ecd`/`Dcd` ([CKKS17, §3.2]) are not formalized here yet.
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical IntLift

variable {N : ℕ} [NeZero N]

/-- **Algorithm** (public key, [CKKS17, §3.4] `KeyGen`). `pk = (-a·s + e, a)`. -/
noncomputable def keyGen {q : ℕ} (s a e : Rq q N) : Ct q N := ⟨-a * s + e, a⟩

/-- **Algorithm** (evaluation key, [CKKS17, §3.4] `KeyGen`). Over `R_{P·q}`:
`evk = (-a'·s + e' + P·s², a')`. -/
noncomputable def evkGen {Pq : ℕ} (P : ℕ) (s a e : Rq Pq N) : Ct Pq N :=
  ⟨-a * s + e + (P : Rq Pq N) * s ^ 2, a⟩

/-- **Algorithm** (encryption, [CKKS17, §3.4] `Enc`). `v·pk + (m + e₀, e₁)`. -/
noncomputable def enc {q : ℕ} (pk : Ct q N) (m v e₀ e₁ : Rq q N) : Ct q N :=
  ⟨v * pk.c0 + m + e₀, v * pk.c1 + e₁⟩

/-- **Algorithm** (decryption, [CKKS17, §3.4] `Dec`). `b + a·s (mod q)`. -/
noncomputable def dec {q : ℕ} (s : Rq q N) (c : Ct q N) : Rq q N := c.c0 + c.c1 * s

/-- **Algorithm** (addition, [CKKS17, §3.4] `Add`). -/
noncomputable def add {q : ℕ} (c c' : Ct q N) : Ct q N := ⟨c.c0 + c'.c0, c.c1 + c'.c1⟩

/-- **Algorithm** (rescaling `RS_{q→q'}`, [CKKS17, §3.3, §3.4]). `⌊(q'/q)·c⌉ (mod q')`,
computed on the centered lift of `c`. -/
noncomputable def rescale (q q' : ℕ) (c : Ct q N) : Ct q' N :=
  ⟨NegacyclicRing.map (Int.castRingHom (ZMod q')) (roundScale ((q' : ℝ) / q) (liftZ c.c0)),
    NegacyclicRing.map (Int.castRingHom (ZMod q')) (roundScale ((q' : ℝ) / q) (liftZ c.c1))⟩

/-- **Algorithm** (multiplication, [CKKS17, §3.4] `Mult`). `d₂` is lifted to `R_{P·q}`,
multiplied by `evk`, and `⌊P⁻¹·(·)⌉` is the rescaling `RS_{P·q → q}`. -/
noncomputable def mult {q : ℕ} (P : ℕ) (evk : Ct (P * q) N) (c c' : Ct q N) : Ct q N :=
  let d₀ := c.c0 * c'.c0
  let d₁ := c.c1 * c'.c0 + c'.c1 * c.c0
  let d₂ := c.c1 * c'.c1
  let d₂' := NegacyclicRing.map (Int.castRingHom (ZMod (P * q))) (liftZ d₂)
  let u := rescale (P * q) q ⟨d₂' * evk.c0, d₂' * evk.c1⟩
  ⟨d₀ + u.c0, d₁ + u.c1⟩

end FheSchemes.CKKS
