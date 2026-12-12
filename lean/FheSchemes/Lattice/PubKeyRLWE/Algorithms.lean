/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PubKeyRLWE.Defs

/-!
# Public-key generation, encryption and addition shared by BGV and BFV

[KPZ21, §2.2] presents BGV and BFV with the same key generation and encryption up to one
scaling factor `τ` on the error terms: `τ = t` for BGV ([KPZ21, §2.2.1]), `τ = 1` for BFV
([KPZ21, §2.2.2]). The plaintext enters as an already encoded `μ ∈ R_Q`:

* BGV: `pk = ([a·s + t·e]_Q, -a)`, `ct = ([[m]_t + u·pk₀ + t·e₀]_Q, [u·pk₁ + t·e₁]_Q)`;
* BFV: `pk = ([a·s + e]_Q, -a)`, `ct = ([μ(m) + u·pk₀ + e₀]_Q, [u·pk₁ + e₁]_Q)` with
  `μ(m) = Δ·[m]_t` ([FV12, §3.2]) or `⌊Q·[m]_t/t⌉` ([KPZ21, §3.1]).

All random coins (`a ← U_Q`, `e, e₀, e₁ ← χ_err`, `u ← χ_key`) are explicit arguments.
-/

namespace FheSchemes.PubKeyRLWE

variable {Q N : ℕ}

/-- **Algorithm** (public key, [KPZ21, §2.2.1–2.2.2]). `pk = ([a·s + τ·e]_Q, -a)`. -/
noncomputable def keyGen (τ : ℕ) (s a e : Rq Q N) : Ct Q N :=
  ⟨a * s + (τ : Rq Q N) * e, -a⟩

/-- **Algorithm** (public-key encryption of an encoded plaintext `μ`, [KPZ21, §2.2.1–2.2.2]).
`ct = ([μ + u·pk₀ + τ·e₀]_Q, [u·pk₁ + τ·e₁]_Q)`. -/
noncomputable def enc (τ : ℕ) (pk : Ct Q N) (μ u e₀ e₁ : Rq Q N) : Ct Q N :=
  ⟨μ + u * pk.c0 + (τ : Rq Q N) * e₀, u * pk.c1 + (τ : Rq Q N) * e₁⟩

/-- **Algorithm** (homomorphic addition, [KPZ21, §2.2.1]).
`ct_add = ([c₀ + c₀']_Q, [c₁ + c₁']_Q)`. -/
noncomputable def add (ct ct' : Ct Q N) : Ct Q N := ⟨ct.c0 + ct'.c0, ct.c1 + ct'.c1⟩

/-- **Algorithm** (tensoring, [KPZ21, §2.2.1]; [KPZ21, §2.2.2] for BFV, there computed in `R`).
`ct ⊗ ct' = (c₀c₀', c₀c₁' + c₁c₀', c₁c₁')`. -/
noncomputable def tensor (ct ct' : Ct Q N) : Ct2 Q N :=
  ⟨ct.c0 * ct'.c0, ct.c0 * ct'.c1 + ct.c1 * ct'.c0, ct.c1 * ct'.c1⟩

/-- **Definition** (fresh noise, [KPZ21, §2.2.1, Eq. (1)]).
`v_fresh = u·e + e₁·s + e₀`. -/
noncomputable def freshNoise (s e u e₀ e₁ : Rq Q N) : Rq Q N := u * e + e₁ * s + e₀

end FheSchemes.PubKeyRLWE
