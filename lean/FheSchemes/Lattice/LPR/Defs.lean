/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Defs

/-!
# The LPR public-key encryption scheme: keys, ciphertexts, phase

`LPR.ES` is the RLWE-based public-key encryption scheme of [LPR10] (extended version), as
recalled in [FV12, §3.2]; BFV is built on it. Ciphertexts are pairs `(c₀, c₁) ∈ R_q²`, and
the *phase* under the secret key `s` is `c₀ + c₁·s` ("`[c₀ + c₁·s]_q`" in [FV12, §3.2]).
-/

namespace FheSchemes.LPR

/-- **Definition.** A public key `pk = (p₀, p₁) ∈ R_q²` ([FV12, §3.2]). -/
abbrev PublicKey (q N : ℕ) := Rq q N × Rq q N

/-- **Definition.** A ciphertext `ct = (c₀, c₁) ∈ R_q²` ([FV12, §3.2]). -/
abbrev Ciphertext (q N : ℕ) := Rq q N × Rq q N

variable {q N : ℕ}

/-- **Definition** (phase, [FV12, §3.2] `LPR.ES.Decrypt`). `c₀ + c₁·s ∈ R_q`. -/
noncomputable def phase (s : Rq q N) (ct : Ciphertext q N) : Rq q N := ct.1 + ct.2 * s

end FheSchemes.LPR
