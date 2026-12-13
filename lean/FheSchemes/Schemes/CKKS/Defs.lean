/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.IntLift
import FheSchemes.Lattice.PubKeyRLWE.Defs

/-!
# CKKS: ciphertexts and valid encryptions ([CKKS17, §3.3, §3.4])

[CKKS17, §3.4]: "a ciphertext `(c ∈ R²_{q_ℓ}, ℓ, ν, B)` will be called a valid encryption of
`m ∈ S` if `‖m‖^can_∞ ≤ ν` and `⟨c, sk⟩ = m + e (mod q_ℓ)` for some polynomial `e ∈ S` with
`‖e‖^can_∞ ≤ B`", where `sk = (1, s)` and `c = (b, a)`, so `⟨c, sk⟩ = b + a·s`
([CKKS17, §3.4] `Dec`).

We keep the level as the modulus `q` itself (`q_ℓ = p^ℓ·q₀`, [CKKS17, §3.3]) and the secret as
an integer polynomial `S ∈ R`, because the scheme moves between the moduli `q_ℓ`, `q_ℓ'` and
`P·q_ℓ`. Since `m + e` is not reduced, "`⟨c, sk⟩ = m + e (mod q)`" is read in `S`:
`[b]_q + [a]_q·S = m + e + q·k` for some `k ∈ R`. (The congruence does not depend on the
chosen lifts of `b, a`; we use the centered ones.)
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical

variable {N : ℕ} [NeZero N]

/-- **Definition** (CKKS ciphertext `c = (b, a) ∈ R_q²`, [CKKS17, §3.4]). -/
abbrev Ct (q N : ℕ) := PubKeyRLWE.Ct q N

/-- **Definition.** `⟨c, (1, S)⟩ = [b]_q + [a]_q·S ∈ R`. -/
noncomputable def phaseZ {q : ℕ} (S : NegacyclicRing ℤ N) (c : Ct q N) : NegacyclicRing ℤ N :=
  liftZ c.c0 + liftZ c.c1 * S

/-- **Definition** (valid encryption `(c, ℓ, ν, B)` of `m ∈ S`, [CKKS17, §3.4]). -/
def Valid {q : ℕ} (S : NegacyclicRing ℤ N) (c : Ct q N) (m : NegacyclicRing ℝ N) (ν B : ℝ) :
    Prop :=
  canNormR m ≤ ν ∧ ∃ (e : NegacyclicRing ℝ N) (k : NegacyclicRing ℤ N), canNormR e ≤ B ∧
    NegacyclicRing.map (Int.castRingHom ℝ) (phaseZ S c)
      = m + e + (q : NegacyclicRing ℝ N) * NegacyclicRing.map (Int.castRingHom ℝ) k

end FheSchemes.CKKS
