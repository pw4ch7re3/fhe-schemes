/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Correctness
import FheSchemes.Lattice.KeySwitch.Correctness

/-!
# BFV key switching

`Lattice.KeySwitch` with `τ = 1` ([KPZ21, App. B]: "Key-switching procedures can be applied
equivalently to BGV or BFV ciphertexts"): the noise grows by `⟨D(c₁), e⃗⟩`, of norm
`≤ ℓ·δ·(ω-1)·B_err`.
-/

namespace FheSchemes.BFV

open PubKeyRLWE Rq KeySwitch

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)]

/-- **Theorem** (BFV key switching, [KPZ21, App. B.1.1]). -/
theorem keySwitch_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {sA sB : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts sA m ct B) :
    Encrypts sB m (KeySwitch.keySwitch ω ℓ (KeySwitch.keyGen 1 ω ℓ sA sB a e) ct)
      (B + ℓ * (δ * (ω - 1) * Berr)) := by
  have hn : noise sB m (KeySwitch.keySwitch ω ℓ (KeySwitch.keyGen 1 ω ℓ sA sB a e) ct)
      = noise sA m ct + ksNoise ω ℓ ct.c1 e := by
    simp only [noise]; rw [eval_keySwitch 1 hω]; simp; ring
  rw [Encrypts, hn]
  exact (infNorm_add_le _ _).trans (Nat.add_le_add h (infNorm_ksNoise_le hδ hω0 _ he))

end FheSchemes.BFV
