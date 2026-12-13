/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Reduction

/-!
# The view of the reduction in vector form ([CLT13, §3.4, Games₄–₇])

With `O(v) = lift(f⁻¹(q, r) + E(v))` (`oracle_eq`), the view `bJ V` of the reduction splits into
the key part (the answers `x_i = O(2s_i)`, `x'_i = O(e_i)`, `Π_i = O(2^{ρ'+1}e_i)`, with the
coins `s_i`) and the challenge part `c_0 = z + O(2w) + Σ b'_i·Π_i`, `z ← O(v)`, `v ← V`
(`bJ_eq`).
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- The coins of one oracle answer. -/
abbrev OC (q0 ρ ℓ : ℕ) := Fin q0 × (Fin ℓ → Fin (rCount ρ))

/-- The vector `(q, r)` of an oracle answer. -/
def ocv {q0 ρ : ℕ} (c : OC q0 ρ ℓ) : Fin (ℓ + 1) → ℤ :=
  Fin.cons ((c.1 : ℕ) : ℤ) fun j => noiseOf ρ (c.2 j)

/-- The class of the answer `O(v)` on coins `c`: `f⁻¹(q, r) + E(v)`. -/
noncomputable def ansCls (q0 : ℕ) (p : Fin ℓ → ℕ) {ρ : ℕ} (c : OC q0 ρ ℓ) (v : Fin ℓ → ℤ) :
    ZMod (x0Nat q0 p) :=
  vecRep q0 p (ocv c) + resRep q0 p v

/-- The coins of the key part: the `s_i` and the coins of the answers giving `x_i`, `x'_i`,
`Π_i`. -/
abbrev KCo (q0 ρ ρ' ℓ τ : ℕ) :=
  (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1))) × (Fin τ → OC q0 ρ ℓ) × (Fin ℓ → OC q0 ρ ℓ) ×
    (Fin ℓ → OC q0 ρ ℓ)

/-- The classes of `x_i`, `x'_i`, `Π_i`. -/
noncomputable def kdOf (q0 : ℕ) (p : Fin ℓ → ℕ) {ρ : ℕ} (ρ' : ℕ) (k : KCo q0 ρ ρ' ℓ τ) :
    (Fin τ → ZMod (x0Nat q0 p)) × (Fin ℓ → ZMod (x0Nat q0 p)) × (Fin ℓ → ZMod (x0Nat q0 p)) :=
  (fun i => ansCls q0 p (k.2.1 i) fun j => 2 * noiseOf (ρ' - 1) (k.1 i j),
    fun i => ansCls q0 p (k.2.2.1 i) fun j => δ i j,
    fun i => ansCls q0 p (k.2.2.2 i) fun j => δ i j * 2 ^ (ρ' + 1))

/-- The public key with given classes. -/
def pkG (q0 : ℕ) (p : Fin ℓ → ℕ)
    (kd : (Fin τ → ZMod (x0Nat q0 p)) × (Fin ℓ → ZMod (x0Nat q0 p)) × (Fin ℓ → ZMod (x0Nat q0 p))) :
    PublicKey ℓ τ :=
  ⟨(x0Nat q0 p : ℤ), fun i => lift q0 p (kd.1 i), fun i => lift q0 p (kd.2.1 i),
    fun i => lift q0 p (kd.2.2 i)⟩

/-- The challenge part `c_0 = z + O(2w) + Σ b'_i·Π_i` with `z ← O(v)`, `v ← V`. -/
noncomputable def chalPart (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' α' : ℕ)
    (V : PMF (Fin ℓ → ℤ)) (Pi : Fin ℓ → ZMod (x0Nat q0 p)) : PMF (ZMod (x0Nat q0 p)) :=
  V.bind fun v => (uniform (OC q0 ρ ℓ)).bind fun zc =>
    (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun w =>
      (uniform (OC q0 ρ ℓ)).bind fun cw =>
        (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
          ansCls q0 p zc v + ansCls q0 p cw (fun j => 2 * noiseOf (ρ' - 1) (w j)) +
            ∑ i, noiseOf α' (b' i) • Pi i

lemma comp_append {α β : Type*} {m n : ℕ} (F : α → β) (a : Fin m → α) (b : Fin n → α) :
    (fun k => F (Fin.append a b k)) = Fin.append (fun i => F (a i)) (fun j => F (b j)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

/-- **The view of `B`, split into key and challenge.** -/
theorem bJ_eq (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α' : ℕ) (V : PMF (Fin ℓ → ℤ)) :
    bJ ρ ρ' α' q0 p V (τ := τ) =
      (uniform (KCo q0 ρ ρ' ℓ τ)).bind fun k =>
        (chalPart q0 p ρ ρ' α' V (kdOf q0 p ρ' k).2.2).map fun g => (pkG q0 p (kdOf q0 p ρ' k), g) := by
  unfold bJ queriesOf
  simp only [oracle_eq hm]
  have hpd := fun {m n : ℕ} (a : Fin m → Fin ℓ → ℤ) (b : Fin n → Fin ℓ → ℤ) =>
    piDist_comp_append (fun v => (uniform (OC q0 ρ ℓ)).map fun qr =>
      lift q0 p (vecRep q0 p (Fin.cons ((qr.1 : ℕ) : ℤ) fun j => noiseOf ρ (qr.2 j)) + resRep q0 p v)) a b
  simp only [hpd]
  simp only [← uniform_map_pi]
  rw [show uniform (BCoins ρ' ℓ τ) = _ from uniform_prod]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp, Function.comp_def]
  simp only [pkOfAns, iX, iX', iP, iW, Fin.append_left, Fin.append_right, cast_lift hm]
  conv_rhs => rw [uniform_prod, uniform_prod (α := Fin τ → OC q0 ρ ℓ),
    uniform_prod (α := Fin ℓ → OC q0 ρ ℓ)]
  simp only [chalPart, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp, Function.comp_def]
  conv_lhs => simp only [PMF.bind_comm V]
  conv_lhs => simp only [PMF.bind_comm (uniform (Fin q0 × (Fin ℓ → Fin (rCount ρ))))]
  conv_lhs => simp only [PMF.bind_comm (uniform (Fin ℓ → Fin (rCount (ρ' - 1))))]
  conv_lhs => simp only [PMF.bind_comm (uniform (Fin 1 → OC q0 ρ ℓ))]
  rw [← uniform_map_equiv (Equiv.funUnique (Fin 1) (OC q0 ρ ℓ)).symm]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

end

end FheSchemes.BatchDGHV
