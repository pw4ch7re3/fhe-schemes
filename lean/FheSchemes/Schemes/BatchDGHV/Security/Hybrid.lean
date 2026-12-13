/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Claims

/-!
# Game₀ → Game₃ for the whole key ([CLT13, §3.4])

The coins of KeyGen split into the columns of `X` and the rest (`x'_i`, `Π_i`), which fixes the
lattice `Π'`. `realJ_eq_bind` writes the joint law of `(pk, c_0)` in Game₀ as an average over
the rest of `gameL0`; `tv_realJ_game3` adds up Claims 1–3 for every value of the rest.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- The coins of `x'_i` and `Π_i`. -/
abbrev RestCoins (q0 ρ ℓ : ℕ) :=
  ((Fin ℓ → Fin q0) × (Fin ℓ → Fin ℓ → Fin (rCount ρ))) ×
    ((Fin ℓ → Fin q0) × (Fin ℓ → Fin ℓ → Fin (rCount ρ)))

/-- The first row `q_{Π_j}` of `Π'`. -/
def cqOf {q0 ρ : ℕ} (R : RestCoins q0 ρ ℓ) : Fin ℓ → ℤ := fun i => ((R.2.1 i : ℕ) : ℤ)

/-- The noises `ϖ_{i,j}` of the `Π_i`. -/
def wOf {q0 ρ : ℕ} (R : RestCoins q0 ρ ℓ) : Fin ℓ → Fin ℓ → ℤ := fun i j => noiseOf ρ (R.2.2 i j)

/-- The vectors of the `x'_i`. -/
def x'Of {q0 ρ : ℕ} (R : RestCoins q0 ρ ℓ) : Fin ℓ → Fin (ℓ + 1) → ℤ :=
  fun i => Fin.cons ((R.1.1 i : ℕ) : ℤ) fun j => noiseOf ρ (R.1.2 i j)

lemma abs_wOf_lt {q0 ρ : ℕ} (R : RestCoins q0 ρ ℓ) (i j : Fin ℓ) : |wOf R i j| < 2 ^ ρ :=
  abs_noiseOf_lt ρ _

/-- Columns of `X`: from KeyGen's layout to one coin per column. -/
def colEquiv (q0 r ℓ τ : ℕ) :
    (Fin τ → ColCoin q0 r ℓ) ≃ (Fin τ → Fin q0) × (Fin τ → Fin ℓ → Fin (rCount r)) where
  toFun xc := (fun i => (xc i).2, fun i => (xc i).1)
  invFun x := fun i => (x.2 i, x.1 i)
  left_inv _ := rfl
  right_inv _ := rfl

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

/-- `c_0` of Game₀ in vector form. -/
lemma encC0_keyV (hm : CRTModuli (mods q0 p)) (ρ' α α' : ℕ) (X : Fin τ → Fin (ℓ + 1) → ℤ)
    (X' : Fin ℓ → Fin (ℓ + 1) → ℤ) (cq : Fin ℓ → ℤ) (w : Fin ℓ → Fin ℓ → ℤ)
    (bb : (Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α'))) :
    encC0 q0 p α α' (keyV q0 p X X' (piCol cq ρ' w)) bb =
      vecRep q0 p (∑ i, noiseOf α (bb.1 i) • X i) + piSum q0 p ρ' α' cq w bb.2 := by
  simp only [encC0, keyV, cast_lift hm, piSum, vecRep_sum hm, vecRep_zsmul hm]

/-- **Game₀ as an average over the key part defining `Π'`.** -/
theorem realJ_eq_bind (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α α' : ℕ) :
    realJ q0 p ρ ρ' α α' (τ := τ) =
      (uniform (RestCoins q0 ρ ℓ)).bind fun R =>
        gameL0 q0 p ρ' α α' (cqOf R) (wOf R) (x'Of R) := by
  rw [realJ, keyCoinsDist, dif_neg (NeZero.ne q0), PMF.bind_map, uniform_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext R
  rw [← uniform_map_equiv (colEquiv q0 (ρ' - 1) ℓ τ), PMF.bind_map]
  congr 1; funext xc
  simp only [Function.comp_apply]
  rw [uniform_prod (α := Fin τ → Fin (rCount α)), PMF.map_bind]
  congr 1; funext b
  rw [PMF.map_comp]
  congr 1; funext b'
  simp only [Function.comp_apply, coinsOf, colsOf, colEquiv, Equiv.coe_fn_mk, pkOfX]
  refine Prod.ext rfl ?_
  exact encC0_keyV hm ρ' α α' (fun i => xcol (xc i)) (x'Of R) (cqOf R) (wOf R) (b, b')

/-- The bound of Claims 1–3. -/
noncomputable def epsG3 (q0 ℓ τ ρ ρ' α α' : ℕ) : ENNReal :=
  (ℓ * (τ * (2 ^ α - 1) + 2 : ℕ) : ENNReal) / rCount α' + ENNReal.ofReal (epsClaim2 q0 ℓ τ ρ ρ' α) +
    ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') + (ℓ * (3 : ℕ) : ENNReal) / rCount α'

/-- Game₃: `c_0 = f⁻¹(v) + Σ_j b'_j·Π_j` with `v ← [0, q_0) × (−2^{ρ'−1}, 2^{ρ'−1})^ℓ`. -/
noncomputable def game3J (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' α' : ℕ) :
    PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (RestCoins q0 ρ ℓ)).bind fun R => gameL4 q0 p ρ' α' (cqOf R) (wOf R) (x'Of R)

/-- **Claims 1–3** ([CLT13, §3.4]): `Δ(Game₀, Game₃) ⩽ epsG3`. -/
theorem tv_realJ_game3 (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α α' : ℕ) (hℓ : 1 ≤ ℓ)
    (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ)
    (hrough : ∀ r, r.Prime → r ∣ q0 → 2 * (2 ^ α - 1) < r) :
    tv (realJ q0 p ρ ρ' α α' (τ := τ)) (game3J q0 p ρ ρ' α') ≤ epsG3 q0 ℓ τ ρ ρ' α α' := by
  rw [realJ_eq_bind hm, game3J]
  refine tv_bind_right _ _ _ fun R _ => ?_
  have hw := abs_wOf_lt R
  have hB : DiagDom (piMat ρ' (wOf R)) := fun i => by
    have := (piMat_margin ρ' (wOf R) hw hP i).1
    have : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
    linarith
  haveI : Fintype (ZQuot (piMat' q0 (cqOf R) ρ' (wOf R))) :=
    @Fintype.ofFinite _ (finite_blockQuot q0 (cqOf R) _ hB (q0_pos hm))
  have h1 := tv_L0_L1 q0 p ρ ρ' α α' (cqOf R) (wOf R) (x'Of R) (τ := τ) hm hw hP
  have h2 := tv_L1_L2 q0 p ρ ρ' α α' (cqOf R) (wOf R) (x'Of R) hm hw hℓ hρ hP hτ hrough
  have h3 := tv_L2_L3 q0 p ρ ρ' α' (cqOf R) (wOf R) (x'Of R) (τ := τ) hm hw hℓ hρ hP
  have h4 := tv_L3_L4 q0 p ρ ρ' α' (cqOf R) (wOf R) (x'Of R) (τ := τ) hm hw hP
  calc _ ≤ _ := tv_triangle _ (gameL1 q0 p ρ' α α' (cqOf R) (wOf R) (x'Of R)) _
    _ ≤ _ := add_le_add h1 (tv_triangle _ (gameL2 q0 p ρ' α' (cqOf R) (wOf R) (x'Of R)) _)
    _ ≤ _ := add_le_add le_rfl (add_le_add h2 (tv_triangle _
        (gameL3 q0 p ρ' α' (cqOf R) (wOf R) (x'Of R)) _))
    _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (add_le_add h3 h4))
    _ = epsG3 q0 ℓ τ ρ ρ' α α' := by rw [epsG3]; ring

end

end FheSchemes.BatchDGHV
