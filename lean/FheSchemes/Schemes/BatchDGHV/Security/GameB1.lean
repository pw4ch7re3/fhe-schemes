/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.GameB0

/-!
# The reduction with `v ← {0,1}^ℓ` hides the message ([CLT13, §3.4, Game₆])

When the challenge of Definition 3 is `v_1 ← {0,1}^ℓ`, the challenge ciphertext produced by `B` is
`[Σ_i m_i·x'_i + z + O(2w) + Σ_i b'_i·Π_i]_{x_0}` with `z ← O(v)`. Its class is
`f⁻¹(q, r) + E(m ⊕ v)` where the carry of `m + v`, the noise `Σ_i m_i·r'_i` of the `x'_i` and the
noises of the two oracle answers are smudged by the `(ρ' − 1)`-bit `w`, and `m ⊕ v` is uniform
whatever `m` is. So `B`'s view is close to a game in which the challenge does not depend on `m`
(`tv_bExp1_ideal`, `idealExp_indep`). The paper states that in Game₆ "the distribution of `c_0` is
independent of `m`" without accounting for the carry and the noise of `X'·m`; here they are
smudged explicitly: `Δ ⩽ ℓ(2(2^ρ − 1) + ℓ(2^ρ − 1) + 1)/(2^{ρ'} − 1)`.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- `m ⊕ u` on bit vectors. -/
def xorB (m : Fin ℓ → ZMod 2) (u : Fin ℓ → Fin 2) : Fin ℓ → Fin 2 :=
  fun j => ⟨((m j).val + (u j : ℕ)) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- `u ↦ m ⊕ u` is a bijection. -/
def xorE (m : Fin ℓ → ZMod 2) : (Fin ℓ → Fin 2) ≃ (Fin ℓ → Fin 2) where
  toFun := xorB m
  invFun := xorB m
  left_inv u := by
    funext j; apply Fin.ext
    simp only [xorB, Fin.val_mk]
    have := (m j).val_lt; have := (u j).isLt; omega
  right_inv u := by
    funext j; apply Fin.ext
    simp only [xorB, Fin.val_mk]
    have := (m j).val_lt; have := (u j).isLt; omega

/-- The carry of `m + u`. -/
def carry (m : Fin ℓ → ZMod 2) (u : Fin ℓ → Fin 2) : Fin ℓ → ℤ :=
  fun j => (((m j).val + (u j : ℕ)) / 2 : ℕ)

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

lemma resRep_bits (hm : CRTModuli (mods q0 p)) (m : Fin ℓ → ZMod 2) (u : Fin ℓ → Fin 2) :
    resRep q0 p (fun j => ((m j).val : ℤ)) + resRep q0 p (fun j => ((u j : ℕ) : ℤ)) =
      resRep q0 p (fun j => ((xorB m u j : ℕ) : ℤ)) + vecRep q0 p (Fin.cons 0 (carry m u)) := by
  rw [← resRep_add hm, ← resRep_two_mul hm, ← resRep_add hm]
  congr 1; funext j
  simp only [Pi.add_apply, xorB, carry, Fin.val_mk]
  push_cast
  omega

lemma sum_resRep_delta (hm : CRTModuli (mods q0 p)) (c : Fin ℓ → ℤ) :
    ∑ i, c i • resRep q0 p (δ i) = resRep q0 p c := by
  let h : (Fin ℓ → ℤ) →+ ZMod (x0Nat q0 p) := AddMonoidHom.mk' (resRep q0 p) (resRep_add hm)
  have hh : ∀ x, h x = resRep q0 p x := fun _ => rfl
  simp only [← hh, ← map_zsmul, ← map_sum]
  congr 1; funext j
  simp [δ, Finset.sum_apply]

/-- The challenge for the key of `B`: `Σ_i m_i·x'_i = f⁻¹(X'·m) + E(m)`. -/
lemma chal_pkG (hm : CRTModuli (mods q0 p)) {ρ ρ' : ℕ} (k : KCo q0 ρ ρ' ℓ τ)
    (m : Fin ℓ → ZMod 2) (g : ZMod (x0Nat q0 p)) :
    chal q0 p (pkG q0 p (kdOf q0 p ρ' k)) m g =
      centered (vecRep q0 p (∑ i, ((m i).val : ℤ) • ocv (k.2.2.1 i)) +
        resRep q0 p (fun j => ((m j).val : ℤ)) + g) := by
  simp only [chal, pkG, kdOf, cast_lift hm, ansCls, smul_add, sum_add_distrib, vecRep_sum hm,
    vecRep_zsmul hm, sum_resRep_delta hm]

/-- The shift `X'·m + (0, carry)` of `B`'s challenge vector. -/
def eVec {ρ : ℕ} (X'c : Fin ℓ → OC q0 ρ ℓ) (m : Fin ℓ → ZMod 2) (u : Fin ℓ → Fin 2) :
    Fin (ℓ + 1) → ℤ :=
  ∑ i, ((m i).val : ℤ) • ocv (X'c i) + Fin.cons 0 (carry m u)

lemma abs_eVec_le {ρ : ℕ} (X'c : Fin ℓ → OC q0 ρ ℓ) (m : Fin ℓ → ZMod 2) (u : Fin ℓ → Fin 2)
    (j : Fin ℓ) : |eVec X'c m u j.succ| ≤ ((ℓ * (2 ^ ρ - 1) + 1 : ℕ) : ℤ) := by
  simp only [eVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ocv,
    Fin.cons_succ, carry]
  have hs : |∑ i, ((m i).val : ℤ) * noiseOf ρ ((X'c i).2 j)| ≤ ℓ * ((2 ^ ρ - 1 : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |((m i).val : ℤ) * noiseOf ρ ((X'c i).2 j)|
        ≤ ∑ _i : Fin ℓ, ((2 ^ ρ - 1 : ℕ) : ℤ) := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have h1 := abs_noiseOf_le ρ ((X'c i).2 j)
          have h2 : |((m i).val : ℤ)| ≤ 1 := by
            have := (m i).val_lt
            rw [abs_le]; constructor <;> omega
          have h3 : 0 ≤ |noiseOf ρ ((X'c i).2 j)| := abs_nonneg _
          nlinarith [abs_nonneg ((m i).val : ℤ)]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : |((((m j).val + ((u j : ℕ))) / 2 : ℕ) : ℤ)| ≤ 1 := by
    have := (m j).val_lt; have := (u j).isLt
    rw [abs_le]; constructor <;> omega
  have hc' : |(((m j).val : ℤ) + (((u j : ℕ)) : ℤ)) / 2| ≤ 1 := by
    have := (m j).val_lt; have := (u j).isLt
    rw [abs_le]; constructor <;> omega
  rw [show (((ℓ * (2 ^ ρ - 1) + 1 : ℕ)) : ℤ) = ℓ * ((2 ^ ρ - 1 : ℕ) : ℤ) + 1 by push_cast; ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `f⁻¹(q, w) + E(u)` with `u ← {0,1}^ℓ`. -/
noncomputable def cdI (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' : ℕ) :
    PMF (ZMod (x0Nat q0 p)) :=
  (uniform (Fin ℓ → Fin 2)).bind fun u => (uniform (OC q0 ρ ℓ)).bind fun c =>
    (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun w =>
      vecRep q0 p (Fin.cons ((c.1 : ℕ) : ℤ) fun j => noiseOf (ρ' - 1) (w j)) +
        resRep q0 p (fun j => ((u j : ℕ) : ℤ))

/-- The ideal challenge class `f⁻¹(q, w) + E(u) + Σ_i b'_i·Π_i`. -/
noncomputable def gI (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' α' : ℕ)
    (Pi : Fin ℓ → ZMod (x0Nat q0 p)) : PMF (ZMod (x0Nat q0 p)) :=
  (cdI q0 p ρ ρ').bind fun g0 => (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
    g0 + ∑ i, noiseOf α' (b' i) • Pi i

/-- The bound of `tv_chal1`. -/
noncomputable def eps1 (ℓ ρ ρ' : ℕ) : ENNReal :=
  (ℓ * (2 * (2 ^ ρ - 1) + (ℓ * (2 ^ ρ - 1) + 1) : ℕ) : ENNReal) / rCount (ρ' - 1)

/-- **For each key and message, `B`'s challenge with `v ← {0,1}^ℓ` is close to the ideal
one.** -/
theorem tv_chal1 (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α' : ℕ) (k : KCo q0 ρ ρ' ℓ τ)
    (m : Fin ℓ → ZMod 2) :
    tv ((chalPart q0 p ρ ρ' α' (vSecret ℓ true) (kdOf q0 p ρ' k).2.2).map
        (chal q0 p (pkG q0 p (kdOf q0 p ρ' k)) m))
      ((gI q0 p ρ ρ' α' (kdOf q0 p ρ' k).2.2).map centered) ≤ eps1 ℓ ρ ρ' := by
  set Pi := (kdOf q0 p ρ' k).2.2
  let cdR : PMF (ZMod (x0Nat q0 p)) :=
    (uniform (Fin ℓ → Fin 2)).bind fun u => (uniform (OC q0 ρ ℓ)).bind fun zc =>
      (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun w => (uniform (OC q0 ρ ℓ)).map fun cw =>
        vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 (fun j => noiseOf (ρ' - 1) (w j)) +
          eVec k.2.2.1 m u) + resRep q0 p (fun j => ((xorB m u j : ℕ) : ℤ))
  have key : ∀ (u : Fin ℓ → Fin 2) (zc cw : OC q0 ρ ℓ) (w : Fin ℓ → Fin (rCount (ρ' - 1))),
      vecRep q0 p (∑ i, ((m i).val : ℤ) • ocv (k.2.2.1 i)) + resRep q0 p (fun j => ((m j).val : ℤ)) +
        (ansCls q0 p zc (fun j => ((u j : ℕ) : ℤ)) +
          ansCls q0 p cw (fun j => 2 * noiseOf (ρ' - 1) (w j))) =
      vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 (fun j => noiseOf (ρ' - 1) (w j)) +
          eVec k.2.2.1 m u) + resRep q0 p (fun j => ((xorB m u j : ℕ) : ℤ)) := by
    intro u zc cw w
    rw [ansCls, ansCls_two_mul hm, eVec]
    simp only [vecRep_add hm]
    linear_combination resRep_bits hm m u
  have key' : ∀ (u : Fin ℓ → Fin 2) (zc cw : OC q0 ρ ℓ) (w : Fin ℓ → Fin (rCount (ρ' - 1)))
      (S : ZMod (x0Nat q0 p)),
      vecRep q0 p (∑ i, ((m i).val : ℤ) • ocv (k.2.2.1 i)) + resRep q0 p (fun j => ((m j).val : ℤ)) +
        (ansCls q0 p zc (fun j => ((u j : ℕ) : ℤ)) +
          ansCls q0 p cw (fun j => 2 * noiseOf (ρ' - 1) (w j)) + S) =
      vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 (fun j => noiseOf (ρ' - 1) (w j)) +
          eVec k.2.2.1 m u) + resRep q0 p (fun j => ((xorB m u j : ℕ) : ℤ)) + S := by
    intro u zc cw w S
    rw [← add_assoc, key]
  have heq : (chalPart q0 p ρ ρ' α' (vSecret ℓ true) Pi).map
        (chal q0 p (pkG q0 p (kdOf q0 p ρ' k)) m) =
      (cdR.bind fun g0 => (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        g0 + ∑ i, noiseOf α' (b' i) • Pi i).map centered := by
    simp only [chal_pkG hm, chalPart, vSecret, ite_true, cdR, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind, PMF.map_comp, Function.comp_def, key']
  rw [heq, gI]
  refine (tv_map _ _ _).trans ((tv_bind_left _ _ _).trans ?_)
  rw [cdI, ← uniform_map_equiv (xorE m), PMF.bind_map]
  simp only [Function.comp_def, xorE, Equiv.coe_fn_mk]
  refine tv_bind_right _ _ _ fun u _ => ?_
  exact tv_smudgeC hm ρ ρ' (fun g => g + resRep q0 p (fun j => ((xorB m u j : ℕ) : ℤ)))
    (eVec k.2.2.1 m u) (ℓ * (2 ^ ρ - 1) + 1) (abs_eVec_le k.2.2.1 m u)

/-- A game over a joint law of `(pk, g)` with challenge `[Σ m_i·x'_i + g]` is a game over the
key with challenge law `g ↦ chal`. -/
lemma expK_pair {κ σ : Type*} (D : PMF κ) (pk : κ → PublicKey ℓ τ)
    (E : κ → PMF (ZMod (x0Nat q0 p)))
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    expK (D.bind fun k => (E k).map fun g => (pk k, g)) Prod.fst
        (fun kg m => PMF.pure (chal q0 p kg.1 m kg.2)) A β =
      expK D pk (fun k m => (E k).map (chal q0 p (pk k) m)) A β := by
  simp only [expK, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_bind]
  congr 1; funext k
  rw [PMF.bind_comm]

/-- The ideal game: the challenge `[f⁻¹(q, w) + E(u) + Σ_i b'_i·Π_i]` does not depend on the
message. -/
noncomputable def idealExp {σ : Type*} (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) : PMF Bool :=
  expK (uniform (KCo q0 ρ ρ' ℓ τ)) (fun k => pkG q0 p (kdOf q0 p ρ' k))
    (fun k _ => (gI q0 p ρ ρ' α' (kdOf q0 p ρ' k).2.2).map centered) A β

/-- **The ideal game does not depend on `β`.** -/
theorem idealExp_indep {σ : Type*} [NeZero q0] (ρ ρ' α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) :
    idealExp q0 p ρ ρ' α' A true = idealExp q0 p ρ ρ' α' A false := rfl

/-- **`B` with `v_1 ← {0,1}^ℓ` is close to the ideal game** (Game₆ of [CLT13, §3.4]). -/
theorem tv_bExp1_ideal {σ : Type*} (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    tv (bExp ρ q0 p (advB ρ' α' A β) true) (idealExp q0 p ρ ρ' α' A β) ≤ eps1 ℓ ρ ρ' := by
  rw [bExp_eq, bJ_eq hm, expK_pair, idealExp]
  exact tv_expK_right _ _ _ _ _ _ fun k _ m => tv_chal1 hm ρ ρ' α' k m

end

end FheSchemes.BatchDGHV
