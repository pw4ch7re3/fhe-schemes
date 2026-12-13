/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Hybrid
import FheSchemes.Schemes.BatchDGHV.Security.Simulate

/-!
# The reduction with `v = 0` simulates Game₃ ([CLT13, §3.4, Games₄–₅])

When the challenge of Definition 3 is `v_0 = 0`, the view of `B` differs from Game₃ only in

* the columns of `X`: `B` gets `x_i = O(2s_i)`, i.e. `(q_i, r_i + s_i)` with `r_i` of `ρ` bits and
  `s_i` of `ρ' − 1` bits, instead of `(q_i, s_i)`;
* the vector of `c_0 = z + O(2w)`: `(q_z + q_w, r_z + r_w + w)` instead of `(q, w)`.

In the paper these steps are implicit (the oracle noise `ρ` differs from KeyGen's `ρ' − 1`, see
the discussion of Game₄); here the extra `ρ`-bit noise is smudged by the `(ρ' − 1)`-bit `s_i`
and `w`: `Δ ⩽ (τ·ℓ·(2^ρ − 1) + ℓ·2(2^ρ − 1))/(2^{ρ'} − 1)` (`tv_bJ0_game3`).
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- A column of `X` as simulated by `B`: `(q_i, s_i + r_i)`. -/
def colB {q0 ρ : ℕ} (ρ' : ℕ) (s : Fin ℓ → Fin (rCount (ρ' - 1))) (c : OC q0 ρ ℓ) :
    Fin (ℓ + 1) → ℤ :=
  Fin.cons ((c.1 : ℕ) : ℤ) fun j => noiseOf (ρ' - 1) (s j) + noiseOf ρ (c.2 j)

/-- The vectors of the `Π_i` from their coins. -/
def pOf {q0 ρ : ℕ} (ρ' : ℕ) (Pc : Fin ℓ → OC q0 ρ ℓ) : Fin ℓ → Fin (ℓ + 1) → ℤ :=
  piCol (fun i => (((Pc i).1 : ℕ) : ℤ)) ρ' fun i j => noiseOf ρ ((Pc i).2 j)

section
variable (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0] (ρ ρ' α' : ℕ)

/-- The common shape of Game₃ and of `B`'s view with `v = 0`: the columns of `X` are drawn
from `Xd`, the class `f⁻¹(v)` of `c_0` from `cd`. -/
noncomputable def gameH (Xd : PMF (Fin τ → Fin (ℓ + 1) → ℤ)) (cd : PMF (ZMod (x0Nat q0 p))) :
    PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin ℓ → OC q0 ρ ℓ)).bind fun X'c => (uniform (Fin ℓ → OC q0 ρ ℓ)).bind fun Pc =>
    Xd.bind fun X => cd.bind fun g => (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
      (keyV q0 p X (fun i => ocv (X'c i)) (pOf ρ' Pc),
        g + ∑ j, noiseOf α' (b' j) • vecRep q0 p (pOf ρ' Pc j))

/-- Columns of `X` in Game₃. -/
noncomputable def xd3 : PMF (Fin τ → Fin (ℓ + 1) → ℤ) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).map fun xc i => xcol (xc i)

/-- `f⁻¹(v)` in Game₃. -/
noncomputable def cd3 : PMF (ZMod (x0Nat q0 p)) :=
  (uniform (ColCoin q0 (ρ' - 1) ℓ)).map fun v => vecRep q0 p (xcol v)

/-- Columns of `X` simulated by `B`. -/
noncomputable def xdB : PMF (Fin τ → Fin (ℓ + 1) → ℤ) :=
  (uniform ((Fin τ → Fin ℓ → Fin (rCount (ρ' - 1))) × (Fin τ → OC q0 ρ ℓ))).map fun sc i =>
    colB ρ' (sc.1 i) (sc.2 i)

/-- `z + O(2w)` with `z ← O(0)`. -/
noncomputable def cdB : PMF (ZMod (x0Nat q0 p)) :=
  (uniform (OC q0 ρ ℓ)).bind fun zc => (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun w =>
    (uniform (OC q0 ρ ℓ)).map fun cw =>
      vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 fun j => noiseOf (ρ' - 1) (w j))

end

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

/-- **Game₃ in the common shape.** -/
theorem game3J_eq [NeZero q0] (ρ ρ' α' : ℕ) :
    game3J q0 p ρ ρ' α' (τ := τ) = gameH q0 p ρ ρ' α' (xd3 q0 ρ') (cd3 q0 p ρ') := by
  unfold game3J gameH xd3 cd3
  rw [← uniform_map_equiv (Equiv.arrowProdEquivProdArrow (Fin ℓ) (fun _ => Fin q0)
    (fun _ => Fin ℓ → Fin (rCount ρ))).symm, uniform_prod]
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
  rfl

lemma ansCls_zero (hm : CRTModuli (mods q0 p)) {ρ : ℕ} (c : OC q0 ρ ℓ) :
    ansCls q0 p c 0 = vecRep q0 p (ocv c) := by
  rw [ansCls, show (0 : Fin ℓ → ℤ) = fun _ => 0 from rfl, resRep_zero hm, add_zero]

lemma ansCls_two_mul (hm : CRTModuli (mods q0 p)) {ρ : ℕ} (c : OC q0 ρ ℓ) (a : Fin ℓ → ℤ) :
    ansCls q0 p c (fun j => 2 * a j) = vecRep q0 p (ocv c + Fin.cons 0 a) := by
  rw [ansCls, resRep_two_mul hm, vecRep_add hm]

lemma ansCls_colB (hm : CRTModuli (mods q0 p)) {ρ : ℕ} (ρ' : ℕ) (c : OC q0 ρ ℓ)
    (s : Fin ℓ → Fin (rCount (ρ' - 1))) :
    ansCls q0 p c (fun j => 2 * noiseOf (ρ' - 1) (s j)) = vecRep q0 p (colB ρ' s c) := by
  rw [ansCls_two_mul hm]
  congr 1; funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [ocv, colB, add_comm]

lemma ansCls_pOf (hm : CRTModuli (mods q0 p)) {ρ : ℕ} (ρ' : ℕ) (Pc : Fin ℓ → OC q0 ρ ℓ)
    (i : Fin ℓ) :
    ansCls q0 p (Pc i) (fun j => δ i j * 2 ^ (ρ' + 1)) = vecRep q0 p (pOf ρ' Pc i) := by
  rw [show (fun j => δ i j * (2 : ℤ) ^ (ρ' + 1)) = fun j => 2 * (δ i j * 2 ^ ρ') by
    funext j; ring, ansCls_two_mul hm]
  congr 1; funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [ocv, pOf, piCol]

/-- The key classes of `B` in vector form. -/
lemma kdOf_eq (hm : CRTModuli (mods q0 p)) {ρ : ℕ} (ρ' : ℕ) (k : KCo q0 ρ ρ' ℓ τ) :
    kdOf q0 p ρ' k = (fun i => vecRep q0 p (colB ρ' (k.1 i) (k.2.1 i)),
      fun i => vecRep q0 p (ocv (k.2.2.1 i)) + resRep q0 p (δ i),
      fun i => vecRep q0 p (pOf ρ' k.2.2.2 i)) := by
  simp only [kdOf, ansCls_colB hm, ansCls_pOf hm]
  rfl

/-- **`B`'s view with `v = 0` in the common shape.** -/
theorem bJ0_eq (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α' : ℕ) :
    bJ ρ ρ' α' q0 p (PMF.pure 0) (τ := τ) =
      gameH q0 p ρ ρ' α' (xdB q0 ρ ρ') (cdB q0 p ρ ρ') := by
  rw [bJ_eq hm]
  unfold chalPart gameH xdB cdB
  simp only [PMF.pure_bind, kdOf_eq hm, ansCls_zero hm, ansCls_two_mul hm, ← vecRep_add hm]
  rw [uniform_prod, uniform_prod (α := Fin τ → OC q0 ρ ℓ), uniform_prod (α := Fin ℓ → OC q0 ρ ℓ)]
  conv_rhs => rw [uniform_prod]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp, Function.comp_def,
    add_assoc]
  simp only [PMF.bind_comm (uniform (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1))))]
  simp only [PMF.bind_comm (uniform (Fin τ → OC q0 ρ ℓ))]
  rfl

/-- Smudging the last `ℓ` coordinates of `(q, w)` by `z` with `|z_j| ⩽ Z`. -/
theorem tv_cons_shift {β : Type*} (q : ℤ) (z : Fin ℓ → ℤ) (Z : ℕ) (hz : ∀ j, |z j| ≤ Z) (r : ℕ)
    (F : (Fin (ℓ + 1) → ℤ) → β) :
    tv ((uniform (Fin ℓ → Fin (rCount r))).map fun w =>
        F (Fin.cons q fun j => noiseOf r (w j) + z j))
      ((uniform (Fin ℓ → Fin (rCount r))).map fun w => F (Fin.cons q fun j => noiseOf r (w j))) ≤
      (ℓ * Z : ENNReal) / rCount r := by
  refine (tv_shift_vec (rCount r) ((2 : ℤ) ^ r - 1) z fun y => F (Fin.cons q y)).trans ?_
  calc ∑ j, ((z j).natAbs : ENNReal) / (rCount r : ℕ)
      ≤ ∑ _j : Fin ℓ, (Z : ENNReal) / (rCount r : ℕ) := by
        gcongr with j
        have h2 : ((z j).natAbs : ℤ) ≤ Z := by rw [Int.natCast_natAbs]; exact hz j
        have : (z j).natAbs ≤ Z := by exact_mod_cast h2
        exact_mod_cast this
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

lemma abs_noiseOf_le (ρ : ℕ) (x : Fin (rCount ρ)) : |noiseOf ρ x| ≤ ((2 ^ ρ - 1 : ℕ) : ℤ) := by
  have h := abs_noiseOf_lt ρ x
  have h2 : ((2 ^ ρ - 1 : ℕ) : ℤ) = 2 ^ ρ - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [h2]; omega

/-- **The columns of `X`**: `Δ(xdB, xd3) ⩽ τ·ℓ(2^ρ − 1)/(2^{ρ'} − 1)`. -/
theorem tv_xdB [NeZero q0] (ρ ρ' : ℕ) :
    tv (xdB q0 ρ ρ' (ℓ := ℓ) (τ := τ)) (xd3 q0 ρ') ≤
      (τ * (ℓ * (2 ^ ρ - 1 : ℕ)) : ENNReal) / rCount (ρ' - 1) := by
  have h1 : xdB q0 ρ ρ' (ℓ := ℓ) (τ := τ) = piDist fun _ : Fin τ =>
      (uniform ((Fin ℓ → Fin (rCount (ρ' - 1))) × OC q0 ρ ℓ)).map fun x => colB ρ' x.1 x.2 := by
    rw [xdB, ← uniform_map_equiv (Equiv.arrowProdEquivProdArrow (Fin τ)
      (fun _ => Fin ℓ → Fin (rCount (ρ' - 1))) (fun _ => OC q0 ρ ℓ)), PMF.map_comp]
    exact uniform_map_pi
      (fun _ (x : (Fin ℓ → Fin (rCount (ρ' - 1))) × OC q0 ρ ℓ) => colB ρ' x.1 x.2)
  have h2 : xd3 q0 ρ' (ℓ := ℓ) (τ := τ) =
      piDist fun _ : Fin τ => (uniform (ColCoin q0 (ρ' - 1) ℓ)).map xcol := by
    rw [xd3]; exact uniform_map_pi (fun _ => xcol)
  have hcol : tv ((uniform ((Fin ℓ → Fin (rCount (ρ' - 1))) × OC q0 ρ ℓ)).map fun x =>
      colB ρ' x.1 x.2) ((uniform (ColCoin q0 (ρ' - 1) ℓ)).map xcol) ≤
        (ℓ * (2 ^ ρ - 1 : ℕ) : ENNReal) / rCount (ρ' - 1) := by
    rw [← uniform_map_equiv (Equiv.prodComm (OC q0 ρ ℓ) (Fin ℓ → Fin (rCount (ρ' - 1)))),
      ← uniform_map_equiv (Equiv.prodComm (Fin q0) (Fin ℓ → Fin (rCount (ρ' - 1)))),
      PMF.map_comp, PMF.map_comp, uniform_prod (α := OC q0 ρ ℓ), uniform_prod (α := Fin q0),
      uniform_prod (α := Fin q0)]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    refine tv_bind_right _ _ _ fun q _ => ?_
    rw [← PMF.bind_const (uniform (Fin ℓ → Fin (rCount ρ))) (PMF.map _ _)]
    refine tv_bind_right _ _ _ fun r _ => ?_
    exact tv_cons_shift (((q : ℕ) : ℤ)) (fun j => noiseOf ρ (r j)) _ (fun j => abs_noiseOf_le ρ _)
      (ρ' - 1) id
  rw [h1, h2]
  refine (tv_piDist_le _ _).trans ?_
  calc ∑ _i : Fin τ, _ ≤ ∑ _i : Fin τ, (ℓ * (2 ^ ρ - 1 : ℕ) : ENNReal) / rCount (ρ' - 1) :=
        sum_le_sum fun i _ => hcol
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, mul_div_assoc,
        mul_div_assoc]

/-- `q ↦ q − a mod q_0` on the coins of an answer. -/
noncomputable def eShift {ρ : ℕ} [NeZero q0] (a : ℤ) : OC q0 ρ ℓ ≃ OC q0 ρ ℓ :=
  Equiv.ofBijective (fun c => (shiftQ q0 1 (-a) c.1, c.2))
    (Finite.injective_iff_bijective.1 fun c c' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (shiftQ_injective q0 (Nat.coprime_one_right q0) _ h.1) h.2)

lemma vecRep_cons_modEq (hm : CRTModuli (mods q0 p)) {a b : ℤ} (h : a ≡ b [ZMOD q0])
    (y : Fin ℓ → ℤ) : vecRep q0 p (Fin.cons a y) = vecRep q0 p (Fin.cons b y) := by
  rw [← vecRep_cons_emod hm a, show a % q0 = b % q0 from h, vecRep_cons_emod hm]

/-- The quotient of `z` absorbs the one of `O(2w)` and of `E`. -/
lemma vecRep_eShift (hm : CRTModuli (mods q0 p)) [NeZero q0] {ρ : ℕ} (zc cw : OC q0 ρ ℓ)
    (n : Fin ℓ → ℤ) (E : Fin (ℓ + 1) → ℤ) :
    vecRep q0 p (ocv zc + ocv (eShift (((zc.1 : ℕ) : ℤ) + E 0) cw) + Fin.cons 0 n + E) =
      vecRep q0 p (Fin.cons ((cw.1 : ℕ) : ℤ) fun j =>
        n j + (noiseOf ρ (zc.2 j) + noiseOf ρ (cw.2 j) + E j.succ)) := by
  have hv : ocv zc + ocv (eShift (((zc.1 : ℕ) : ℤ) + E 0) cw) + Fin.cons 0 n + E =
      Fin.cons (((zc.1 : ℕ) : ℤ) +
          ((shiftQ q0 1 (-(((zc.1 : ℕ) : ℤ) + E 0)) cw.1 : ℕ) : ℤ) + E 0)
        (fun j => n j + (noiseOf ρ (zc.2 j) + noiseOf ρ (cw.2 j) + E j.succ)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [ocv, eShift] <;> ring
  rw [hv]
  refine vecRep_cons_modEq hm ?_ _
  rw [shiftQ_val]
  calc ((zc.1 : ℕ) : ℤ) +
        (((cw.1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + -(((zc.1 : ℕ) : ℤ) + E 0)) % q0 + E 0
      ≡ ((zc.1 : ℕ) : ℤ) +
        (((cw.1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + -(((zc.1 : ℕ) : ℤ) + E 0)) + E 0 [ZMOD q0] :=
        (Int.ModEq.add_left _ (Int.mod_modEq _ _)).add_right _
    _ = ((cw.1 : ℕ) : ℤ) := by push_cast; ring

/-- `f⁻¹(q, w)` with `q ← [0, q_0)`, `w ← (−2^{ρ'−1}, 2^{ρ'−1})^ℓ`, written over the coins of an
answer. -/
lemma cd3_eq [NeZero q0] (ρ ρ' : ℕ) : cd3 q0 p ρ' = (uniform (OC q0 ρ ℓ)).bind fun c =>
    (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun w =>
      vecRep q0 p (Fin.cons ((c.1 : ℕ) : ℤ) fun j => noiseOf (ρ' - 1) (w j)) := by
  rw [cd3, ← uniform_map_equiv (Equiv.prodComm (Fin q0) (Fin ℓ → Fin (rCount (ρ' - 1)))),
    PMF.map_comp, uniform_prod (α := Fin q0), uniform_prod (α := Fin q0)]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    Equiv.prodComm_apply, Prod.swap_prod_mk, PMF.bind_const]
  rfl

/-- **Smudging the challenge**: `z + O(2w) + E` with `z ← O(·)` is close to `f⁻¹(q, w)`,
`Δ ⩽ ℓ(2(2^ρ − 1) + Z_E)/(2^{ρ'} − 1)` when `|E_{j+1}| ⩽ Z_E`. -/
theorem tv_smudgeC (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' : ℕ) {β : Type*}
    (F : ZMod (x0Nat q0 p) → β) (E : Fin (ℓ + 1) → ℤ) (ZE : ℕ) (hE : ∀ j : Fin ℓ, |E j.succ| ≤ ZE) :
    tv ((uniform (OC q0 ρ ℓ)).bind fun zc =>
        (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun w => (uniform (OC q0 ρ ℓ)).map fun cw =>
          F (vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 (fun j => noiseOf (ρ' - 1) (w j)) + E)))
      ((uniform (OC q0 ρ ℓ)).bind fun c => (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun w =>
        F (vecRep q0 p (Fin.cons ((c.1 : ℕ) : ℤ) fun j => noiseOf (ρ' - 1) (w j)))) ≤
      (ℓ * (2 * (2 ^ ρ - 1) + ZE : ℕ) : ENNReal) / rCount (ρ' - 1) := by
  have hin : ∀ zc : OC q0 ρ ℓ,
      ((uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun w => (uniform (OC q0 ρ ℓ)).map fun cw =>
        F (vecRep q0 p (ocv zc + ocv cw + Fin.cons 0 (fun j => noiseOf (ρ' - 1) (w j)) + E))) =
      (uniform (OC q0 ρ ℓ)).bind fun cw => (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun w =>
        F (vecRep q0 p (Fin.cons ((cw.1 : ℕ) : ℤ) fun j =>
          noiseOf (ρ' - 1) (w j) + (noiseOf ρ (zc.2 j) + noiseOf ρ (cw.2 j) + E j.succ))) := by
    intro zc
    conv_lhs =>
      simp only [← PMF.bind_pure_comp]
      rw [PMF.bind_comm, ← uniform_map_equiv (eShift (((zc.1 : ℕ) : ℤ) + E 0) (ρ := ρ) (ℓ := ℓ)),
        PMF.bind_map]
    simp only [Function.comp_def, vecRep_eShift hm]
    rfl
  conv_lhs => arg 2; rw [← PMF.bind_const (uniform (OC q0 ρ ℓ)) ((uniform (OC q0 ρ ℓ)).bind _)]
  refine tv_bind_right _ _ _ fun zc _ => ?_
  rw [hin]
  refine tv_bind_right _ _ _ fun cw _ => ?_
  refine tv_cons_shift _ _ _ (fun j => ?_) (ρ' - 1) (fun y => F (vecRep q0 p y))
  have h1 := abs_noiseOf_le ρ (zc.2 j)
  have h2 := abs_noiseOf_le ρ (cw.2 j)
  have h3 := hE j
  have h4 : ((2 * (2 ^ ρ - 1) + ZE : ℕ) : ℤ) = 2 * ((2 ^ ρ - 1 : ℕ) : ℤ) + ZE := by push_cast; ring
  rw [h4]
  exact (abs_add_le _ _).trans (by linarith [abs_add_le (noiseOf ρ (zc.2 j)) (noiseOf ρ (cw.2 j))])

/-- **The challenge**: `Δ(cdB, cd3) ⩽ ℓ·2(2^ρ − 1)/(2^{ρ'} − 1)`. -/
theorem tv_cdB (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' : ℕ) :
    tv (cdB q0 p ρ ρ') (cd3 q0 p ρ') ≤
      (ℓ * (2 * (2 ^ ρ - 1) : ℕ) : ENNReal) / rCount (ρ' - 1) := by
  have h := tv_smudgeC hm ρ ρ' id 0 0 (fun j => by simp)
  simp only [add_zero, id] at h
  rw [cd3_eq ρ ρ', cdB]
  exact h

/-- The common shape is `1`-Lipschitz in `(Xd, cd)`. -/
theorem tv_gameH [NeZero q0] (ρ ρ' α' : ℕ) (Xd Xd' : PMF (Fin τ → Fin (ℓ + 1) → ℤ))
    (cd cd' : PMF (ZMod (x0Nat q0 p))) :
    tv (gameH q0 p ρ ρ' α' Xd cd) (gameH q0 p ρ ρ' α' Xd' cd') ≤ tv Xd Xd' + tv cd cd' := by
  refine (tv_triangle _ (gameH q0 p ρ ρ' α' Xd' cd) _).trans (add_le_add ?_ ?_)
  · refine tv_bind_right _ _ _ fun X'c _ => tv_bind_right _ _ _ fun Pc _ => ?_
    exact tv_bind_left _ _ _
  · refine tv_bind_right _ _ _ fun X'c _ => tv_bind_right _ _ _ fun Pc _ =>
      tv_bind_right _ _ _ fun X _ => ?_
    exact tv_bind_left _ _ _

/-- The bound of `tv_bJ0_game3`. -/
noncomputable def epsB0 (ℓ τ ρ ρ' : ℕ) : ENNReal :=
  (τ * (ℓ * (2 ^ ρ - 1 : ℕ)) : ENNReal) / rCount (ρ' - 1) +
    (ℓ * (2 * (2 ^ ρ - 1) : ℕ) : ENNReal) / rCount (ρ' - 1)

/-- **`B` with `v_0 = 0` simulates Game₃** up to `epsB0`. -/
theorem tv_bJ0_game3 (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' α' : ℕ) :
    tv (bJ ρ ρ' α' q0 p (vSecret ℓ false) (τ := τ)) (game3J q0 p ρ ρ' α') ≤ epsB0 ℓ τ ρ ρ' := by
  rw [show vSecret ℓ false = PMF.pure 0 by simp [vSecret], bJ0_eq hm, game3J_eq]
  exact (tv_gameH _ _ _ _ _ _ _).trans (add_le_add (tv_xdB ρ ρ') (tv_cdB hm ρ ρ'))

end

end FheSchemes.BatchDGHV
