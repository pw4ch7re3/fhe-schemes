/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Games

/-!
# Claims 1–3 of [CLT13, §3.4] (Game₀ → Game₃)

Fix coprime `q_0`, `p⃗` and the part of the key that defines the lattice: the vectors
`Π_j = (q_{Π_j}, ϖ_{j,·} + δ_{j,·}2^{ρ'})` and the `x'_i`. The `τ` columns `X_i` of `X` are
fresh. In `ℤ/x_0ℤ` (via `f⁻¹`), Game₀ gives `c_0 = f⁻¹(X·b) + Σ_j b'_j·Π_j` (`gameL0`).

* **Claim 1** (`tv_L0_L1`): `f⁻¹(X·b)` is replaced by `f⁻¹(s([X·b]))` (`s` the section of
  `Y = ℤ^{ℓ+1}/(Π')`): the difference is `Σ_j y_j·Π_j` with `|y_j| ⩽ τ(2^α − 1) + 2`, absorbed
  by `b'`: distance `⩽ ℓ(τ(2^α−1)+2)/(2^{α'+1}−1)`.
* **Claim 2** (`tv_L1_L2`): `[X·b] = h_{[X]}(b)` is replaced by a uniform `u ∈ Y`: distance
  `⩽ Δ(([X_i])_i, U(Y^τ)) + E_{g←U(Y^τ)} Δ(h_g(b), U(Y))`, i.e. Lemma 8 plus Lemma 9.
* **Claim 3** (`tv_L2_L3`, `tv_L3_L4`): `u` is replaced by `[v]` for `v ← [0, q_0) ×
  (−2^{ρ'−1}, 2^{ρ'−1})^ℓ` (one column of Lemma 8), then `f⁻¹(s([v]))` by `f⁻¹(v)`
  (`|y_j| ⩽ 3`, absorbed by `b'`).
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ} {β : Type*}

/-- Coins of one column `(r, q) ↦ (q, r)` with noise of size `r`. -/
abbrev ColCoin (q0 r ℓ : ℕ) := (Fin ℓ → Fin (rCount r)) × Fin q0

/-- The column `(q, r_0, …, r_{ℓ−1})`. -/
def xcol {q0 r : ℕ} (c : ColCoin q0 r ℓ) : Fin (ℓ + 1) → ℤ :=
  Fin.cons ((c.2 : ℕ) : ℤ) fun j => noiseOf r (c.1 j)

lemma abs_xcol_succ_le {q0 r : ℕ} (c : ColCoin q0 r ℓ) (k : Fin ℓ) :
    |xcol c k.succ| ≤ 2 ^ r - 1 := by
  simp only [xcol, Fin.cons_succ]
  have := abs_noiseOf_lt r (c.1 k)
  omega

lemma noiseOf_eq_cen (α : ℕ) (j : Fin (rCount α)) : noiseOf α j = cen (2 ^ α - 1) j := by
  simp only [noiseOf, cen]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
  ring

section
variable (q0 : ℕ) (p : Fin ℓ → ℕ) [NeZero q0]
variable (ρ ρ' α α' : ℕ) (cq : Fin ℓ → ℤ) (w : Fin ℓ → Fin ℓ → ℤ) (X' : Fin ℓ → Fin (ℓ + 1) → ℤ)

/-- `Σ_j b'_j·Π_j`. -/
noncomputable def piSum (b' : Fin ℓ → Fin (rCount α')) : ZMod (x0Nat q0 p) :=
  ∑ j, noiseOf α' (b' j) • vecRep q0 p (piCol cq ρ' w j)

/-- The key with columns `X` and the fixed `X'`, `Π`. -/
noncomputable def pkOfX (X : Fin τ → Fin (ℓ + 1) → ℤ) : PublicKey ℓ τ :=
  keyV q0 p X X' (piCol cq ρ' w)

/-- The vector `X·b = Σ_i b_i·X_i`. -/
def xb (xc : Fin τ → ColCoin q0 (ρ' - 1) ℓ) (b : Fin τ → Fin (rCount α)) : Fin (ℓ + 1) → ℤ :=
  ∑ i, noiseOf α (b i) • xcol (xc i)

/-- Game₀ for the fixed part: `c_0 = f⁻¹(X·b) + Σ_j b'_j·Π_j`. -/
noncomputable def gameL0 : PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc =>
    (uniform (Fin τ → Fin (rCount α))).bind fun b =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), vecRep q0 p (xb q0 ρ' α xc b) + piSum q0 p ρ' α' cq w b')

/-- Game₁: `f⁻¹(s([X·b]))`. -/
noncomputable def gameL1 : PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc =>
    (uniform (Fin τ → Fin (rCount α))).bind fun b =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i),
          vecRep q0 p (secY cq ρ' w (modB (piMat' q0 cq ρ' w) (xb q0 ρ' α xc b))) +
            piSum q0 p ρ' α' cq w b')

/-- Game₂: a uniform `u ∈ Y`. -/
noncomputable def gameL2 [Fintype (ZQuot (piMat' q0 cq ρ' w))] [Nonempty (ZQuot (piMat' q0 cq ρ' w))] :
    PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc =>
    (uniform (ZQuot (piMat' q0 cq ρ' w))).bind fun u =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), vecRep q0 p (secY cq ρ' w u) + piSum q0 p ρ' α' cq w b')

/-- Game₃ (first half): `u = [v]`, `v ← [0, q_0) × (−2^{ρ'−1}, 2^{ρ'−1})^ℓ`. -/
noncomputable def gameL3 : PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc =>
    (uniform (ColCoin q0 (ρ' - 1) ℓ)).bind fun v =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i),
          vecRep q0 p (secY cq ρ' w (modB (piMat' q0 cq ρ' w) (xcol v))) + piSum q0 p ρ' α' cq w b')

/-- Game₃: `c_0 = f⁻¹(v) + Σ_j b'_j·Π_j`. -/
noncomputable def gameL4 : PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc =>
    (uniform (ColCoin q0 (ρ' - 1) ℓ)).bind fun v =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), vecRep q0 p (xcol v) + piSum q0 p ρ' α' cq w b')

/-- **Smudging by `b'`**: shifting `b'` by `y` with `|y_j| ⩽ Z`. -/
theorem tv_piSum_shift (F : ZMod (x0Nat q0 p) → β) (base : ZMod (x0Nat q0 p)) (y : Fin ℓ → ℤ)
    (Z : ℕ) (hy : ∀ j, |y j| ≤ Z) :
    tv ((uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        F (base + ∑ j, y j • vecRep q0 p (piCol cq ρ' w j) + piSum q0 p ρ' α' cq w b'))
      ((uniform (Fin ℓ → Fin (rCount α'))).map fun b' => F (base + piSum q0 p ρ' α' cq w b')) ≤
      (ℓ * Z : ENNReal) / rCount α' := by
  have h := tv_shift_vec (rCount α') ((2 : ℤ) ^ α' - 1) y
    (fun t => F (base + ∑ j, t j • vecRep q0 p (piCol cq ρ' w j)))
  have e1 : ∀ b' : Fin ℓ → Fin (rCount α'),
      base + ∑ j, y j • vecRep q0 p (piCol cq ρ' w j) + piSum q0 p ρ' α' cq w b' =
        base + ∑ j, (((b' j : ℕ) : ℤ) - (2 ^ α' - 1) + y j) • vecRep q0 p (piCol cq ρ' w j) := by
    intro b'
    simp only [piSum, noiseOf, add_smul, sum_add_distrib]
    abel
  simp only [e1]
  refine h.trans ?_
  calc ∑ j, ((y j).natAbs : ENNReal) / (rCount α' : ℕ)
      ≤ ∑ _j : Fin ℓ, (Z : ENNReal) / (rCount α' : ℕ) := by
        gcongr with j
        have h2 : ((y j).natAbs : ℤ) ≤ Z := by rw [Int.natCast_natAbs]; exact hy j
        have : (y j).natAbs ≤ Z := by exact_mod_cast h2
        exact_mod_cast this
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

lemma one_le_rho' {ρ ρ' : ℕ} (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (j : Fin ℓ) : 1 ≤ ρ' := by
  by_contra h0
  have : ρ' = 0 := by omega
  subst this
  have h1 : 1 ≤ ℓ := Fin.pos j
  have : 2 ^ 2 ≤ 2 ^ (ρ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp at hP; nlinarith

/-- `|(X·b)_{k+1}| ⩽ τ(2^α − 1)(2^{ρ'−1} − 1)`. -/
lemma abs_xb_succ_le (xc : Fin τ → ColCoin q0 (ρ' - 1) ℓ) (b : Fin τ → Fin (rCount α))
    (k : Fin ℓ) : |xb q0 ρ' α xc b k.succ| ≤ τ * ((2 ^ α - 1) * (2 ^ (ρ' - 1) - 1)) := by
  simp only [xb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |noiseOf α (b i) * xcol (xc i) k.succ|
      ≤ ∑ _i : Fin τ, ((2 : ℤ) ^ α - 1) * (2 ^ (ρ' - 1) - 1) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := abs_noiseOf_lt α (b i)
        have h2 := abs_xcol_succ_le (xc i) k
        exact mul_le_mul (by omega) h2 (abs_nonneg _)
          (by have : (1 : ℤ) ≤ 2 ^ α := one_le_pow₀ (by norm_num); linarith)
    _ = _ := by simp

/-- **Claim 1** ([CLT13, App. B.3]). -/
theorem tv_L0_L1 (hm : CRTModuli (mods q0 p)) (hw : ∀ i j, |w i j| < 2 ^ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') :
    tv (gameL0 q0 p ρ' α α' cq w X' (τ := τ)) (gameL1 q0 p ρ' α α' cq w X') ≤
      (ℓ * (τ * (2 ^ α - 1) + 2 : ℕ) : ENNReal) / rCount α' := by
  refine tv_bind_right _ _ _ fun xc _ => tv_bind_right _ _ _ fun b _ => ?_
  obtain ⟨y, hy, hv⟩ := vecRep_eq_sec_add cq w hm hw hP (xb q0 ρ' α xc b)
    (abs_xb_succ_le q0 ρ' α xc b)
  rw [hv]
  refine tv_piSum_shift q0 p ρ' α' cq w (fun g => (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), g))
    _ y _ fun j => ?_
  have hρ' := one_le_rho' hP j
  have h2 : (2 : ℤ) ^ ρ' = 2 * 2 ^ (ρ' - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
  have hA : (1 : ℤ) ≤ 2 ^ α := one_le_pow₀ (by norm_num)
  have hyj := hy j
  push_cast
  have key : 2 ^ (ρ' - 1) * |y j| ≤ 2 ^ (ρ' - 1) * ((τ : ℤ) * (2 ^ α - 1) + 2) := by
    have hτ : (0 : ℤ) ≤ τ * (2 ^ α - 1) := by positivity
    nlinarith
  have := le_of_mul_le_mul_left key hpos
  rw [Nat.cast_sub Nat.one_le_two_pow] at *
  push_cast at *
  linarith

/-- `[X·b] = h_{[X]}(b)` (the hash `h_G` of Lemma 9, `A = 2^α − 1`). -/
lemma modB_xb (xc : Fin τ → ColCoin q0 (ρ' - 1) ℓ) (b : Fin τ → Fin (rCount α)) :
    modB (piMat' q0 cq ρ' w) (xb q0 ρ' α xc b) =
      linHash (2 ^ α - 1) (fun i => modB (piMat' q0 cq ρ' w) (xcol (xc i))) b := by
  simp only [xb, linHash, ← noiseOf_eq_cen]
  change QuotientAddGroup.mk' _ _ = _
  rw [map_sum]
  simp only [map_zsmul]
  rfl

/-- The columns `[X_i]` are `iid colDist`. -/
lemma uniform_map_cols :
    (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).map
        (fun xc i => modB (piMat' q0 cq ρ' w) (xcol (xc i))) =
      iid (colDist q0 cq ρ' w) τ := by
  rw [uniform_map_pi (fun _ (c : ColCoin q0 (ρ' - 1) ℓ) => modB (piMat' q0 cq ρ' w) (xcol c)),
    iid_eq_piDist]
  congr 1; funext _
  rw [colDist, uniform_prod, PMF.map_bind]
  congr 1; funext r
  rw [PMF.map_comp]; rfl

lemma card_ibox_piMat_le (hw : ∀ i j, |w i j| < 2 ^ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') :
    #(ibox (repWidth (piMat ρ' w))) ≤ 2 ^ ((ρ' + 2) * ℓ) := by
  rw [card_ibox, pow_mul]
  calc ∏ i, (2 * repWidth (piMat ρ' w) i + 1).toNat ≤ ∏ _i : Fin ℓ, 2 ^ (ρ' + 2) := by
        refine prod_le_prod' fun i _ => ?_
        have h := (piMat_margin ρ' w hw hP i).2
        have h0 : 0 ≤ |piMat ρ' w i i| + offDiag (piMat ρ' w) i :=
          add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
        have h4 : (2 : ℤ) ^ (ρ' + 2) = 4 * 2 ^ ρ' := by rw [pow_add]; ring
        have h1 : 2 * repWidth (piMat ρ' w) i + 1 ≤ 2 ^ (ρ' + 2) := by
          unfold repWidth; have : (1 : ℤ) ≤ 2 ^ ρ' := one_le_pow₀ (by norm_num); omega
        have : ((2 * repWidth (piMat ρ' w) i + 1).toNat : ℤ) ≤ ((2 ^ (ρ' + 2) : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (by unfold repWidth; omega)]; push_cast; exact h1
        exact_mod_cast this
    _ = _ := by simp

/-- The bound of Claim 2 in the parameters: Lemma 8 (`eps8`) and Lemma 9 with `|Y| ⩽ q_0·2^{(ρ'+2)ℓ}`,
`|Y/K| ⩽ 2^{(ρ'+2)ℓ}`. -/
noncomputable def epsClaim2 (q0 ℓ τ ρ ρ' α : ℕ) : ℝ :=
  eps8 ℓ τ ρ ρ' + eps9 (q0 * 2 ^ ((ρ' + 2) * ℓ)) (2 ^ ((ρ' + 2) * ℓ)) ((ρ' + 2) * ℓ) (2 ^ α - 1) τ

/-- **Claim 2** ([CLT13, App. B.4]): `[X·b]` is replaced by a uniform `u ∈ Y`. -/
theorem tv_L1_L2 (hm : CRTModuli (mods q0 p)) (hw : ∀ i j, |w i j| < 2 ^ ρ) (hℓ : 1 ≤ ℓ)
    (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ)
    (hrough : ∀ r, r.Prime → r ∣ q0 → 2 * (2 ^ α - 1) < r)
    [Fintype (ZQuot (piMat' q0 cq ρ' w))] [Nonempty (ZQuot (piMat' q0 cq ρ' w))] :
    tv (gameL1 q0 p ρ' α α' cq w X' (τ := τ)) (gameL2 q0 p ρ' α' cq w X') ≤
      ENNReal.ofReal (epsClaim2 q0 ℓ τ ρ ρ' α) := by
  classical
  have hB : DiagDom (piMat ρ' w) := fun i => by
    have := (piMat_margin ρ' w hw hP i).1
    have : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
    linarith
  have hq := q0_pos hm
  set A := 2 ^ α - 1
  set gs : (Fin τ → ColCoin q0 (ρ' - 1) ℓ) → Fin τ → ZQuot (piMat' q0 cq ρ' w) :=
    fun xc i => modB (piMat' q0 cq ρ' w) (xcol (xc i))
  set K : (Fin τ → ColCoin q0 (ρ' - 1) ℓ) → ZQuot (piMat' q0 cq ρ' w) → PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
    fun xc u => (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
      (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), vecRep q0 p (secY cq ρ' w u) +
        piSum q0 p ρ' α' cq w b')
  set φ : (Fin τ → ZQuot (piMat' q0 cq ρ' w)) → ENNReal := fun g => tv ((uniform (Fin τ → Fin (2 * A + 1))).map
    (linHash A g)) (uniform (ZQuot (piMat' q0 cq ρ' w)))
  have e1 : gameL1 q0 p ρ' α α' cq w X' (τ := τ) = (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind
      fun xc => ((uniform (Fin τ → Fin (2 * A + 1))).map (linHash A (gs xc))).bind (K xc) := by
    unfold gameL1
    congr 1; funext xc
    rw [PMF.bind_map]
    congr 1; funext b
    simp only [Function.comp_apply, K, gs, modB_xb]
    rfl
  have e2 : gameL2 q0 p ρ' α' cq w X' (τ := τ) =
      (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).bind fun xc => (uniform (ZQuot (piMat' q0 cq ρ' w))).bind (K xc) := rfl
  rw [e1, e2]
  refine (tv_bind_right_le _ _ _).trans ?_
  have step1 : ∑' xc, uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ) xc *
      tv (((uniform (Fin τ → Fin (2 * A + 1))).map (linHash A (gs xc))).bind (K xc))
        ((uniform (ZQuot (piMat' q0 cq ρ' w))).bind (K xc)) ≤
      ∑' xc, uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ) xc * φ (gs xc) :=
    ENNReal.tsum_le_tsum fun xc => by gcongr; exact tv_bind_left _ _ _
  refine step1.trans ?_
  rw [← tsum_map_mul]
  refine (tsum_mul_le_add_tv _ (uniform (Fin τ → ZQuot (piMat' q0 cq ρ' w))) φ fun g => tv_le_one _ _).trans ?_
  have hmap : (uniform (Fin τ → ColCoin q0 (ρ' - 1) ℓ)).map gs = iid (colDist q0 cq ρ' w) τ :=
    uniform_map_cols q0 ρ' cq w
  rw [hmap]
  haveI : Fintype (ZQuot (piMat ρ' w)) := @Fintype.ofFinite _ (finite_zQuot _ hB)
  haveI : Fintype (genK q0 cq (piMat ρ' w)) := Fintype.ofFinite _
  haveI : Fintype (ZQuot (piMat' q0 cq ρ' w) ⧸ genK q0 cq (piMat ρ' w)) := Fintype.ofFinite _
  have h8 := lemma_8' (τ := τ) cq w hw hℓ hρ hP (q0 := q0)
  -- the average over a uniform key is the LHL distance
  have h9 := lemma_9_bound (τ := τ) cq (piMat ρ' w) hB hq A hτ hrough
  rw [tv_hashPair_eq] at h9
  have hsum : ∑' g, uniform (Fin τ → ZQuot (piMat' q0 cq ρ' w)) g * φ g =
      ∑ g, (Fintype.card (Fin τ → ZQuot (piMat' q0 cq ρ' w)) : ENNReal)⁻¹ *
        tv ((uniform (Fin τ → Fin (2 * A + 1))).map (linHash A g)) (uniform (ZQuot (piMat' q0 cq ρ' w))) := by
    rw [tsum_fintype]; rfl
  rw [hsum]
  have hne : ∑ g, (Fintype.card (Fin τ → ZQuot (piMat' q0 cq ρ' w)) : ENNReal)⁻¹ *
      tv ((uniform (Fin τ → Fin (2 * A + 1))).map (linHash A g)) (uniform (ZQuot (piMat' q0 cq ρ' w))) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun g _ => ENNReal.mul_ne_top (by simp) ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _)
  have hI := card_ibox_piMat_le (ρ := ρ) (ρ' := ρ') (w := w) hw hP
  have h9' : eps9 (q0 * #(ibox (repWidth (piMat ρ' w)))) #(ibox (repWidth (piMat ρ' w)))
      (Nat.log 2 #(ibox (repWidth (piMat ρ' w)))) A τ ≤
      eps9 (q0 * 2 ^ ((ρ' + 2) * ℓ)) (2 ^ ((ρ' + 2) * ℓ)) ((ρ' + 2) * ℓ) A τ := by
    unfold eps9
    have hlog : Nat.log 2 #(ibox (repWidth (piMat ρ' w))) ≤ (ρ' + 2) * ℓ :=
      (Nat.log_mono_right hI).trans (by rw [Nat.log_pow (by norm_num)])
    gcongr
  calc ∑ g, (Fintype.card (Fin τ → ZQuot (piMat' q0 cq ρ' w)) : ENNReal)⁻¹ *
        tv ((uniform (Fin τ → Fin (2 * A + 1))).map (linHash A g)) (uniform (ZQuot (piMat' q0 cq ρ' w))) +
        tv (iid (colDist q0 cq ρ' w) τ) (uniform (Fin τ → ZQuot (piMat' q0 cq ρ' w)))
      ≤ ENNReal.ofReal (eps9 (q0 * 2 ^ ((ρ' + 2) * ℓ)) (2 ^ ((ρ' + 2) * ℓ)) ((ρ' + 2) * ℓ) A τ) +
        ENNReal.ofReal (eps8 ℓ τ ρ ρ') := by
        gcongr
        · rw [← ENNReal.ofReal_toReal hne]
          exact ENNReal.ofReal_le_ofReal (h9.trans h9')
    _ = ENNReal.ofReal (epsClaim2 q0 ℓ τ ρ ρ' α) := by
        rw [epsClaim2, add_comm, ENNReal.ofReal_add]
        · unfold eps8; positivity
        · unfold eps9; positivity

/-- **Claim 3**, first half ([CLT13, App. B.7]): a uniform `u ∈ Y` is replaced by `[v]`. -/
theorem tv_L2_L3 (hm : CRTModuli (mods q0 p)) (hw : ∀ i j, |w i j| < 2 ^ ρ) (hℓ : 1 ≤ ℓ)
    (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    [Fintype (ZQuot (piMat' q0 cq ρ' w))] [Nonempty (ZQuot (piMat' q0 cq ρ' w))] :
    tv (gameL2 q0 p ρ' α' cq w X' (τ := τ)) (gameL3 q0 p ρ' α' cq w X') ≤
      ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') := by
  classical
  have hB : DiagDom (piMat ρ' w) := fun i => by
    have := (piMat_margin ρ' w hw hP i).1
    have : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
    linarith
  haveI : Fintype (ZQuot (piMat ρ' w)) := @Fintype.ofFinite _ (finite_zQuot _ hB)
  haveI : Fintype (genK q0 cq (piMat ρ' w)) := Fintype.ofFinite _
  haveI : Fintype (ZQuot (piMat' q0 cq ρ' w) ⧸ genK q0 cq (piMat ρ' w)) := Fintype.ofFinite _
  refine tv_bind_right _ _ _ fun xc _ => ?_
  have hcol : (uniform (ColCoin q0 (ρ' - 1) ℓ)).map (fun c => modB (piMat' q0 cq ρ' w) (xcol c)) =
      colDist q0 cq ρ' w := by
    rw [colDist, uniform_prod, PMF.map_bind]
    congr 1; funext r
    rw [PMF.map_comp]; rfl
  have e3 : ((uniform (ColCoin q0 (ρ' - 1) ℓ)).bind fun v =>
      (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i),
          vecRep q0 p (secY cq ρ' w (modB (piMat' q0 cq ρ' w) (xcol v))) + piSum q0 p ρ' α' cq w b')) =
      (colDist q0 cq ρ' w).bind fun u => (uniform (Fin ℓ → Fin (rCount α'))).map fun b' =>
        (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), vecRep q0 p (secY cq ρ' w u) +
          piSum q0 p ρ' α' cq w b') := by
    rw [← hcol, PMF.bind_map]; rfl
  rw [e3, tv_comm]
  exact (tv_bind_left _ _ _).trans (tv_colDist_le cq w hw hℓ hρ hP)

/-- **Claim 3**, second half: `f⁻¹(s([v]))` is replaced by `f⁻¹(v)` (`|y_j| ⩽ 3`). -/
theorem tv_L3_L4 (hm : CRTModuli (mods q0 p)) (hw : ∀ i j, |w i j| < 2 ^ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') :
    tv (gameL3 q0 p ρ' α' cq w X' (τ := τ)) (gameL4 q0 p ρ' α' cq w X') ≤
      (ℓ * (3 : ℕ) : ENNReal) / rCount α' := by
  refine tv_bind_right _ _ _ fun xc _ => tv_bind_right _ _ _ fun v _ => ?_
  obtain ⟨y, hy, hv⟩ := vecRep_eq_sec_add cq w hm hw hP (xcol v) (abs_xcol_succ_le v)
  rw [hv, tv_comm]
  refine tv_piSum_shift q0 p ρ' α' cq w (fun g => (pkOfX q0 p ρ' cq w X' fun i => xcol (xc i), g))
    _ y _ fun j => ?_
  have hρ' := one_le_rho' hP j
  have h2 : (2 : ℤ) ^ ρ' = 2 * 2 ^ (ρ' - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
  have hyj := hy j
  have key : 2 ^ (ρ' - 1) * |y j| ≤ 2 ^ (ρ' - 1) * 3 := by nlinarith
  have := le_of_mul_le_mul_left key hpos
  push_cast
  linarith

end

end FheSchemes.BatchDGHV
