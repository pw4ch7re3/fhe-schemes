/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Variants.CompressedKeySecurity
import FheSchemes.Schemes.BatchDGHV.Security.Lemma2

/-!
# [CLT13, Theorem 3]: semantic security of the compressed scheme in the ROM

"**Theorem 3.** The previous encryption scheme is semantically secure under the EF-`ℓ`-dec-AGCD
assumption, in the random oracle model.

*Proof (sketch).* The proof is almost the same as in Section 3.3. Following the same strategy
as in [CNT12], the random oracle can be programmed so that the distribution of the public key is
statistically close to that of the batch scheme without compressed public keys."
([CLT13, App. D.2])

**The random oracle.** As in the formalization of [CNT12, Theorem 1], the oracle answers
`χ = f(se)` on the seeds of the public key are uniform in `[0, x_0)`; an adversary with oracle
access is an adversary that receives these values (`CPublicKey`) and draws the other answers
itself.

* `keyGenC`: the KeyGen of [CLT13, App. D.1] for fixed `(p⃗, q_0)`: independent elements
  `elemReal` for the `x_i` (residues `2r_{i,j}`), the `x'_i` (`2r'_{i,j} + δ_{i,j}`) and the `Π_i`
  (`2ϖ_{i,j} + δ_{i,j}·2^{ρ'+1}`); `pkeC D`: the scheme with `(p⃗, q_0) ← D`;
* `redC A`: from a public key of the batch scheme, draw `Δ ← [0, X)` and program
  `χ = x + Δ` for every element, then run `A`;
* `simKey_eq`: KeyGen of the batch scheme followed by this programming is the product of the
  simulated elements `elemSim`; so `tv_keyGenC_le` bounds the distance between the real and the
  programmed keys by `(τ + 2ℓ)` times the element bound `elem_tv_le`;
* `cpaAdv_le`: `Adv(A) ≤ Adv_batch(redC A) + 2·E_D[ε_key]`;
* `theorem_3`: with Lemma 2 (`lemma_2_gen`), `Adv(A)` is bounded by the advantages of two
  EF-`ℓ`-dec-AGCD adversaries plus statistically small terms.

The scope is that of Section 3.3 (the paper's "almost the same"): the somewhat homomorphic
public key `x_i, x'_i, Π_i`. The bootstrapping key (`u_i`, `σ_i`) is not covered by Theorem 1
either; its security needs the sparse subset sum and circular security assumptions of §4.
-/

namespace FheSchemes.BatchDGHV.Compressed

open PMF ApproxGCD Finset

variable {ℓ τ : ℕ}

/-! ### KeyGen as independent elements -/

/-- `π = ∏ p_j` as a natural number. -/
abbrev piN (p : Fin ℓ → ℕ) : ℕ := ∏ j, p j

/-- The residues `CRT(2r_{i,j})` of an `x_i`. -/
noncomputable def resX (ρ' : ℕ) (p : Fin ℓ → ℕ) (a : Fin ℓ → Fin (rCount (ρ' - 1))) : ℤ :=
  crt p fun j => 2 * noiseOf (ρ' - 1) (a j)

/-- The residues `CRT(2r'_{i,j} + δ_{i,j})` of an `x'_i`. -/
noncomputable def resX' (ρ : ℕ) (p : Fin ℓ → ℕ) (i : Fin ℓ) (a : Fin ℓ → Fin (rCount ρ)) : ℤ :=
  crt p fun j => 2 * noiseOf ρ (a j) + δ i j

/-- The residues `CRT(2ϖ_{i,j} + δ_{i,j}·2^{ρ'+1})` of a `Π_i`. -/
noncomputable def resPi (ρ ρ' : ℕ) (p : Fin ℓ → ℕ) (i : Fin ℓ) (a : Fin ℓ → Fin (rCount ρ)) :
    ℤ :=
  crt p fun j => 2 * noiseOf ρ (a j) + δ i j * 2 ^ (ρ' + 1)

/-- The compressed key from the pairs `(χ, Δ)` of its elements. -/
def mkC (x0 : ℤ) (u : Fin τ → ℤ × ℤ) (u' uP : Fin ℓ → ℤ × ℤ) : CPublicKey ℓ τ :=
  ⟨x0, fun i => (u i).1, fun i => (u' i).1, fun i => (uP i).1, fun i => (u i).2,
    fun i => (u' i).2, fun i => (uP i).2⟩

/-- Three independent families of elements. -/
noncomputable def assemble (x0 : ℤ) (F1 : PMF (Fin τ → ℤ × ℤ)) (F2 F3 : PMF (Fin ℓ → ℤ × ℤ)) :
    PMF (CPublicKey ℓ τ) :=
  F1.bind fun u => F2.bind fun u' => F3.map fun uP => mkC x0 u u' uP

/-- The default key outside the support of KeyGen. -/
def defaultC : CPublicKey ℓ τ := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- **Algorithm** (KeyGen of [CLT13, App. D.1] for fixed `(p⃗, q_0)`): `χ ← [0, x_0)`,
`ξ ← [0, 2^k/π)`, the noises, `Δ = [χ]_π + ξ·π − CRT(…)`, for each element. -/
noncomputable def keyGenC (k ρ ρ' : ℕ) (p : Fin ℓ → ℕ) (q0 : ℕ) : PMF (CPublicKey ℓ τ) :=
  if h : 0 < q0 ∧ 0 < piN p then
    haveI : NeZero q0 := ⟨h.1.ne'⟩
    haveI : NeZero (piN p) := ⟨h.2.ne'⟩
    assemble ((q0 : ℤ) * piN p)
      (piDist fun _ : Fin τ => elemReal (piN p) q0 (qCount k (piN p)) (uniform _) (resX ρ' p))
      (piDist fun i => elemReal (piN p) q0 (qCount k (piN p)) (uniform _) (resX' ρ p i))
      (piDist fun i => elemReal (piN p) q0 (qCount k (piN p)) (uniform _) (resPi ρ ρ' p i))
  else PMF.pure defaultC

/-- **Definition** (the compressed scheme with `(p⃗, q_0) ← D`). -/
noncomputable def pkeC (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k ρ ρ' α α' : ℕ) :
    PKE (CPublicKey ℓ τ) (Fin ℓ → ℕ) (Fin ℓ → ZMod 2) ℤ where
  keyGen := D.bind fun x => (keyGenC k ρ ρ' x.1 x.2).map fun pk => (pk, x.1)
  enc pk := encDist α α' pk.toPK

/-! ### The reduction -/

/-- **Algorithm** (programming the oracle): `χ = x + Δ` for each element. -/
def simC (pk : PublicKey ℓ τ) (d : Fin τ → ℤ) (d' dP : Fin ℓ → ℤ) : CPublicKey ℓ τ :=
  ⟨pk.x0, fun i => pk.x i + d i, fun i => pk.x' i + d' i, fun i => pk.Pi i + dP i, d, d', dP⟩

lemma toPK_simC (pk : PublicKey ℓ τ) (d : Fin τ → ℤ) (d' dP : Fin ℓ → ℤ) :
    (simC pk d d' dP).toPK = pk := by
  cases pk; simp [simC, CPublicKey.toPK]

/-- The programmed key: `Δ ← [0, 2^k)` for each element. -/
noncomputable def progKey (k : ℕ) (pk : PublicKey ℓ τ) : PMF (CPublicKey ℓ τ) :=
  (iid (icoU 0 (2 ^ k)) τ).bind fun d => (iid (icoU 0 (2 ^ k)) ℓ).bind fun d' =>
    (iid (icoU 0 (2 ^ k)) ℓ).map fun dP => simC pk d d' dP

/-- **Algorithm** (the adversary against the batch scheme built from `A`). -/
noncomputable def redC {σ : Type*} (k : ℕ)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) :
    CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ where
  choose pk := (progKey k pk).bind A.choose
  guess := A.guess


/-! ### The programmed key is a product of simulated elements -/

lemma elemSim_eq_uniform {B : Type} [Fintype B] [Nonempty B] (π Q X : ℕ) [NeZero Q] [NeZero X]
    (C : B → ℤ) :
    elemSim π Q X (uniform B) C = (uniform (Fin Q × B)).bind fun qb =>
      (icoU 0 X).map fun d => outC ((((qb.1 : ℕ) : ℤ)) * π + C qb.2) d := by
  unfold elemSim
  rw [uniform_prod, bind_bind, icoU, bind_map]
  simp only [Function.comp_def, bind_map, zero_add]

/-- **One family**: uniform quotients and residues followed by the programming is a product of
simulated elements. -/
theorem family_eq {n Q : ℕ} {B : Type} [Fintype B] [Nonempty B] [NeZero Q] (π X : ℕ) [NeZero X]
    (C : Fin n → B → ℤ) :
    ((uniform ((Fin n → Fin Q) × (Fin n → B))).bind fun a =>
      (iid (icoU 0 X) n).map fun d i => outC ((((a.1 i : ℕ) : ℤ)) * π + C i (a.2 i)) (d i)) =
    piDist fun i => elemSim π Q X (uniform B) (C i) := by
  simp only [elemSim_eq_uniform]
  rw [piDist_bind]
  simp only [← piDist_map_dep (icoU 0 X)]
  rw [← uniform_map_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin Q) fun _ => B),
    bind_map, ← iid_uniform, iid_eq_piDist, iid_eq_piDist]
  rfl


lemma piN_cast (p : Fin ℓ → ℕ) : ((piN p : ℕ) : ℤ) = ∏ j, (p j : ℤ) := by
  simp [piN]

/-- **KeyGen of the batch scheme followed by the programming** is the product of the simulated
elements. -/
theorem simKey_eq (k ρ ρ' : ℕ) (p : Fin ℓ → ℕ) (q0 : ℕ) [NeZero q0] :
    ((keyCoinsDist q0 ρ ρ' ℓ τ).bind fun kc => progKey k (keyOf ρ' p q0 kc)) =
      assemble ((q0 : ℤ) * piN p)
        (piDist fun _ : Fin τ => elemSim (piN p) q0 (2 ^ k) (uniform _) (resX ρ' p))
        (piDist fun i => elemSim (piN p) q0 (2 ^ k) (uniform _) (resX' ρ p i))
        (piDist fun i => elemSim (piN p) q0 (2 ^ k) (uniform _) (resPi ρ ρ' p i)) := by
  simp only [← family_eq]
  rw [keyCoinsDist, dif_neg (NeZero.ne q0), uniform_prod, bind_map, bind_bind]
  unfold assemble
  simp only [bind_bind, bind_map, map_bind, Function.comp_def]
  congr 1; funext a
  rw [uniform_prod]
  simp only [bind_bind, bind_map, Function.comp_def, progKey]
  conv_lhs =>
    enter [2, a1]
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1; funext d
  congr 1; funext a1
  rw [PMF.bind_comm]
  congr 1; funext d'
  congr 1; funext x
  rw [PMF.map_comp]
  congr 1; funext dP
  simp only [simC, mkC, keyOf, coinsOf, outC, resX, resX', resPi, piN_cast, Function.comp_apply]


/-! ### Distance between the real and the programmed keys -/

/-- Changing three independent families costs the sum of the three distances. -/
theorem tv_assemble (x0 : ℤ) (F1 G1 : PMF (Fin τ → ℤ × ℤ)) (F2 G2 F3 G3 : PMF (Fin ℓ → ℤ × ℤ)) :
    tv (assemble x0 F1 F2 F3) (assemble x0 G1 G2 G3) ≤ tv F1 G1 + tv F2 G2 + tv F3 G3 := by
  unfold assemble
  calc _ ≤ tv (F1.bind fun u => F2.bind fun u' => F3.map fun uP => mkC x0 u u' uP)
          (G1.bind fun u => F2.bind fun u' => F3.map fun uP => mkC x0 u u' uP) +
        tv (G1.bind fun u => F2.bind fun u' => F3.map fun uP => mkC x0 u u' uP)
          (G1.bind fun u => G2.bind fun u' => G3.map fun uP => mkC x0 u u' uP) := tv_triangle _ _ _
    _ ≤ tv F1 G1 + (tv F2 G2 + tv F3 G3) := by
        refine add_le_add (tv_bind_left _ _ _) (tv_bind_right _ _ _ fun u _ => ?_)
        refine (tv_triangle _ (G2.bind fun u' => F3.map fun uP => mkC x0 u u' uP) _).trans ?_
        refine add_le_add (tv_bind_left _ _ _) (tv_bind_right _ _ _ fun u' _ => tv_map _ _ _)
    _ = _ := by rw [add_assoc]

/-- The element bound of `elem_tv_le` with `X = 2^k`, `Ξ = ⌈2^k/π⌉`. -/
noncomputable def elemBound (π q0 k : ℕ) : ENNReal :=
  ((4 * (c0 π).natAbs : ℕ) : ENNReal) / (q0 * π : ℕ) +
    ((2 * qCount k π + 1 : ℕ) : ENNReal) / (q0 : ℕ) + ((4 * (2 * π) + π : ℕ) : ENNReal) / (2 ^ k : ℕ)

/-- **The real compressed key is close to the programmed key of the batch scheme**:
`d ≤ (τ + 2ℓ)·ε_elem`. -/
theorem tv_keyGenC_le (k ρ ρ' : ℕ) {p : Fin ℓ → ℕ} (hp : CRTModuli p) {q0 : ℕ} (hq0 : 0 < q0) :
    tv (keyGenC (τ := τ) k ρ ρ' p q0)
        ((keyCoinsDist q0 ρ ρ' ℓ τ).bind fun kc => progKey k (keyOf ρ' p q0 kc)) ≤
      (τ + 2 * ℓ) * elemBound (piN p) q0 k := by
  have hπ : 0 < piN p := hp.prod_pos
  haveI : NeZero q0 := ⟨hq0.ne'⟩
  haveI : NeZero (piN p) := ⟨hπ.ne'⟩
  rw [simKey_eq, keyGenC, dif_pos ⟨hq0, hπ⟩]
  have hX := DGHV.CNT12.qCount_mul_bounds (piN p) hπ k
  have hC : ∀ (a : Fin ℓ → ℤ), 0 ≤ crt p a ∧ crt p a < (piN p : ℕ) := fun a => by
    obtain ⟨h0, h1, -⟩ := crt_spec hp a
    rw [piN_cast]; exact ⟨h0, h1⟩
  have he : ∀ {B : Type} [Fintype B] [Nonempty B] (C : B → ℤ), (∀ b, 0 ≤ C b ∧ C b < (piN p : ℕ)) →
      tv (elemReal (piN p) q0 (qCount k (piN p)) (uniform B) C)
        (elemSim (piN p) q0 (2 ^ k) (uniform B) C) ≤ elemBound (piN p) q0 k :=
    fun C hC' => elem_tv_le (piN p) q0 _ (2 ^ k) _ C hX.1 hX.2 hC'
  refine (tv_assemble _ _ _ _ _ _ _).trans ?_
  refine (add_le_add (add_le_add (tv_piDist_le _ _) (tv_piDist_le _ _)) (tv_piDist_le _ _)).trans ?_
  calc _ ≤ ∑ _i : Fin τ, elemBound (piN p) q0 k + ∑ _i : Fin ℓ, elemBound (piN p) q0 k +
        ∑ _i : Fin ℓ, elemBound (piN p) q0 k := by
        gcongr with i _ i _ i _
        · exact he _ fun b => hC _
        · exact he _ fun b => hC _
        · exact he _ fun b => hC _
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


/-! ### The attack -/

section Attack

variable {σ : Type*}

/-- One round of the attack on a fixed compressed key. -/
noncomputable def gameC (α α' : ℕ) (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ)
    (b : Bool) (pk : CPublicKey ℓ τ) : PMF Bool :=
  (A.choose pk).bind fun ch =>
    (encDist α α' pk.toPK (if b then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

lemma cpaExpC_eq (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k ρ ρ' α α' : ℕ)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (b : Bool) :
    cpaExp (pkeC D k ρ ρ' α α') A b =
      D.bind fun x => (keyGenC k ρ ρ' x.1 x.2).bind (gameC α α' A b) := by
  simp only [cpaExp, pkeC, bind_bind, bind_map, Function.comp_def]
  rfl

lemma cpaExpRed_eq (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k ρ ρ' α α' : ℕ)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (b : Bool) :
    cpaExp (pkeD D ρ ρ' α α') (redC k A) b =
      D.bind fun x => ((keyCoinsDist x.2 ρ ρ' ℓ τ).bind fun kc =>
        progKey k (keyOf ρ' x.1 x.2 kc)).bind (gameC α α' A b) := by
  simp only [cpaExp, pkeD, keyGenD, redC, gameC, progKey, bind_bind, bind_map,
    Function.comp_def, toPK_simC]

open Classical in
/-- The statistical cost of one `(p⃗, q_0)`: `min(1, (τ + 2ℓ)·ε_elem)`, or `1` outside the
admissible moduli. -/
noncomputable def keyBound (τ k : ℕ) (x : (Fin ℓ → ℕ) × ℕ) : ENNReal :=
  if CRTModuli x.1 ∧ 0 < x.2 then min 1 ((τ + 2 * ℓ) * elemBound (piN x.1) x.2 k) else 1

/-- `E_D[min(1, (τ + 2ℓ)·ε_elem)]`. -/
noncomputable def epsKey (τ : ℕ) (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k : ℕ) : ENNReal :=
  ∑' x, D x * keyBound τ k x

lemma epsKey_le_one (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k : ℕ) : epsKey τ D k ≤ 1 := by
  calc epsKey τ D k ≤ ∑' x, D x * 1 := ENNReal.tsum_le_tsum fun x => by
        gcongr; unfold keyBound; split_ifs <;> simp
    _ = 1 := by simp [D.tsum_coe]

/-- **Programming the random oracle** ([CLT13, App. D.2]): `Adv(A) ≤ Adv_batch(redC A) +
2·E_D[min(1, (τ + 2ℓ)·ε_elem)]`. -/
theorem cpaAdv_le (D : PMF ((Fin ℓ → ℕ) × ℕ)) (k ρ ρ' α α' : ℕ)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) :
    cpaAdv (pkeC D k ρ ρ' α α') A ≤
      cpaAdv (pkeD D ρ ρ' α α') (redC k A) + 2 * (epsKey τ D k).toReal := by
  have hfin : epsKey τ D k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (epsKey_le_one D k)
  have hb : ∀ b, |probTrue (cpaExp (pkeC D k ρ ρ' α α') A b) -
      probTrue (cpaExp (pkeD D ρ ρ' α α') (redC k A) b)| ≤ (epsKey τ D k).toReal := fun b => by
    refine abs_probTrue_le_of_tv hfin ?_
    rw [cpaExpC_eq, cpaExpRed_eq]
    refine (tv_bind_right_le _ _ _).trans (ENNReal.tsum_le_tsum fun x => ?_)
    gcongr
    refine (tv_bind_left _ _ _).trans ?_
    unfold keyBound
    split_ifs with h
    · exact le_min (tv_le_one _ _) (tv_keyGenC_le k ρ ρ' h.1 h.2)
    · exact tv_le_one _ _
  have h0 := hb false
  have h1 := hb true
  unfold cpaAdv
  set a0 := probTrue (cpaExp (pkeC D k ρ ρ' α α') A false)
  set a1 := probTrue (cpaExp (pkeC D k ρ ρ' α α') A true)
  set c0 := probTrue (cpaExp (pkeD D ρ ρ' α α') (redC k A) false)
  set c1 := probTrue (cpaExp (pkeD D ρ ρ' α α') (redC k A) true)
  have e1 := abs_sub_le a0 c0 a1
  have e2 := abs_sub_le c0 c1 a1
  rw [abs_sub_comm c1 a1] at e2
  linarith

end Attack


/-! ### Theorem 3 -/

/-- **[CLT13, Theorem 3]** for any law `D` of `(p⃗, q_0)` with `q_0 ⩽ Q` and `q_0`
`2^{λ²}`-rough: an IND-CPA adversary `A` against the compressed scheme in the ROM gives the two
EF-`ℓ`-dec-AGCD adversaries `B_β = advB (redC A) β` of Lemma 2 with
`Adv(A) ≤ Adv(B_0) + Adv(B_1) + 2(ε_A + bad) + 2(ε_1 + bad) + 2·E_D[ε_key]`. -/
theorem theorem_3_gen {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (Q lam ρ ρ' α α' k : ℕ)
    (hD : ∀ x ∈ D.support, x.2 ≤ Q ∧ Rough (2 ^ (lam ^ 2)) x.2)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ) (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2)) :
    cpaAdv (pkeC D k ρ ρ' α α') A ≤
      efDecAdvD D ρ (advB ρ' α' (redC k A) false) + efDecAdvD D ρ (advB ρ' α' (redC k A) true) +
        2 * (epsAQ Q ℓ τ ρ ρ' α α' + badD D).toReal + 2 * (eps1 ℓ ρ ρ' + badD D).toReal +
        2 * (epsKey τ D k).toReal := by
  have h1 := cpaAdv_le D k ρ ρ' α α' A
  have h2 := lemma_2_gen D Q lam ρ ρ' α α' hD (redC k A) hℓ hρ hP hτ hα
  linarith

/-- **[CLT13, Theorem 3]** with the KeyGen of [CLT13, App. D.1] (`(p⃗, q_0)` as in §3.1). -/
theorem theorem_3 {σ : Type*} (γ η ρ ρ' lam α α' k : ℕ)
    (A : CPAAdversary (CPublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ) (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2)) :
    cpaAdv (pkeC (pqDist γ η lam ℓ) k ρ ρ' α α') A ≤
      efDecAdv ρ η γ lam ℓ (advB ρ' α' (redC k A) false) +
        efDecAdv ρ η γ lam ℓ (advB ρ' α' (redC k A) true) +
        2 * (epsA γ ℓ τ ρ ρ' α α' + badPQ γ η lam ℓ).toReal +
        2 * (eps1 ℓ ρ ρ' + badPQ γ η lam ℓ).toReal +
        2 * (epsKey τ (pqDist γ η lam ℓ) k).toReal := by
  have h1 := cpaAdv_le (pqDist γ η lam ℓ) k ρ ρ' α α' A
  have h2 := lemma_2 γ η ρ ρ' lam α α' (redC k A) hℓ hρ hP hτ hα
  rw [pke_eq_pkeD] at h2
  linarith

end FheSchemes.BatchDGHV.Compressed
