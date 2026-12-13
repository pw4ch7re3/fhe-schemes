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

end FheSchemes.BatchDGHV.Compressed
