/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Lemma9
import FheSchemes.Schemes.BatchDGHV.Correctness

/-!
# Vector representation of ciphertexts ([CLT13, §3.4, Game₁])

"To any ciphertext `c mod x_0` we associate the vector
`c = f(c) = (c mod q_0, c mod p_0, …, c mod p_{ℓ−1}) ∈ ℤ_{q_0} × ℤ^ℓ`. We observe that if a
ciphertext `c` is an encryption of `0` then it is equivalently rewritten as
`c = (q_c, 2c_0, …, 2c_{ℓ−1}) = I_2·(q_c, c_0, …, c_{ℓ−1})`."

We use the inverse direction, which is an exact group homomorphism with no size condition:
`vecRep v ∈ ℤ/x_0ℤ` is the class congruent to `v_0` modulo `q_0` and to `2v_{j+1}` modulo `p_j`
(`I_2·v` followed by CRT). Then (`keyOf` = KeyGen on explicit coins, `q_0` coprime to the `p_j`)
* `x_i = f⁻¹(x_i, r_{i,·})`, `Π_i = f⁻¹(Π_i, ϖ_{i,·} + δ_{i,·}2^{ρ'})` and
  `x'_i = f⁻¹(x'_i, r'_{i,·}) + E_i` with `E_i ≡ δ_{i,j} (mod p_j)`, `≡ 0 (mod q_0)`;
* `f⁻¹(Π'·y) = Σ_j y_{j+1}·Π_j` (`vecRep_blockMat_mulVec`), so reducing modulo the lattice `Π'`
  only moves multiples of the `Π_j` (the first column `(q_0, 0, …)` maps to `0`);
* eq. (6): `c = Σ_i m_i·E_i + f⁻¹(X'·m + X·b + Π·b')` in `ℤ/x_0ℤ` (`enc_cast`).
-/

namespace FheSchemes.BatchDGHV

open Finset Matrix ApproxGCD

variable {ℓ τ : ℕ}

/-- The moduli `(q_0, p_0, …, p_{ℓ−1})`. -/
def mods (q0 : ℕ) (p : Fin ℓ → ℕ) : Fin (ℓ + 1) → ℕ := Fin.cons q0 p

/-- `x_0 = q_0·∏ p_j` as a natural number. -/
def x0Nat (q0 : ℕ) (p : Fin ℓ → ℕ) : ℕ := q0 * ∏ j, p j

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

lemma prod_mods (q0 : ℕ) (p : Fin ℓ → ℕ) : ∏ i, (mods q0 p i : ℤ) = (x0Nat q0 p : ℤ) := by
  rw [Fin.prod_univ_succ]; simp [mods, x0Nat]

/-- Two integers agree in `ℤ/x_0ℤ` iff they agree modulo `q_0` and every `p_j`. -/
theorem cast_eq_iff (hm : CRTModuli (mods q0 p)) (z z' : ℤ) :
    (z : ZMod (x0Nat q0 p)) = (z' : ZMod (x0Nat q0 p)) ↔
      z ≡ z' [ZMOD q0] ∧ ∀ j, z ≡ z' [ZMOD p j] := by
  rw [ZMod.intCast_eq_intCast_iff]
  constructor
  · intro h
    refine ⟨h.of_dvd ?_, fun j => h.of_dvd ?_⟩
    · exact ⟨∏ j, (p j : ℤ), by simp [x0Nat]⟩
    · rw [x0Nat, Nat.cast_mul, Nat.cast_prod]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (mem_univ j)) _
  · rintro ⟨h0, hj⟩
    have := modEq_prod_of_forall hm (u := z) (v := z') fun i =>
      Fin.cases (by simpa [mods] using h0) (fun j => by simpa [mods] using hj j) i
    rwa [prod_mods] at this

/-- The residues `(v_0, 2v_1, …, 2v_ℓ)` that `I_2·v` prescribes. -/
def i2 (v : Fin (ℓ + 1) → ℤ) : Fin (ℓ + 1) → ℤ := Fin.cons (v 0) fun j => 2 * v j.succ

/-- **Definition** (`f⁻¹ ∘ I_2`, [CLT13, §3.4]): `v ↦ CRT_{q_0,(p_j)}(v_0, 2v_1, …, 2v_ℓ)`. -/
noncomputable def vecRep (q0 : ℕ) (p : Fin ℓ → ℕ) (v : Fin (ℓ + 1) → ℤ) : ZMod (x0Nat q0 p) :=
  (crt (mods q0 p) (i2 v) : ℤ)

/-- The class with residue `0` modulo `q_0` and `e_j` modulo `p_j`. -/
noncomputable def resRep (q0 : ℕ) (p : Fin ℓ → ℕ) (e : Fin ℓ → ℤ) : ZMod (x0Nat q0 p) :=
  (crt (mods q0 p) (Fin.cons 0 e) : ℤ)

/-- Characterisation of `vecRep`. -/
theorem cast_eq_vecRep_add_iff (hm : CRTModuli (mods q0 p)) (z : ℤ) (v : Fin (ℓ + 1) → ℤ)
    (e : Fin ℓ → ℤ) :
    (z : ZMod (x0Nat q0 p)) = vecRep q0 p v + resRep q0 p e ↔
      z ≡ v 0 [ZMOD q0] ∧ ∀ j, z ≡ 2 * v j.succ + e j [ZMOD p j] := by
  rw [vecRep, resRep, ← Int.cast_add, cast_eq_iff hm]
  have h0 := crt_modEq hm (i2 v) 0
  have h0' := crt_modEq hm (Fin.cons 0 e : Fin (ℓ + 1) → ℤ) 0
  simp only [mods, i2, Fin.cons_zero] at h0 h0'
  have hj := fun j : Fin ℓ => crt_modEq hm (i2 v) j.succ
  have hj' := fun j : Fin ℓ => crt_modEq hm (Fin.cons 0 e : Fin (ℓ + 1) → ℤ) j.succ
  simp only [mods, i2, Fin.cons_succ] at hj hj'
  have hs0 : crt (mods q0 p) (i2 v) + crt (mods q0 p) (Fin.cons 0 e) ≡ v 0 [ZMOD q0] := by
    have := h0.add h0'; simp only [add_zero] at this
    simpa [mods, i2] using this
  have hsj : ∀ j, crt (mods q0 p) (i2 v) + crt (mods q0 p) (Fin.cons 0 e) ≡ 2 * v j.succ + e j
      [ZMOD p j] := fun j => by
    have := (hj j).add (hj' j); simpa [mods, i2] using this
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a.trans hs0, fun j => (b j).trans (hsj j)⟩
  · rintro ⟨a, b⟩
    exact ⟨a.trans hs0.symm, fun j => (b j).trans (hsj j).symm⟩

theorem cast_eq_vecRep_iff (hm : CRTModuli (mods q0 p)) (z : ℤ) (v : Fin (ℓ + 1) → ℤ) :
    (z : ZMod (x0Nat q0 p)) = vecRep q0 p v ↔
      z ≡ v 0 [ZMOD q0] ∧ ∀ j, z ≡ 2 * v j.succ [ZMOD p j] := by
  rw [vecRep, cast_eq_iff hm]
  have h0 := crt_modEq hm (i2 v) 0
  simp only [mods, i2, Fin.cons_zero] at h0
  have hj := fun j : Fin ℓ => crt_modEq hm (i2 v) j.succ
  simp only [mods, i2, Fin.cons_succ] at hj
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a.trans h0, fun j => (b j).trans (hj j)⟩
  · rintro ⟨a, b⟩
    exact ⟨a.trans h0.symm, fun j => (b j).trans (hj j).symm⟩

/-- `vecRep` is additive. -/
theorem vecRep_add (hm : CRTModuli (mods q0 p)) (v w : Fin (ℓ + 1) → ℤ) :
    vecRep q0 p (v + w) = vecRep q0 p v + vecRep q0 p w := by
  have hv := (cast_eq_vecRep_iff hm (crt (mods q0 p) (i2 v)) v).1 rfl
  have hw := (cast_eq_vecRep_iff hm (crt (mods q0 p) (i2 w)) w).1 rfl
  have : ((crt (mods q0 p) (i2 v) + crt (mods q0 p) (i2 w) : ℤ) : ZMod (x0Nat q0 p)) =
      vecRep q0 p (v + w) := by
    rw [cast_eq_vecRep_iff hm]
    refine ⟨by simpa using hv.1.add hw.1, fun j => ?_⟩
    have := (hv.2 j).add (hw.2 j)
    simpa [mul_add] using this
  rw [← this, Int.cast_add]; rfl

/-- `vecRep` as an additive homomorphism. -/
noncomputable def vecHom (hm : CRTModuli (mods q0 p)) : (Fin (ℓ + 1) → ℤ) →+ ZMod (x0Nat q0 p) where
  toFun := vecRep q0 p
  map_zero' := by
    have := vecRep_add hm 0 0
    simpa using this
  map_add' := vecRep_add hm

@[simp] lemma vecHom_apply (hm : CRTModuli (mods q0 p)) (v : Fin (ℓ + 1) → ℤ) :
    vecHom hm v = vecRep q0 p v := rfl

lemma vecRep_sum (hm : CRTModuli (mods q0 p)) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (ℓ + 1) → ℤ) : vecRep q0 p (∑ i ∈ s, f i) = ∑ i ∈ s, vecRep q0 p (f i) :=
  map_sum (vecHom hm) f s

lemma vecRep_zsmul (hm : CRTModuli (mods q0 p)) (a : ℤ) (v : Fin (ℓ + 1) → ℤ) :
    vecRep q0 p (a • v) = a • vecRep q0 p v :=
  map_zsmul (vecHom hm) a v

lemma crtModuli_tail (hm : CRTModuli (mods q0 p)) : CRTModuli p :=
  ⟨fun j => by simpa [mods] using hm.1 j.succ, fun i j hij => by
    have := hm.2 (show i.succ ≠ j.succ from fun h => hij (Fin.succ_injective _ h))
    simpa [mods, Function.onFun] using this⟩

lemma q0_pos (hm : CRTModuli (mods q0 p)) : 0 < q0 := by simpa [mods] using hm.1 0

/-! ### The public key and eq. (6) -/

/-- The column of `x_i` (`X` in [CLT13, eq. (6)]). -/
def colX (pk : PublicKey ℓ τ) (k : KeyCoins ℓ τ) (i : Fin τ) : Fin (ℓ + 1) → ℤ :=
  Fin.cons (pk.x i) (k.rx i)

/-- The column of `x'_i` without its `δ_{i,j}` (`X'`). -/
def colX' (pk : PublicKey ℓ τ) (k : KeyCoins ℓ τ) (i : Fin ℓ) : Fin (ℓ + 1) → ℤ :=
  Fin.cons (pk.x' i) (k.rx' i)

/-- The column of `Π_i` (`Π`). -/
def colPi (ρ' : ℕ) (pk : PublicKey ℓ τ) (k : KeyCoins ℓ τ) (i : Fin ℓ) : Fin (ℓ + 1) → ℤ :=
  Fin.cons (pk.Pi i) fun j => k.w i j + δ i j * 2 ^ ρ'

variable (ρ' : ℕ) (k : KeyCoins ℓ τ)

lemma keyOf_x_cast (hm : CRTModuli (mods q0 p)) (i : Fin τ) :
    ((keyOf ρ' p q0 k).x i : ZMod (x0Nat q0 p)) = vecRep q0 p (colX (keyOf ρ' p q0 k) k i) := by
  rw [cast_eq_vecRep_iff hm]
  refine ⟨by simp [colX], fun j => ?_⟩
  simpa [colX, keyOf] using keyOf_modEq (crtModuli_tail hm) _ (fun j => 2 * k.rx i j) j

lemma keyOf_x'_cast (hm : CRTModuli (mods q0 p)) (i : Fin ℓ) :
    ((keyOf ρ' p q0 k).x' i : ZMod (x0Nat q0 p)) =
      vecRep q0 p (colX' (keyOf ρ' p q0 k) k i) + resRep q0 p (δ i) := by
  rw [cast_eq_vecRep_add_iff hm]
  refine ⟨by simp [colX'], fun j => ?_⟩
  simpa [colX', keyOf] using keyOf_modEq (crtModuli_tail hm) _ (fun j => 2 * k.rx' i j + δ i j) j

lemma keyOf_Pi_cast (hm : CRTModuli (mods q0 p)) (i : Fin ℓ) :
    ((keyOf ρ' p q0 k).Pi i : ZMod (x0Nat q0 p)) = vecRep q0 p (colPi ρ' (keyOf ρ' p q0 k) k i) := by
  rw [cast_eq_vecRep_iff hm]
  refine ⟨by simp [colPi], fun j => ?_⟩
  have := keyOf_modEq (crtModuli_tail hm) (k.qPi i) (fun j => 2 * k.w i j + δ i j * 2 ^ (ρ' + 1)) j
  simp only [colPi, Fin.cons_succ]
  convert this using 1
  · simp [keyOf]
  · ring

lemma keyOf_x0_toNat : (keyOf ρ' p q0 k).x0.toNat = x0Nat q0 p := by
  simp only [keyOf, x0Nat]
  rw [← Nat.cast_prod, ← Nat.cast_mul, Int.toNat_natCast]

/-- **Eq. (6)** ([CLT13, §3.4]) in `ℤ/x_0ℤ`:
`c = Σ_i m_i·E_i + f⁻¹(X'·m + X·b + Π·b')`. -/
theorem enc_cast (hm : CRTModuli (mods q0 p)) (m : Fin ℓ → ZMod 2) (b : Fin τ → ℤ)
    (b' : Fin ℓ → ℤ) :
    (enc (keyOf ρ' p q0 k) m b b' : ZMod (x0Nat q0 p)) =
      ∑ i, ((m i).val : ℤ) • resRep q0 p (δ i) +
        vecRep q0 p (∑ i, ((m i).val : ℤ) • colX' (keyOf ρ' p q0 k) k i +
          ∑ i, b i • colX (keyOf ρ' p q0 k) k i + ∑ i, b' i • colPi ρ' (keyOf ρ' p q0 k) k i) := by
  have hred : ∀ z : ℤ, (redX0 (keyOf ρ' p q0 k) z : ZMod (x0Nat q0 p)) = (z : ZMod (x0Nat q0 p)) := by
    intro z
    rw [redX0, keyOf_x0_toNat, centered_cast]
  rw [enc, hred, vecRep_add hm, vecRep_add hm, vecRep_sum hm, vecRep_sum hm, vecRep_sum hm]
  push_cast
  simp only [vecRep_zsmul hm, ← keyOf_x_cast ρ' k hm, ← keyOf_Pi_cast ρ' k hm]
  simp only [keyOf_x'_cast ρ' k hm, zsmul_eq_mul, Int.cast_natCast, mul_add, sum_add_distrib]
  ring

end

end FheSchemes.BatchDGHV
