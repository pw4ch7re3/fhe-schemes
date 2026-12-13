/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.VectorRep

/-!
# KeyGen in oracle form ([CLT13, §3.4, Game₄])

"Instead of generating the public key with KeyGen, we simulate the public key using the oracle
`O_{q_0,(p_i)}` from the error-free `ℓ`-decisional Approximate-GCD problem."

For fixed `p⃗`, `q_0` (coprime moduli):
* an integer in `[0, x_0)` is the canonical representative `lift` of its class in `ℤ/x_0ℤ`;
* `oracle_eq`: `O_{q_0,(p_i)}(v)` is the class `f⁻¹(q, r) + E(v)` of uniform `q`, `r`
  (`vecRep`, `resRep`), lifted;
* `keyGen_eq_keyV`: the public key of KeyGen ("a quotient by `π` uniformly distributed in
  `[0, q_0)`") has the same distribution as the key `keyV` built from the vectors
  `(q_i, r_{i,·})` with `q_i` uniform modulo `q_0` ("`CRT_{q_0,(p_i)}(q, …)`"): the two
  parametrisations differ by the bijection `q ↦ (q·π + CRT_{(p_j)}(a)) mod q_0` of `[0, q_0)`,
  which needs `gcd(π, q_0) = 1`.
-/

namespace FheSchemes.BatchDGHV

open Finset ApproxGCD

variable {ℓ τ : ℕ} {q0 : ℕ} {p : Fin ℓ → ℕ}

/-- The canonical representative in `[0, x_0)`. -/
def lift (q0 : ℕ) (p : Fin ℓ → ℕ) (g : ZMod (x0Nat q0 p)) : ℤ := (g.val : ℤ)

lemma x0Nat_pos (hm : CRTModuli (mods q0 p)) : 0 < x0Nat q0 p := by
  rw [x0Nat]
  exact Nat.mul_pos (q0_pos hm) (Finset.prod_pos fun j _ => (crtModuli_tail hm).1 j)

lemma lift_cast (hm : CRTModuli (mods q0 p)) {u : ℤ} (h0 : 0 ≤ u) (h1 : u < x0Nat q0 p) :
    lift q0 p (u : ZMod (x0Nat q0 p)) = u := by
  haveI : NeZero (x0Nat q0 p) := ⟨(x0Nat_pos hm).ne'⟩
  rw [lift, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

lemma cast_lift (hm : CRTModuli (mods q0 p)) (g : ZMod (x0Nat q0 p)) :
    ((lift q0 p g : ℤ) : ZMod (x0Nat q0 p)) = g := by
  haveI : NeZero (x0Nat q0 p) := ⟨(x0Nat_pos hm).ne'⟩
  rw [lift, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma crt_mods_lt (hm : CRTModuli (mods q0 p)) (a : Fin (ℓ + 1) → ℤ) :
    0 ≤ crt (mods q0 p) a ∧ crt (mods q0 p) a < x0Nat q0 p := by
  obtain ⟨h0, h1, -⟩ := crt_spec hm a
  exact ⟨h0, by rwa [prod_mods] at h1⟩

/-- `CRT_{q_0,(p_j)}(q, v_j + 2r_j) = lift(f⁻¹(q, r) + E(v))`. -/
theorem crt_eq_lift (hm : CRTModuli (mods q0 p)) (q : ℤ) (r v : Fin ℓ → ℤ) :
    crt (mods q0 p) (Fin.cons q fun j => v j + 2 * r j) =
      lift q0 p (vecRep q0 p (Fin.cons q r) + resRep q0 p v) := by
  obtain ⟨h0, h1⟩ := crt_mods_lt hm (Fin.cons q fun j => v j + 2 * r j)
  have hc : ((crt (mods q0 p) (Fin.cons q fun j => v j + 2 * r j) : ℤ) : ZMod (x0Nat q0 p)) =
      vecRep q0 p (Fin.cons q r) + resRep q0 p v := by
    rw [cast_eq_vecRep_add_iff hm]
    refine ⟨by simpa [mods] using crt_modEq hm (Fin.cons q fun j => v j + 2 * r j) 0, fun j => ?_⟩
    have := crt_modEq hm (Fin.cons q fun j => v j + 2 * r j) j.succ
    simp only [mods, Fin.cons_succ] at this ⊢
    simpa [add_comm] using this
  rw [← hc, lift_cast hm h0 h1]

/-- `E(2a) = f⁻¹(0, a)`. -/
lemma resRep_two_mul (hm : CRTModuli (mods q0 p)) (a : Fin ℓ → ℤ) :
    resRep q0 p (fun j => 2 * a j) = vecRep q0 p (Fin.cons 0 a) := by
  have h := (cast_eq_vecRep_add_iff hm (crt (mods q0 p) (Fin.cons 0 fun j => 2 * a j)) 0
    (fun j => 2 * a j)).2 ?_
  · have h' := (cast_eq_vecRep_iff hm (crt (mods q0 p) (Fin.cons 0 fun j => 2 * a j))
      (Fin.cons 0 a)).2 ?_
    · rw [← h', h]
      have : vecRep q0 p 0 = 0 := (vecHom hm).map_zero
      rw [this, zero_add]
    · refine ⟨by simpa [mods] using crt_modEq hm (Fin.cons 0 fun j => 2 * a j) 0, fun j => ?_⟩
      simpa [mods] using crt_modEq hm (Fin.cons 0 fun j => 2 * a j) j.succ
  · refine ⟨by simpa [mods] using crt_modEq hm (Fin.cons 0 fun j => 2 * a j) 0, fun j => ?_⟩
    simpa [mods] using crt_modEq hm (Fin.cons 0 fun j => 2 * a j) j.succ

/-- `E` is additive. -/
lemma resRep_add (hm : CRTModuli (mods q0 p)) (a b : Fin ℓ → ℤ) :
    resRep q0 p (a + b) = resRep q0 p a + resRep q0 p b := by
  have ha := (cast_eq_vecRep_add_iff hm (crt (mods q0 p) (Fin.cons 0 a)) 0 a).1 (by
    rw [show vecRep q0 p 0 = 0 from (vecHom hm).map_zero, zero_add]; rfl)
  have hb := (cast_eq_vecRep_add_iff hm (crt (mods q0 p) (Fin.cons 0 b)) 0 b).1 (by
    rw [show vecRep q0 p 0 = 0 from (vecHom hm).map_zero, zero_add]; rfl)
  have := (cast_eq_vecRep_add_iff hm (crt (mods q0 p) (Fin.cons 0 a) + crt (mods q0 p) (Fin.cons 0 b))
    0 (a + b)).2 ⟨by simpa using ha.1.add hb.1, fun j => by
      have := (ha.2 j).add (hb.2 j); simpa [add_comm, add_left_comm, add_assoc] using this⟩
  rw [show vecRep q0 p 0 = 0 from (vecHom hm).map_zero, zero_add] at this
  rw [← this, Int.cast_add]; rfl

/-- `f⁻¹` only sees the first coordinate modulo `q_0`. -/
lemma vecRep_cons_emod (hm : CRTModuli (mods q0 p)) (a : ℤ) (r : Fin ℓ → ℤ) :
    vecRep q0 p (Fin.cons (a % q0) r) = vecRep q0 p (Fin.cons a r) := by
  have h := (cast_eq_vecRep_iff hm (crt (mods q0 p) (i2 (Fin.cons a r))) (Fin.cons a r)).1 rfl
  refine ((cast_eq_vecRep_iff hm _ _).2 ⟨?_, fun j => by simpa using h.2 j⟩).symm
  simpa using h.1.trans (Int.mod_modEq a q0).symm

/-! ### The oracle -/

/-- **The oracle in vector form**: `O(v) = lift(f⁻¹(q, r) + E(v))`. -/
theorem oracle_eq (hm : CRTModuli (mods q0 p)) (ρ : ℕ) (v : Fin ℓ → ℤ) [NeZero q0] :
    oracleO ρ q0 p v = (uniform (Fin q0 × (Fin ℓ → Fin (rCount ρ)))).map fun qr =>
      lift q0 p (vecRep q0 p (Fin.cons ((qr.1 : ℕ) : ℤ) fun j => noiseOf ρ (qr.2 j)) +
        resRep q0 p v) := by
  rw [oracleO, dif_neg (NeZero.ne q0)]
  congr 1; funext qr
  exact crt_eq_lift hm _ _ v

/-! ### KeyGen in vector form -/

/-- **The public key built from vectors** `X_i = (q_i, r_{i,·})`, `X'_i = (q'_i, r'_{i,·})`,
`Π_i = (q''_i, ϖ_{i,·} + δ_{i,·}2^{ρ'})`. -/
noncomputable def keyV (q0 : ℕ) (p : Fin ℓ → ℕ) (X : Fin τ → Fin (ℓ + 1) → ℤ)
    (X' P : Fin ℓ → Fin (ℓ + 1) → ℤ) : PublicKey ℓ τ where
  x0 := (x0Nat q0 p : ℤ)
  x i := lift q0 p (vecRep q0 p (X i))
  x' i := lift q0 p (vecRep q0 p (X' i) + resRep q0 p (δ i))
  Pi i := lift q0 p (vecRep q0 p (P i))

/-- The vectors of a key with coins `k` (quotients read modulo `q_0`). -/
def colsOf (ρ' : ℕ) (k : KeyCoins ℓ τ) :
    (Fin τ → Fin (ℓ + 1) → ℤ) × (Fin ℓ → Fin (ℓ + 1) → ℤ) × (Fin ℓ → Fin (ℓ + 1) → ℤ) :=
  (fun i => Fin.cons (k.qx i) (k.rx i), fun i => Fin.cons (k.qx' i) (k.rx' i),
    fun i => Fin.cons (k.qPi i) fun j => k.w i j + δ i j * 2 ^ ρ')

lemma coprime_q0_prod (hm : CRTModuli (mods q0 p)) : Nat.Coprime q0 (∏ j, p j) := by
  refine Nat.Coprime.prod_right fun j _ => ?_
  have := hm.2 (show (0 : Fin (ℓ + 1)) ≠ j.succ from (Fin.succ_ne_zero j).symm)
  simpa [mods, Function.onFun] using this

/-- `q ↦ (q·π + a) mod q_0`. -/
def shiftQ (q0 : ℕ) [NeZero q0] (π : ℕ) (a : ℤ) (q : Fin q0) : Fin q0 :=
  ⟨(((q : ℕ) : ℤ) * π + a) % q0 |>.toNat, by
    have h0 : (0 : ℤ) < q0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q0)
    have := Int.emod_lt_of_pos (((q : ℕ) : ℤ) * π + a) h0
    have := Int.emod_nonneg (((q : ℕ) : ℤ) * π + a) h0.ne'
    omega⟩

lemma shiftQ_val (q0 : ℕ) [NeZero q0] (π : ℕ) (a : ℤ) (q : Fin q0) :
    (((shiftQ q0 π a q : ℕ)) : ℤ) = (((q : ℕ) : ℤ) * π + a) % q0 := by
  have h0 : (0 : ℤ) < q0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q0)
  simp only [shiftQ]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')

lemma shiftQ_injective (q0 : ℕ) [NeZero q0] {π : ℕ} (hπ : Nat.Coprime q0 π) (a : ℤ) :
    Function.Injective (shiftQ q0 π a) := by
  intro q q' h
  have h' := congrArg (fun x : Fin q0 => ((x : ℕ) : ℤ)) h
  simp only [shiftQ_val] at h'
  have hmod : ((q : ℕ) : ℤ) * π ≡ ((q' : ℕ) : ℤ) * π [ZMOD q0] :=
    Int.ModEq.add_right_cancel' a h'
  have hc : IsCoprime (q0 : ℤ) (π : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    simpa [Int.gcd_natCast_natCast] using hπ)
  have hd : (q0 : ℤ) ∣ (((q' : ℕ) : ℤ) - ((q : ℕ) : ℤ)) * π := by
    have := (Int.ModEq.dvd hmod); rwa [← sub_mul] at this
  have hd' := hc.dvd_of_dvd_mul_right hd
  have hqq : ((q : ℕ) : ℤ) ≡ ((q' : ℕ) : ℤ) [ZMOD q0] := (Int.modEq_iff_dvd.2 hd')
  have h1 := q.isLt; have h2 := q'.isLt
  have : ((q : ℕ) : ℤ) = ((q' : ℕ) : ℤ) := by
    unfold Int.ModEq at hqq
    rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2)] at hqq
  exact Fin.ext (by exact_mod_cast this)

/-- The vector form of an integer `q·π + CRT_{(p_j)}(2r_j + e_j)`. -/
theorem keyOf_entry_eq (hm : CRTModuli (mods q0 p)) [NeZero q0] (q : Fin q0) (r e : Fin ℓ → ℤ) :
    ((q : ℕ) : ℤ) * ∏ j, (p j : ℤ) + crt p (fun j => 2 * r j + e j) =
      lift q0 p (vecRep q0 p (Fin.cons
        ((shiftQ q0 (∏ j, p j) (crt p fun j => 2 * r j + e j) q : ℕ) : ℤ) r) + resRep q0 p e) := by
  have hp := crtModuli_tail hm
  obtain ⟨c0, c1, -⟩ := crt_spec hp (fun j => 2 * r j + e j)
  have hq := q.isLt
  refine (lift_cast hm ?_ ?_ |>.symm.trans ?_)
  · positivity
  · rw [x0Nat, Nat.cast_mul, Nat.cast_prod]
    have : ((q : ℕ) : ℤ) + 1 ≤ q0 := by exact_mod_cast hq
    nlinarith
  · congr 1
    rw [cast_eq_vecRep_add_iff hm]
    refine ⟨?_, fun j => ?_⟩
    · simp only [Fin.cons_zero, shiftQ_val]
      push_cast
      exact (Int.mod_modEq _ _).symm
    · simp only [Fin.cons_succ]
      have := keyOf_modEq hp ((q : ℕ) : ℤ) (fun j => 2 * r j + e j) j
      simpa using this

lemma resRep_zero (hm : CRTModuli (mods q0 p)) : resRep q0 p (fun _ => 0) = 0 := by
  have := resRep_add hm 0 0
  rw [add_zero] at this
  have h2 : resRep q0 p 0 = 0 := by simpa using this
  exact h2

/-- The bijection of the coins turning KeyGen's quotients into residues modulo `q_0`. -/
noncomputable def coinShift (q0 : ℕ) [NeZero q0] (p : Fin ℓ → ℕ) (ρ ρ' : ℕ)
    (c : RawKeyCoins q0 ρ ρ' ℓ τ) : RawKeyCoins q0 ρ ρ' ℓ τ :=
  ((fun i => shiftQ q0 (∏ j, p j) (crt p fun j => 2 * noiseOf (ρ' - 1) (c.1.2 i j) + 0) (c.1.1 i),
      c.1.2),
    (fun i => shiftQ q0 (∏ j, p j) (crt p fun j => 2 * noiseOf ρ (c.2.1.2 i j) + δ i j) (c.2.1.1 i),
      c.2.1.2),
    (fun i => shiftQ q0 (∏ j, p j)
      (crt p fun j => 2 * (noiseOf ρ (c.2.2.2 i j) + δ i j * 2 ^ ρ') + 0) (c.2.2.1 i), c.2.2.2))

lemma coinShift_injective (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' : ℕ) :
    Function.Injective (coinShift (τ := τ) q0 p ρ ρ') := by
  have hπ := coprime_q0_prod hm
  rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ ⟨⟨a1', b1'⟩, ⟨a2', b2'⟩, ⟨a3', b3'⟩⟩ h
  simp only [coinShift, Prod.mk.injEq] at h
  obtain ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, rfl⟩⟩ := h
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;> funext i
  · exact shiftQ_injective q0 hπ _ (congrFun h1 i)
  · exact shiftQ_injective q0 hπ _ (congrFun h2 i)
  · exact shiftQ_injective q0 hπ _ (congrFun h3 i)

/-- KeyGen's key on coins `c` is the vector-form key on the shifted coins. -/
theorem keyOf_eq_keyV (hm : CRTModuli (mods q0 p)) [NeZero q0] (ρ ρ' : ℕ)
    (c : RawKeyCoins q0 ρ ρ' ℓ τ) :
    keyOf ρ' p q0 (coinsOf c) =
      keyV q0 p (colsOf ρ' (coinsOf (coinShift q0 p ρ ρ' c))).1
        (colsOf ρ' (coinsOf (coinShift q0 p ρ ρ' c))).2.1
        (colsOf ρ' (coinsOf (coinShift q0 p ρ ρ' c))).2.2 := by
  simp only [keyOf, keyV, colsOf, coinsOf, coinShift]
  congr 1
  · push_cast [x0Nat]; ring
  · funext i
    rw [show (fun j => 2 * noiseOf (ρ' - 1) (c.1.2 i j)) =
      fun j => 2 * noiseOf (ρ' - 1) (c.1.2 i j) + 0 by simp, keyOf_entry_eq hm, resRep_zero hm,
      add_zero]
  · funext i
    rw [keyOf_entry_eq hm]
  · funext i
    rw [show (fun j => 2 * noiseOf ρ (c.2.2.2 i j) + δ i j * 2 ^ (ρ' + 1)) =
      fun j => 2 * (noiseOf ρ (c.2.2.2 i j) + δ i j * 2 ^ ρ') + 0 by funext j; ring,
      keyOf_entry_eq hm, resRep_zero hm, add_zero]

/-- **KeyGen in vector form**: for fixed coprime `q_0`, `p⃗`, the public key of KeyGen has the
distribution of `keyV` on the vectors of the coins. -/
theorem keyCoins_map_keyOf (hm : CRTModuli (mods q0 p)) (ρ ρ' : ℕ) :
    (keyCoinsDist q0 ρ ρ' ℓ τ).map (keyOf ρ' p q0) =
      (keyCoinsDist q0 ρ ρ' ℓ τ).map fun k =>
        keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2 := by
  haveI : NeZero q0 := ⟨(q0_pos hm).ne'⟩
  rw [keyCoinsDist, dif_neg (NeZero.ne q0), PMF.map_comp, PMF.map_comp]
  have hb : Function.Bijective (coinShift (τ := τ) q0 p ρ ρ') :=
    (coinShift_injective hm ρ ρ').bijective_of_finite
  set e := Equiv.ofBijective _ hb
  conv_rhs => rw [← uniform_map_equiv e, PMF.map_comp]
  congr 1; funext c
  exact keyOf_eq_keyV hm ρ ρ' c

end FheSchemes.BatchDGHV
