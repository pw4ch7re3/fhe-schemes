/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.Encoding

/-!
# The integer matrix encoding `σ_int` is a bijection ([GL25, §4.1, Eq. (5)])

[GL25, §4.1]: for `t ≡ 1 (mod 4np)`, `Xⁿ − I`, `Yⁿ − I` and `Φ_p(W)` split into distinct linear
factors over `ℤ_t[i] = ℤ_t[I]/⟨I² + 1⟩`, and "the encoding is defined as the inverse of" (Eq. (5))

  `σ_int(m) = (M^{(ℓ,±)})`, `M^{(ℓ,+)}_{jk} = m(I, ζ_j, ζ_k, η_ℓ)`,
  `M^{(ℓ,−)}_{jk} = m(−I, ζ_j⁻¹, ζ_k⁻¹, η_ℓ⁻¹)`,

with `I = ζⁿ` for a primitive `4n`-th root `ζ ∈ ℤ_t`, `ζ_j = ζ^{5^j}`, and `η_ℓ = η^{γ^ℓ}` for a
primitive `p`-th root `η` and a generator `γ` of `ℤ_p^*`. The paper does not prove that
`σ_int` is invertible; we prove it.

We work over any field `K` (`ℤ_t` for prime `t`) containing a primitive `4n`-th root `ζ` and a
primitive `p`-th root `η`:

* `GK = K[I]/⟨I² + 1⟩`, `SK = GK[W]/Φ_p(W)`, `R'_K = SK[X, Y]/⟨Xⁿ − I, Yⁿ − I⟩` (`RK`);
* `decodeInt`: `σ_int` as a `K`-linear map `R'_K → K^{2 × φ(p) × n × n}`;
* `decodeInt_injective`: four applications of `AdjoinRootCoeff.eq_zero_of_forall_lift`
  (`I`, `W`, `X`, `Y`), using that `±ζⁿ` are distinct (`ζ^{2n} = −1 ≠ 1`), and so are the
  `η_ℓ^{±1}` and the `ζ_j^{±1}`;
* `finrank_RK`: `dim_K R'_K = 2·φ(p)·n·n`;
* `decodeInt_bijective` ([GL25, §4.1]): `σ_int` is bijective; `EncodeInt = σ_int⁻¹`
  (`encodeIntEquiv`).
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL.IntEncoding

open Polynomial TracePairing TwistedRing Encoding BaseRing

variable (K : Type*) [Field K]

/-- **Definition** ([GL25, §4.1]). `K[i] = K[I]/⟨I² + 1⟩`. -/
abbrev GK := AdjoinRoot (X ^ 2 + C (1 : K))

lemma GK_monic : (X ^ 2 + C (1 : K)).Monic := monic_X_pow_add_C 1 two_ne_zero

lemma GK_natDegree : (X ^ 2 + C (1 : K)).natDegree = 2 := natDegree_X_pow_add_C

instance : Nontrivial (GK K) :=
  AdjoinRoot.nontrivial _ (by
    rw [degree_eq_natDegree (GK_monic K).ne_zero, GK_natDegree]; decide)

variable (p : ℕ) [NeZero p]

/-- **Definition** ([GL25, §4.1]). `S_K = K[i][W]/Φ_p(W)`. -/
abbrev SK := AdjoinRoot (cyclotomic p (GK K))

/-- The number of `W`-points, `deg Φ_p = φ(p)`. -/
noncomputable abbrev LK : ℕ := (cyclotomic p (GK K)).natDegree

lemma LK_eq : LK K p = p.totient := natDegree_cyclotomic p (GK K)

lemma LK_pos : 0 < LK K p := by
  rw [LK_eq]; exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))

instance : Nontrivial (SK K p) :=
  AdjoinRootCoeff.nontrivial_of_natDegree_pos (cyclotomic.monic p (GK K)) (LK_pos K p)

/-- `I ∈ S_K`. -/
noncomputable def iK : SK K p := AdjoinRoot.of _ (AdjoinRoot.root _)

/-- **Definition** ([GL25, §4.1]). `R'_K = K[i][X, Y, W]/⟨Xⁿ − I, Yⁿ − I, Φ_p(W)⟩`, `n = 2^m`. -/
abbrev RK (m : ℕ) := RY (iK K p) (2 ^ m)

variable {K p} {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {η : K}
  (hη : IsPrimitiveRoot η p) {γ : ℕ} (hγ : γ.Coprime p)

/-- `±I`: the two roots `±ζⁿ` of `I² + 1` (`true` ↦ `+`). -/
def ipt (s : Bool) : K := if s then ζ ^ (2 ^ m) else -ζ ^ (2 ^ m)

include hζ in
lemma ipt_sq (s : Bool) : ipt (ζ := ζ) (m := m) s * ipt (ζ := ζ) (m := m) s = -1 := by
  cases s <;> simp [ipt, zeta_pow_mul_self hζ]

include hζ in
/-- `ψ_± : K[i] → K`, `I ↦ ±ζⁿ`. -/
noncomputable def psiS (s : Bool) : GK K →+* K :=
  AdjoinRoot.lift (RingHom.id K) (ipt (ζ := ζ) (m := m) s) (by
    rw [eval₂_add, eval₂_X_pow, eval₂_C, pow_two, ipt_sq hζ, RingHom.id_apply]; ring)

/-- `η_ℓ^{±1}`. -/
noncomputable def etaS (s : Bool) (ℓ : Fin (LK K p)) : K :=
  if s then η ^ (γ ^ (ℓ : ℕ)) else (η ^ (γ ^ (ℓ : ℕ)))⁻¹

include hη hγ in
lemma isPrimitiveRoot_etaS (s : Bool) (ℓ : Fin (LK K p)) :
    IsPrimitiveRoot (etaS (η := η) (γ := γ) s ℓ) p := by
  have h := isPrimitiveRoot_eta hη hγ ℓ
  cases s
  · exact h.inv
  · exact h

include hζ hη hγ in
/-- **Definition** ([GL25, Eq. (5)]). `φ_{±,ℓ} : S_K → K`, `I ↦ ±ζⁿ`, `W ↦ η_ℓ^{±1}`. -/
noncomputable def phiS (s : Bool) (ℓ : Fin (LK K p)) : SK K p →+* K :=
  AdjoinRoot.lift (psiS hζ s) (etaS (η := η) (γ := γ) s ℓ) (by
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact (isPrimitiveRoot_etaS hη hγ s ℓ).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne p)))

/-- `ζ_j^{±1}`. -/
noncomputable def zpt (s : Bool) (j : Fin (2 ^ m)) : K :=
  if s then ζ ^ (5 ^ (j : ℕ)) else (ζ ^ (5 ^ (j : ℕ)))⁻¹

lemma phiS_i (s : Bool) (ℓ : Fin (LK K p)) :
    phiS hζ hη hγ s ℓ (iK K p) = ipt (ζ := ζ) (m := m) s := by
  simp [phiS, psiS, iK]

include hζ in
lemma zpt_pow (s : Bool) (j : Fin (2 ^ m)) (ℓ : Fin (LK K p)) :
    zpt (ζ := ζ) s j ^ (2 ^ m) = phiS hζ hη hγ s ℓ (iK K p) := by
  rw [phiS_i]
  have h := zeta_pow hζ (j : ℕ)
  cases s
  · have hne : ζ ^ (2 ^ m) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by positivity))
    simp only [zpt, ipt, Bool.false_eq_true, ↓reduceIte]
    rw [inv_pow, h]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, zeta_pow_mul_self hζ, neg_neg])
  · simp [zpt, ipt, h]

/-- **Definition** (`σ_int`, [GL25, Eq. (5)]). `σ_int(x)_{+,ℓ,j,k} = x(I, ζ_j, ζ_k, η_ℓ)`,
`σ_int(x)_{−,ℓ,j,k} = x(−I, ζ_j⁻¹, ζ_k⁻¹, η_ℓ⁻¹)`. -/
noncomputable def decodeIntFun (x : RK K p m) :
    Bool × Fin (LK K p) × Fin (2 ^ m) × Fin (2 ^ m) → K :=
  fun t => eval (phiS hζ hη hγ t.1 t.2.1) (zpt t.1 t.2.2.1) (zpt t.1 t.2.2.2)
    (zpt_pow hζ hη hγ _ _ _) (zpt_pow hζ hη hγ _ _ _) x

/-- **Definition** (`σ_int` as a `K`-linear map). -/
noncomputable def decodeInt :
    RK K p m →ₗ[K] (Bool × Fin (LK K p) × Fin (2 ^ m) × Fin (2 ^ m) → K) where
  toFun := decodeIntFun hζ hη hγ
  map_add' x y := by ext t; simp [decodeIntFun]
  map_smul' c x := by
    ext t
    simp only [decodeIntFun, Algebra.smul_def, map_mul, RingHom.id_apply, Pi.smul_apply]
    congr 1
    simp [AdjoinRoot.algebraMap_eq', TracePairing.eval, TwistedRing.lift, phiS, psiS]

include hζ in
lemma ipt_injective : Function.Injective (ipt (ζ := ζ) (m := m)) := by
  have hne : ζ ^ (2 ^ m) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by positivity))
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h1 : ζ ^ (2 * 2 ^ m) ≠ 1 :=
      hζ.pow_ne_one_of_pos_of_lt (by positivity)
        (Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity))
    have h3 : ζ ^ (2 * 2 ^ m) = -1 := by rw [two_mul, pow_add, zeta_pow_mul_self hζ]
    apply h1
    rw [h3]
    linear_combination -h
  have hpm : ζ ^ (2 ^ m) ≠ -ζ ^ (2 ^ m) := by
    intro h
    apply hne
    have : (2 : K) * ζ ^ (2 ^ m) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2
  intro a b hab
  cases a <;> cases b <;> simp_all [ipt, eq_comm]

include hζ in
lemma zpt_injective (s : Bool) : Function.Injective (zpt (ζ := ζ) (m := m) s) := by
  have := fivePow_injective m hζ
  cases s
  · intro a b hab
    simp only [zpt, Bool.false_eq_true, ↓reduceIte, inv_inj] at hab
    exact this hab
  · intro a b hab
    simp only [zpt, ↓reduceIte] at hab
    exact this hab

include hη in
lemma etaS_injective (hgen : IsGen γ p) (s : Bool) :
    Function.Injective (etaS (K := K) (p := p) (η := η) (γ := γ) s) := by
  have key : ∀ a b : Fin (LK K p), η ^ (γ ^ (a : ℕ)) = η ^ (γ ^ (b : ℕ)) → a = b :=
    fun a b h => Fin.ext (gammaPow_inj hη hgen (LK_eq K p ▸ a.2) (LK_eq K p ▸ b.2) h)
  cases s
  · intro a b hab
    simp only [etaS, Bool.false_eq_true, ↓reduceIte, inv_inj] at hab
    exact key a b hab
  · intro a b hab
    simp only [etaS, ↓reduceIte] at hab
    exact key a b hab

include hζ hη hγ in
/-- **Theorem** ([GL25, §4.1]). `σ_int` is injective. -/
theorem decodeInt_injective (hgen : IsGen γ p) :
    Function.Injective (decodeInt (m := m) hζ hη hγ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hn : 0 < 2 ^ m := by positivity
  -- level `I`
  have hG : ∀ r : GK K, (∀ s, psiS hζ s r = 0) → r = 0 := by
    intro r hr
    have e := GK_natDegree K
    refine AdjoinRootCoeff.eq_zero_of_forall_lift (GK_monic K) (by rw [e]; decide)
      (fun _ : Unit => RingHom.id K) (fun r h => h ())
      (fun _ k => ipt (ζ := ζ) (m := m) (decide ((k : ℕ) = 0)))
      (fun _ a b hab => ?_) (fun _ k => ?_) r (fun _ k => hr _)
    · have := ipt_injective hζ hab
      have ha : (a : ℕ) < 2 := lt_of_lt_of_eq a.2 e
      have hb : (b : ℕ) < 2 := lt_of_lt_of_eq b.2 e
      apply Fin.ext
      by_cases h0 : (a : ℕ) = 0 <;> by_cases h1 : (b : ℕ) = 0
      all_goals simp_all
      omega
    · rw [eval₂_add, eval₂_X_pow, eval₂_C, pow_two, ipt_sq hζ, RingHom.id_apply]; ring
  -- level `W`
  have hS : ∀ r : SK K p, (∀ s ℓ, phiS hζ hη hγ s ℓ r = 0) → r = 0 := by
    intro r hr
    refine AdjoinRootCoeff.eq_zero_of_forall_lift (cyclotomic.monic p (GK K))
      (LK_pos K p)
      (fun s => psiS hζ s) hG (fun s => etaS s) (fun s => etaS_injective hη hgen s)
      (fun s ℓ => ?_) r (fun s ℓ => hr s ℓ)
    rw [eval₂_eq_eval_map, map_cyclotomic]
    exact (isPrimitiveRoot_etaS hη hγ s ℓ).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne p))
  -- level `X`
  have eX : (twistPoly (SK K p) (iK K p) (2 ^ m)).natDegree = 2 ^ m := natDegree_twistPoly
  have hX : ∀ r : RX (iK K p) (2 ^ m),
      (∀ t : Bool × Fin (LK K p) × Fin (2 ^ m),
        TwistedRing.lift (phiS hζ hη hγ t.1 t.2.1) (zpt t.1 t.2.2) (zpt_pow hζ hη hγ _ _ _) r = 0)
      → r = 0 := by
    intro r hr
    refine AdjoinRootCoeff.eq_zero_of_forall_lift (twistPoly_monic _ _ _) (by rw [eX]; exact hn)
      (fun t : Bool × Fin (LK K p) => phiS hζ hη hγ t.1 t.2) (fun r h => hS r fun s ℓ => h (s, ℓ))
      (fun t j => zpt t.1 (Fin.cast eX j))
      (fun t => (zpt_injective hζ t.1).comp (Fin.cast_injective eX))
      (fun t j => eval₂_twistPoly_eq_zero _ (zpt_pow hζ hη hγ _ _ _)) r
      (fun t j => hr (t.1, t.2, Fin.cast eX j))
  -- level `Y`
  have eY :
      (twistPoly (RX (iK K p) (2 ^ m)) (AdjoinRoot.of _ (iK K p)) (2 ^ m)).natDegree = 2 ^ m :=
    natDegree_twistPoly
  refine AdjoinRootCoeff.eq_zero_of_forall_lift (twistPoly_monic _ _ _) (by rw [eY]; exact hn)
    (fun t : Bool × Fin (LK K p) × Fin (2 ^ m) =>
      TwistedRing.lift (phiS hζ hη hγ t.1 t.2.1) (zpt t.1 t.2.2) (zpt_pow hζ hη hγ _ _ _))
    (fun r h => hX r h) (fun t k => zpt t.1 (Fin.cast eY k))
    (fun t => (zpt_injective hζ t.1).comp (Fin.cast_injective eY)) (fun t k => ?_) x
    (fun t k => congrFun hx (t.1, t.2.1, t.2.2, Fin.cast eY k))
  rw [eval₂_twistPoly_eq_zero]
  rw [TwistedRing.lift_of, zpt_pow hζ hη hγ _ _ t.2.1]

/-- `dim_K R'_K = 2·φ(p)·n·n`. -/
theorem finrank_RK : Module.finrank K (RK K p m) = 2 * LK K p * 2 ^ m * 2 ^ m := by
  have := (GK_monic K).free_adjoinRoot
  have := (cyclotomic.monic p (GK K)).free_adjoinRoot
  have := (twistPoly_monic (SK K p) (iK K p) (2 ^ m)).free_adjoinRoot
  have := (twistPoly_monic (RX (iK K p) (2 ^ m)) (AdjoinRoot.of _ (iK K p))
    (2 ^ m)).free_adjoinRoot
  rw [← Module.finrank_mul_finrank K (RX (iK K p) (2 ^ m)) (RK K p m),
    ← Module.finrank_mul_finrank K (SK K p) (RX (iK K p) (2 ^ m)),
    ← Module.finrank_mul_finrank K (GK K) (SK K p),
    (AdjoinRoot.powerBasis' (GK_monic K)).finrank,
    (AdjoinRoot.powerBasis' (cyclotomic.monic p (GK K))).finrank,
    (AdjoinRoot.powerBasis' (twistPoly_monic (SK K p) (iK K p) (2 ^ m))).finrank,
    (AdjoinRoot.powerBasis' (twistPoly_monic (RX (iK K p) (2 ^ m)) (AdjoinRoot.of _ (iK K p))
      (2 ^ m))).finrank]
  simp [AdjoinRoot.powerBasis', natDegree_twistPoly]

include hζ hη hγ in
/-- **Theorem** ([GL25, §4.1]). `σ_int : R'_K → M_n(K)^{2φ(p)}` is a bijection. -/
theorem decodeInt_bijective (hgen : IsGen γ p) :
    Function.Bijective (decodeInt (m := m) hζ hη hγ) := by
  have := (GK_monic K).finite_adjoinRoot
  have := (cyclotomic.monic p (GK K)).finite_adjoinRoot
  have := (twistPoly_monic (SK K p) (iK K p) (2 ^ m)).finite_adjoinRoot
  have := (twistPoly_monic (RX (iK K p) (2 ^ m)) (AdjoinRoot.of _ (iK K p))
    (2 ^ m)).finite_adjoinRoot
  have : FiniteDimensional K (SK K p) := Module.Finite.trans (GK K) _
  have : FiniteDimensional K (RX (iK K p) (2 ^ m)) := Module.Finite.trans (SK K p) _
  have : FiniteDimensional K (RK K p m) := Module.Finite.trans (RX (iK K p) (2 ^ m)) _
  have hinj := decodeInt_injective hζ hη hγ hgen
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_RK, Module.finrank_fintype_fun_eq_card]
  simp [Fintype.card_prod, Fintype.card_bool, mul_assoc]

/-- **Definition** (`EncodeInt = σ_int⁻¹`, [GL25, §4.1]). -/
noncomputable def encodeIntEquiv (hgen : IsGen γ p) :
    RK K p m ≃ₗ[K] (Bool × Fin (LK K p) × Fin (2 ^ m) × Fin (2 ^ m) → K) :=
  LinearEquiv.ofBijective (decodeInt hζ hη hγ) (decodeInt_bijective hζ hη hγ hgen)

end FheSchemes.GL.IntEncoding
