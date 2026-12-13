/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.BaseRing
import FheSchemes.Common.AdjoinRootCoeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The matrix encoding `σ` is a bijection ([GL25, §3.1])

[GL25, §3.1] defines `σ : ℂ[X, Y, W]/⟨Xⁿ − i, Yⁿ − i, Φ_p(W)⟩ → M_n(ℂ)^{φ(p)}`,
`σ(m) = (m(ζ_j, ζ_k, η_ℓ))`, and says "We use `σ` for decoding and `σ⁻¹` for encoding" without
proving that `σ` is invertible. We prove it.

Here `S_ℂ = ℂ[W]/Φ_p(W)` (`SC`), `R'_ℂ = S_ℂ[X, Y]/⟨Xⁿ − i, Yⁿ − i⟩` (`RC`, `n = 2^m`),
`ζ = e^{2πi/4n}`, `ζ_j = ζ^{5^j}`, `η = e^{2πi/p}` and `η_ℓ = η^{γ^ℓ}` for a generator `γ` of
`ℤ_p^*` ([GL25, §2.1]), `ℓ < deg Φ_p = φ(p)`.

* `decode`: `σ` as a `ℂ`-linear map `R'_ℂ → ℂ^{φ(p) × n × n}`; each entry is `dec` of
  `Schemes/GL/MatrixEncoding`.
* `decode_injective`: three applications of `AdjoinRootCoeff.eq_zero_of_forall_lift`
  (`W`, then `X`, then `Y`), using that the `ζ_j` (`zeta_injective`, via `five_index_injective`)
  and the `η_ℓ` (`eta_injective`, `γ` of order `φ(p)` in `ℤ_p^*`) are distinct.
* `finrank_RC`: `dim_ℂ R'_ℂ = φ(p)·n·n` (power bases of the three quotients).
* `decode_bijective` ([GL25, §3.1]): `σ` is bijective; `encode = σ⁻¹` (`encodeEquiv`).
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL.Encoding

open Polynomial TracePairing TwistedRing Complex BaseRing

variable (p : ℕ) [NeZero p]

/-- **Definition** ([GL25, §3.1]). `S_ℂ = ℂ[W]/Φ_p(W)`. -/
abbrev SC := AdjoinRoot (cyclotomic p ℂ)

/-- `i ∈ S_ℂ`. -/
noncomputable def iC : SC p := AdjoinRoot.of _ I

/-- **Definition** ([GL25, §3.1]). `R'_ℂ = ℂ[X, Y, W]/⟨Xⁿ − i, Yⁿ − i, Φ_p(W)⟩`, `n = 2^m`. -/
abbrev RC (m : ℕ) := RY (iC p) (2 ^ m)

/-- The number of matrices, `deg Φ_p = φ(p)`. -/
noncomputable abbrev L : ℕ := (cyclotomic p ℂ).natDegree

lemma L_eq : L p = p.totient := natDegree_cyclotomic p ℂ

lemma L_pos : 0 < L p := by
  rw [L_eq]; exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))

instance : Nontrivial (SC p) :=
  AdjoinRoot.nontrivial _ (by
    rw [degree_eq_natDegree (cyclotomic_ne_zero p ℂ)]
    exact_mod_cast (L_pos p).ne')

variable {p}

/-- `η_ℓ = η^{γ^ℓ}`. -/
noncomputable def eta (γ : ℕ) (ℓ : Fin (L p)) : ℂ := etaC p ^ (γ ^ (ℓ : ℕ))

variable {γ : ℕ} (hγ : γ.Coprime p) (m : ℕ)

include hγ in
lemma isPrimitiveRoot_eta' (ℓ : Fin (L p)) : IsPrimitiveRoot (eta γ ℓ) p :=
  isPrimitiveRoot_eta (isPrimitiveRoot_etaC (Nat.pos_of_ne_zero (NeZero.ne p))) hγ ℓ

/-- **Definition.** `φ_ℓ : S_ℂ → ℂ`, `W ↦ η_ℓ`. -/
noncomputable def phiL (ℓ : Fin (L p)) : SC p →+* ℂ :=
  AdjoinRoot.lift (RingHom.id ℂ) (eta γ ℓ) (by
    rw [eval₂_eq_eval_map, Polynomial.map_id]
    exact (isPrimitiveRoot_eta' hγ ℓ).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne p)))

lemma phiL_i (ℓ : Fin (L p)) : phiL hγ ℓ (iC p) = zetaC m ^ (2 ^ m) := by
  rw [phiL, iC, AdjoinRoot.lift_of, zetaC_pow]
  rfl

/-- **Definition** (`σ`, [GL25, §3.1]). `σ(x)_{ℓ,j,k} = x(ζ_j, ζ_k, η_ℓ)`. -/
noncomputable def decodeFun (x : RC p m) : Fin (L p) × Fin (2 ^ m) × Fin (2 ^ m) → ℂ :=
  fun t => dec (isPrimitiveRoot_zetaC m) (phiL_i hγ m t.1) x t.2.1 t.2.2

lemma algebraMap_RC (c : ℂ) :
    algebraMap ℂ (RC p m) c = ι (AdjoinRoot.of _ (AdjoinRoot.of _ c)) := by
  simp [AdjoinRoot.algebraMap_eq']

/-- **Definition** (`σ` as a `ℂ`-linear map). -/
noncomputable def decode : RC p m →ₗ[ℂ] (Fin (L p) × Fin (2 ^ m) × Fin (2 ^ m) → ℂ) where
  toFun := decodeFun hγ m
  map_add' x y := by ext t; simp [decodeFun, dec]
  map_smul' c x := by
    ext t
    simp only [decodeFun, dec, Algebra.smul_def, map_mul, RingHom.id_apply, Pi.smul_apply,
      algebraMap_RC]
    congr 1
    simp [TracePairing.eval, TwistedRing.lift, phiL, AdjoinRoot.lift_of]

/-- The `ζ^{5^j}`, `j < n`, are distinct, for `ζ` a primitive `4n`-th root of unity in a field. -/
lemma fivePow_injective {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) :
    Function.Injective (fun j : Fin (2 ^ m) => ζ ^ (5 ^ (j : ℕ))) := by
  intro a b hab
  wlog h : (a : ℕ) ≤ b generalizing a b
  · exact (this hab.symm (le_of_not_ge h)).symm
  apply five_index_injective m
  simp only at hab
  have h5 : 5 ^ (a : ℕ) ≤ 5 ^ (b : ℕ) := Nat.pow_le_pow_right (by norm_num) h
  have hne : ζ ^ (5 ^ (a : ℕ)) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by positivity))
  have h1 : ζ ^ (5 ^ (b : ℕ) - 5 ^ (a : ℕ)) = 1 := by
    have : ζ ^ (5 ^ (a : ℕ)) * ζ ^ (5 ^ (b : ℕ) - 5 ^ (a : ℕ)) = ζ ^ (5 ^ (a : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' h5, hab]
    exact (mul_eq_left₀ hne).1 this
  have hdvd := (hζ.pow_eq_one_iff_dvd _).1 h1
  rw [five_pow_eq (b : ℕ), five_pow_eq (a : ℕ)] at hdvd h5
  simp only
  rw [ZMod.natCast_eq_natCast_iff]
  refine (Nat.modEq_iff_dvd' (by omega)).2 ?_
  have : 1 + 4 * ((5 ^ (b : ℕ) - 1) / 4) - (1 + 4 * ((5 ^ (a : ℕ) - 1) / 4))
      = 4 * ((5 ^ (b : ℕ) - 1) / 4 - (5 ^ (a : ℕ) - 1) / 4) := by omega
  rw [this] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd

/-- The `ζ_j = ζ^{5^j}`, `j < n`, are distinct. -/
lemma zeta_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) :
    Function.Injective (zeta (m := m) ζ) :=
  fivePow_injective m hζ

/-- **Definition** (generator of `ℤ_p^*`, [GL25, §2.1]). -/
def IsGen (γ : ℕ) (p : ℕ) : Prop := orderOf (γ : ZMod p) = p.totient

/-- `η^{γ^a} = η^{γ^b}` with `a, b < φ(p)` forces `a = b` when `γ` generates `ℤ_p^*`. -/
lemma gammaPow_inj {K : Type*} [Field K] {η : K} (hη : IsPrimitiveRoot η p) {γ : ℕ}
    (hgen : IsGen γ p) {a b : ℕ} (ha : a < p.totient) (hb : b < p.totient)
    (hab : η ^ (γ ^ a) = η ^ (γ ^ b)) : a = b := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have key : ∀ x y : ℕ, η ^ x = η ^ y → y ≤ x → (x : ZMod p) = (y : ZMod p) := by
    intro x y hxy hyx
    have hne : η ^ y ≠ 0 := pow_ne_zero _ (hη.ne_zero hp.ne')
    have h1 : η ^ (x - y) = 1 := by
      have : η ^ y * η ^ (x - y) = η ^ y := by
        rw [← pow_add, Nat.add_sub_cancel' hyx, hxy]
      exact (mul_eq_left₀ hne).1 this
    rw [ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' hyx).2 ((hη.pow_eq_one_iff_dvd _).1 h1)).symm
  have hcast : ((γ : ZMod p)) ^ a = (γ : ZMod p) ^ b := by
    rcases le_total (γ ^ a) (γ ^ b) with h | h
    · have := key _ _ hab.symm h
      push_cast at this
      exact this.symm
    · have := key _ _ hab h
      push_cast at this
      exact this
  have ha' : a ∈ Set.Iio (orderOf (γ : ZMod p)) := by rw [hgen]; exact ha
  have hb' : b ∈ Set.Iio (orderOf (γ : ZMod p)) := by rw [hgen]; exact hb
  exact pow_injOn_Iio_orderOf ha' hb' hcast

include hγ in
/-- The `η_ℓ = η^{γ^ℓ}`, `ℓ < φ(p)`, are distinct when `γ` generates `ℤ_p^*`. -/
lemma eta_injective (hgen : IsGen γ p) : Function.Injective (eta (p := p) γ) := fun a b hab =>
  Fin.ext (gammaPow_inj (isPrimitiveRoot_etaC (Nat.pos_of_ne_zero (NeZero.ne p))) hgen
    (L_eq p ▸ a.2) (L_eq p ▸ b.2) hab)

lemma zeta_pow_n' (j : Fin (2 ^ m)) (ℓ : Fin (L p)) :
    zeta (zetaC m) j ^ (2 ^ m) = phiL hγ ℓ (iC p) :=
  zeta_pow_n (isPrimitiveRoot_zetaC m) (phiL_i hγ m ℓ) j

include hγ in
/-- **Theorem** ([GL25, §3.1]). `σ` is injective. -/
theorem decode_injective (hgen : IsGen γ p) : Function.Injective (decode hγ m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hn : 0 < 2 ^ m := by positivity
  have hzi := zeta_injective m (isPrimitiveRoot_zetaC m)
  -- level `W`: `S_ℂ`
  have hS : ∀ r : SC p, (∀ ℓ, phiL hγ ℓ r = 0) → r = 0 := by
    intro r hr
    refine AdjoinRootCoeff.eq_zero_of_forall_lift (cyclotomic.monic p ℂ) (L_pos p)
      (fun _ : Unit => RingHom.id ℂ) (fun r h => h ()) (fun _ => eta γ)
      (fun _ => eta_injective hγ hgen) (fun _ ℓ => ?_) r (fun _ ℓ => hr ℓ)
    rw [eval₂_eq_eval_map, Polynomial.map_id]
    exact (isPrimitiveRoot_eta' hγ ℓ).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne p))
  -- level `X`: `R_ℂ`
  have hdX : 0 < (twistPoly (SC p) (iC p) (2 ^ m)).natDegree := by
    rw [natDegree_twistPoly]; exact hn
  have hX : ∀ r : RX (iC p) (2 ^ m),
      (∀ t : Fin (L p) × Fin (2 ^ m),
        TwistedRing.lift (phiL hγ t.1) (zeta (zetaC m) t.2) (zeta_pow_n' hγ m t.2 t.1) r = 0)
      → r = 0 := by
    intro r hr
    have e : (twistPoly (SC p) (iC p) (2 ^ m)).natDegree = 2 ^ m := natDegree_twistPoly
    refine AdjoinRootCoeff.eq_zero_of_forall_lift (twistPoly_monic _ _ _) hdX
      (fun ℓ => phiL hγ ℓ) hS (fun ℓ j => zeta (zetaC m) (Fin.cast e j))
      (fun ℓ => hzi.comp (Fin.cast_injective e))
      (fun ℓ j => eval₂_twistPoly_eq_zero _ (zeta_pow_n' hγ m _ ℓ)) r (fun ℓ j => ?_)
    exact hr (ℓ, Fin.cast e j)
  -- level `Y`: `R'_ℂ`
  have hdY : 0 < (twistPoly (RX (iC p) (2 ^ m)) (AdjoinRoot.of _ (iC p)) (2 ^ m)).natDegree := by
    rw [natDegree_twistPoly]; exact hn
  have e : (twistPoly (RX (iC p) (2 ^ m)) (AdjoinRoot.of _ (iC p)) (2 ^ m)).natDegree = 2 ^ m :=
    natDegree_twistPoly
  refine AdjoinRootCoeff.eq_zero_of_forall_lift (twistPoly_monic _ _ _) hdY
    (fun t : Fin (L p) × Fin (2 ^ m) =>
      TwistedRing.lift (phiL hγ t.1) (zeta (zetaC m) t.2) (zeta_pow_n' hγ m t.2 t.1)) hX
    (fun t k => zeta (zetaC m) (Fin.cast e k)) (fun t => hzi.comp (Fin.cast_injective e))
    (fun t k => ?_) x (fun t k => ?_)
  · rw [eval₂_twistPoly_eq_zero]
    rw [TwistedRing.lift_of, zeta_pow_n' hγ m _ t.1]
  · have := congrFun hx (t.1, t.2, Fin.cast e k)
    exact this

/-- `dim_ℂ R'_ℂ = φ(p)·n·n`. -/
theorem finrank_RC : Module.finrank ℂ (RC p m) = L p * 2 ^ m * 2 ^ m := by
  have := (cyclotomic.monic p ℂ).free_adjoinRoot
  have := (twistPoly_monic (SC p) (iC p) (2 ^ m)).free_adjoinRoot
  have := (twistPoly_monic (RX (iC p) (2 ^ m)) (AdjoinRoot.of _ (iC p)) (2 ^ m)).free_adjoinRoot
  rw [← Module.finrank_mul_finrank ℂ (RX (iC p) (2 ^ m)) (RC p m),
    ← Module.finrank_mul_finrank ℂ (SC p) (RX (iC p) (2 ^ m)),
    (AdjoinRoot.powerBasis' (cyclotomic.monic p ℂ)).finrank,
    (AdjoinRoot.powerBasis' (twistPoly_monic (SC p) (iC p) (2 ^ m))).finrank,
    (AdjoinRoot.powerBasis' (twistPoly_monic (RX (iC p) (2 ^ m)) (AdjoinRoot.of _ (iC p))
      (2 ^ m))).finrank]
  simp [AdjoinRoot.powerBasis', natDegree_twistPoly]

include hγ in
/-- **Theorem** ([GL25, §3.1]). `σ : ℂ[X, Y, W]/⟨Xⁿ − i, Yⁿ − i, Φ_p(W)⟩ → M_n(ℂ)^{φ(p)}` is a
bijection. -/
theorem decode_bijective (hgen : IsGen γ p) : Function.Bijective (decode hγ m) := by
  have := (cyclotomic.monic p ℂ).free_adjoinRoot
  have := (cyclotomic.monic p ℂ).finite_adjoinRoot
  have := (twistPoly_monic (SC p) (iC p) (2 ^ m)).free_adjoinRoot
  have := (twistPoly_monic (SC p) (iC p) (2 ^ m)).finite_adjoinRoot
  have := (twistPoly_monic (RX (iC p) (2 ^ m)) (AdjoinRoot.of _ (iC p)) (2 ^ m)).finite_adjoinRoot
  have : FiniteDimensional ℂ (RX (iC p) (2 ^ m)) := Module.Finite.trans (SC p) _
  have : FiniteDimensional ℂ (RC p m) := Module.Finite.trans (RX (iC p) (2 ^ m)) _
  have hinj := decode_injective hγ m hgen
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_RC, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- **Definition** (`Encode = σ⁻¹`, [GL25, §3.1]). -/
noncomputable def encodeEquiv (hgen : IsGen γ p) :
    RC p m ≃ₗ[ℂ] (Fin (L p) × Fin (2 ^ m) × Fin (2 ^ m) → ℂ) :=
  LinearEquiv.ofBijective (decode hγ m) (decode_bijective hγ m hgen)

end FheSchemes.GL.Encoding
