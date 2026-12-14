/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.PlaneRestr

/-!
# [Kal95, Lemma 5]: the generic plane restriction `χ` is irreducible

**Lemma 5** [Kal95, §4]. If `f` is (absolutely) irreducible and the leading coefficient of `χ`
in `X` is a nonzero constant, then `χ` is irreducible in `L[X, Y, Z₂,…,Z_n]`.

Kaltofen substitutes `z_i ← (X_i − ω_i(X₁ − ν₁) − ν_i)/y` and clears powers of `y`. We use
instead the specialization `Y = 1`: since the leading coefficients of the factors are constants,
a factorization `χ = A·B` into factors of positive `X`-degree specializes to such a
factorization of `χ(X, 1, Z) = f(X + ν₁, ω₂X + Z₂ + ν₂, …)`, which is `f` after an invertible
affine change of coordinates (`affSubst`), hence irreducible.
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- The affine substitution `X₁ ↦ X₁ + ν₁`, `X_i ↦ ω_iX₁ + X_i + ν_i`. -/
noncomputable def affGen (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    Fin (r + 1) → MvPolynomial (Fin (r + 1)) L :=
  Fin.cases (MvPolynomial.X 0 + MvPolynomial.C (ν 0))
    (fun i ↦ MvPolynomial.C (ω i) * MvPolynomial.X 0 + MvPolynomial.X i.succ +
      MvPolynomial.C (ν i.succ))

/-- Its inverse `X₁ ↦ X₁ − ν₁`, `X_i ↦ X_i − ω_i(X₁ − ν₁) − ν_i`. -/
noncomputable def affGenInv (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    Fin (r + 1) → MvPolynomial (Fin (r + 1)) L :=
  Fin.cases (MvPolynomial.X 0 - MvPolynomial.C (ν 0))
    (fun i ↦ MvPolynomial.X i.succ - MvPolynomial.C (ω i) *
      (MvPolynomial.X 0 - MvPolynomial.C (ν 0)) - MvPolynomial.C (ν i.succ))

/-- The affine change of coordinates as an algebra automorphism. -/
noncomputable def affSubst (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    MvPolynomial (Fin (r + 1)) L ≃ₐ[L] MvPolynomial (Fin (r + 1)) L :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (affGen ν ω)) (MvPolynomial.aeval (affGenInv ν ω))
    (by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [affGen, affGenInv]
      · simp [affGen, affGenInv]; ring)
    (by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [affGen, affGenInv]
      · simp [affGen, affGenInv]; ring)

lemma finSuccEquiv_C' (c : L) :
    MvPolynomial.finSuccEquiv L r (MvPolynomial.C c) = C (MvPolynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq]

/-- `χ(X, 1, Z)` is `f` after the affine change, read in `L[Z][X]`. -/
lemma chi_map_eval_one (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω : Fin r → L) :
    (chi f ν ω).map (Polynomial.evalRingHom 1) =
      MvPolynomial.finSuccEquiv L r (affSubst ν ω f) := by
  have h1 := map_aeval_of_comm (Polynomial.mapRingHom (Polynomial.evalRingHom
    (1 : MvPolynomial (Fin r) L))) (fun c ↦ by simp [Polynomial.algebraMap_apply]) (gen ν ω) f
  have h2 := map_aeval_of_comm (MvPolynomial.finSuccEquiv L r : _ ≃ₐ[L] _).toRingHom
    (fun c ↦ AlgEquiv.commutes _ c) (affGen ν ω) f
  rw [chi, ← coe_mapRingHom, h1]
  change _ = (MvPolynomial.finSuccEquiv L r : _ ≃ₐ[L] _).toRingHom
    (MvPolynomial.aeval (affGen ν ω) f)
  rw [h2]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [gen, affGen, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C']
  · simp [gen, affGen, MvPolynomial.finSuccEquiv_X_succ, finSuccEquiv_C',
      MvPolynomial.finSuccEquiv_X_zero]

/-- **[Kal95, Lemma 5].** -/
theorem irreducible_chi {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f)
    (ν : Fin (r + 1) → L) (ω : Fin r → L)
    (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) : Irreducible (chi f ν ω) := by
  classical
  set δ := f.totalDegree
  set χ := chi f ν ω
  have hlead : χ.coeff δ = C (MvPolynomial.C ((linePoly f ν ω).coeff δ)) := coeff_chi_top f ν ω
  have hlunit : IsUnit (χ.coeff δ) := by
    rw [hlead]; exact (isUnit_iff_ne_zero.mpr hl).map (C.comp MvPolynomial.C)
  have hdeg : χ.natDegree = δ := by
    refine le_antisymm (shape_chi f ν ω).natDegree_le (le_natDegree_of_ne_zero hlunit.ne_zero)
  have hδ : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · exfalso
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
      apply hf.not_isUnit
      rw [h]
      have hc : f.coeff 0 ≠ 0 := by
        intro h0; rw [h0, map_zero] at h; exact hf.ne_zero h
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    · exact h
  have hirr1 : Irreducible (χ.map (Polynomial.evalRingHom 1)) := by
    rw [chi_map_eval_one]
    exact (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv L r).toMulEquiv).mpr
      ((MulEquiv.irreducible_iff (affSubst ν ω).toMulEquiv).mpr hf)
  have hlc : χ.leadingCoeff = χ.coeff δ := by rw [leadingCoeff, hdeg]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hlab : IsUnit (a.leadingCoeff * b.leadingCoeff) := by
      rw [← leadingCoeff_mul, ← hab, hlc]; exact hlunit
    have hla := isUnit_of_mul_isUnit_left hlab
    have hlb := isUnit_of_mul_isUnit_right hlab
    have hmap : χ.map (Polynomial.evalRingHom 1) =
        a.map (Polynomial.evalRingHom 1) * b.map (Polynomial.evalRingHom 1) := by
      rw [hab, Polynomial.map_mul]
    have hdega : (a.map (Polynomial.evalRingHom 1)).natDegree = a.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ ((hla.map _).ne_zero)
    have hdegb : (b.map (Polynomial.evalRingHom 1)).natDegree = b.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ ((hlb.map _).ne_zero)
    rcases hirr1.isUnit_or_isUnit hmap with h | h
    · left
      have h0 := natDegree_eq_zero_of_isUnit h
      rw [hdega] at h0
      rw [eq_C_of_natDegree_eq_zero h0]
      have : a.coeff 0 = a.leadingCoeff := by rw [leadingCoeff, h0]
      rw [this]; exact hla.map C
    · right
      have h0 := natDegree_eq_zero_of_isUnit h
      rw [hdegb] at h0
      rw [eq_C_of_natDegree_eq_zero h0]
      have : b.coeff 0 = b.leadingCoeff := by rw [leadingCoeff, h0]
      rw [this]; exact hlb.map C

end FheSchemes.LangWeil
