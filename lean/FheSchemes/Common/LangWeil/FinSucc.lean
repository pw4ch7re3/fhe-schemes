/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.LinearChange

/-!
# Eliminating `X₀`: `finSuccEquiv` and linear changes

`finSuccEquiv : R[X₀,…,Xₙ] ≃ R[X₁,…,Xₙ][X₀]` views a polynomial as a polynomial in `X₀`.
We record how it interacts with coefficient maps and with linear changes of the variables
`X₁,…,Xₙ` (block matrices `blockOne B = diag(1, B)`), and that for `D = deg f` the
`X₀^D`-coefficient is the constant `f_{(D,0,…,0)}`. These are the bookkeeping facts of the
elimination step in the proof of [CM06, Lemma 2.2].
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `X₀^{deg f}`-coefficient of `f` as a polynomial in `X₀` is a constant. -/
theorem coeff_finSuccEquiv_totalDegree (f : MvPolynomial (Fin (n + 1)) R) :
    (finSuccEquiv R n f).coeff f.totalDegree = C (f.coeff (Finsupp.single 0 f.totalDegree)) := by
  set D := f.totalDegree
  by_cases h0 : (finSuccEquiv R n f).coeff D = 0
  · rw [h0]
    have := finSuccEquiv_coeff_coeff 0 f D
    rw [h0, show (0 : Fin n →₀ ℕ).cons D = Finsupp.single 0 D by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp] at this
    rw [← this]; simp
  · have hdeg := totalDegree_coeff_finSuccEquiv_add_le f D h0
    have h00 : ((finSuccEquiv R n f).coeff D).totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp h00, finSuccEquiv_coeff_coeff,
      show (0 : Fin n →₀ ℕ).cons D = Finsupp.single 0 D by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp]

variable {S : Type*} [CommRing S]

/-- `finSuccEquiv` commutes with coefficient maps. -/
theorem finSuccEquiv_map (φ : R →+* S) (f : MvPolynomial (Fin (n + 1)) R) :
    finSuccEquiv S n (map φ f) = (finSuccEquiv R n f).map (map φ) := by
  have : ((finSuccEquiv S n).toRingEquiv.toRingHom.comp (map φ)) =
      (Polynomial.mapRingHom (map φ)).comp (finSuccEquiv R n).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [finSuccEquiv_apply]
      · simp [finSuccEquiv_apply]
  exact congrArg (· f) this

/-- The block matrix `diag(1, B)` acting on `X₀, X₁, …, Xₙ`. -/
def blockOne (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

section Field

variable {K : Type*} [Field K] {L : Type*} [Field L]

/-- Changing only `X₁,…,Xₙ` by `B` acts on the coefficients of the `X₀`-expansion. -/
theorem finSuccEquiv_linSubst_blockOne (B : Matrix (Fin n) (Fin n) K)
    (f : MvPolynomial (Fin (n + 1)) K) :
    finSuccEquiv K n (linSubst (blockOne B) f) =
      (finSuccEquiv K n f).map (linSubst B : MvPolynomial (Fin n) K →+* _) := by
  have : ((finSuccEquiv K n).toRingEquiv.toRingHom.comp
      (linSubst (blockOne B) : MvPolynomial (Fin (n + 1)) K →+* _)) =
      (Polynomial.mapRingHom (linSubst B : MvPolynomial (Fin n) K →+* _)).comp
        (finSuccEquiv K n).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [finSuccEquiv_apply, linSubst]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [linSubst, linForm, blockOne, Fin.sum_univ_succ, finSuccEquiv_apply]
      · simp [linSubst, linForm, blockOne, Fin.sum_univ_succ, finSuccEquiv_apply,
          Polynomial.C_mul]
  exact congrArg (· f) this

/-- Coefficient maps commute with linear changes. -/
theorem map_linSubst (φ : K →+* L) (A : Matrix (Fin n) (Fin n) K)
    (f : MvPolynomial (Fin n) K) :
    map φ (linSubst A f) = linSubst (A.map φ) (map φ f) := by
  have : ((map φ : MvPolynomial (Fin n) K →+* _).comp (linSubst A : MvPolynomial (Fin n) K →+* _))
      = (linSubst (A.map φ) : MvPolynomial (Fin n) L →+* _).comp (map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linSubst]
    · intro i; simp [linSubst, linForm]
  exact congrArg (· f) this

end Field

end FheSchemes.LangWeil
