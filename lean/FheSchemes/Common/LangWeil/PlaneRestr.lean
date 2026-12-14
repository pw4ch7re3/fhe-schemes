/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.PlaneChi
import FheSchemes.Common.LangWeil.Biv

/-!
# Lines and planes through the generic restriction `χ` ([CM06, (10)], [Kal95, §4])

* `linePoly f ν ω = f(X + ν₁, ω₂X + ν₂, …, ω_nX + ν_n) ∈ L[X]`, the restriction of `f` to the
  line through `ν` with direction `(1, ω)`; `lineRestr_chi`: `χ(X, 0) = linePoly`.
* `coeff_chi_top`: the `X^δ`-coefficient of `χ` is `ldcf = [X^δ] linePoly` (the generic leading
  coefficient (30) of [Kal95] evaluated at `ω`).
* `planePoly f ν ω η = f(X + ν₁, ω₂X + η₂Y + ν₂, …) ∈ L[X, Y]`, the restriction `f_L` of `f` to the
  plane `L` with parametrization (10) of [CM06, §4]; `toBiv_planePoly`: `f_L = χ(X, Y, η)`.
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- A ring hom fixing `L` commutes with `aeval`. -/
lemma map_aeval_of_comm {ι A B : Type*} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    (φ : A →+* B) (hφ : ∀ c : L, φ (algebraMap L A c) = algebraMap L B c) (g : ι → A)
    (f : MvPolynomial ι L) : φ (MvPolynomial.aeval g f) = MvPolynomial.aeval (φ ∘ g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [hφ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Generators of the line restriction. -/
noncomputable def lineGen (ν : Fin (r + 1) → L) (ω : Fin r → L) : Fin (r + 1) → Polynomial L :=
  Fin.cases (X + C (ν 0)) (fun i ↦ C (ω i) * X + C (ν i.succ))

/-- `f(X + ν₁, ω₂X + ν₂, …, ω_nX + ν_n)`: `f` on the line through `ν` with direction `(1, ω)`. -/
noncomputable def linePoly (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω : Fin r → L) : Polynomial L :=
  MvPolynomial.aeval (lineGen ν ω) f

/-- `χ(X, 0)` is the line restriction. -/
theorem lineRestr_chi (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    lineRestr (chi f ν ω) = linePoly f ν ω := by
  set φ : Polynomial (Polynomial (MvPolynomial (Fin r) L)) →+* Polynomial L :=
    (mapRingHom MvPolynomial.constantCoeff).comp (mapRingHom constantCoeff)
  have hlr : lineRestr (chi f ν ω) = φ (chi f ν ω) := by
    simp [lineRestr, φ, Polynomial.map_map]
  have hφ : ∀ c : L, φ (algebraMap L _ c) = algebraMap L _ c := fun c ↦ by
    simp [φ, Polynomial.algebraMap_apply]
  have key := map_aeval_of_comm φ hφ (gen ν ω) f
  have hg : ⇑φ ∘ gen ν ω = lineGen ν ω := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [φ, gen, lineGen]
    · simp [φ, gen, lineGen]
  rw [hlr, chi, key, hg, linePoly]

/-- **Leading coefficient of `χ`**: `[X^δ]χ = ldcf_X χ(X, 0)` (constant), `δ = deg f`. -/
theorem coeff_chi_top (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    (chi f ν ω).coeff f.totalDegree =
      C (MvPolynomial.C ((linePoly f ν ω).coeff f.totalDegree)) := by
  rw [(shape_chi f ν ω).coeff_top, ← lineRestr_chi, lineRestr, coeff_map, coeff_map,
    constantCoeff_apply]

/-- Generators of the plane restriction (10). -/
noncomputable def planeGen (ν : Fin (r + 1) → L) (ω η : Fin r → L) :
    Fin (r + 1) → MvPolynomial (Fin 2) L :=
  Fin.cases (MvPolynomial.X 0 + MvPolynomial.C (ν 0))
    (fun i ↦ MvPolynomial.C (ω i) * MvPolynomial.X 0 + MvPolynomial.C (η i) * MvPolynomial.X 1 +
      MvPolynomial.C (ν i.succ))

/-- **The restriction `f_L` of `f` to the plane (10)** of [CM06, §4]:
`X₁ = ν₁ + X`, `X_i = ν_i + ω_iX + η_iY`. -/
noncomputable def planePoly (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω η : Fin r → L) : MvPolynomial (Fin 2) L :=
  MvPolynomial.aeval (planeGen ν ω η) f

/-- `f_L = χ(X, Y, η)`. -/
theorem toBiv_planePoly (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω η : Fin r → L) : toBiv (planePoly f ν ω η) = specZ η (chi f ν ω) := by
  rw [planePoly, specZ, chi]
  have h1 : toBiv (MvPolynomial.aeval (planeGen ν ω η) f) =
      MvPolynomial.aeval (toBiv ∘ planeGen ν ω η) f :=
    map_aeval_of_comm (toBiv : MvPolynomial (Fin 2) L ≃ₐ[L] _).toRingHom
      (fun c ↦ AlgEquiv.commutes _ c) _ f
  have h2 := map_aeval_of_comm (Polynomial.mapRingHom (Polynomial.mapRingHom
      (MvPolynomial.eval η))) (fun c ↦ by simp [Polynomial.algebraMap_apply]) (gen ν ω) f
  have hgen : toBiv ∘ planeGen ν ω η = (Polynomial.mapRingHom (Polynomial.mapRingHom
      (MvPolynomial.eval η))) ∘ gen ν ω := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Function.comp, planeGen, gen, Fin.cases_zero, map_add, toBiv_X0, toBiv_C,
        coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, MvPolynomial.eval_C]
    · simp only [Function.comp, planeGen, gen, Fin.cases_succ, map_add, map_mul, toBiv_X0,
        toBiv_X1, toBiv_C, coe_mapRingHom, Polynomial.map_X, Polynomial.map_C,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [h1, hgen, ← h2, coe_mapRingHom]

end FheSchemes.LangWeil
