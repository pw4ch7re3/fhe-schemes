/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.FactorTest
import FheSchemes.Common.LangWeil.LinearSystem

/-!
# The common core of [Kal95, Theorem 5] and [CM06, Theorem 3.3]

Let `χ ∈ L[Z][Y][X]` (`Z = (Z₂,…,Z_n)`) be irreducible, of `X`-degree `δ` with a unit leading
coefficient, of total `(X, Y)`-degree `δ`, with every `Z` accompanied by a `Y` (`GoodY`
coefficients), and let `ζ` be a simple root of `χ(X, 0) ∈ L[X]`. For `D < δ` and `ℓ ≥ Dδ` there is
a nonzero `Ψ ∈ L[Z]` of degree at most `Σ_{j=0}^{N} (ℓ − j)`, `N = (D+1)(D+2)/2 − 1`, such that
for every `η` with `Ψ(η) ≠ 0`: whenever `χ(X, Y, η) = g·h` with `g` "monic of degree `m ≤ D`",
the cofactor `h` vanishes at `(ζ, 0)`.

This is exactly the argument of [Kal95, proof of Theorem 5] / [CM06, proof of Theorem 3.3]:
the truncated root `α` of `χ` over `L[Z]` (`exists_truncRoot`), the linear system (8) for `m = D`,
unsolvable over `L(Z)` by irreducibility (`no_solution_of_irreducible`), the maximal minor `Ψ`
(`exists_obstruction`), and the specialized system, solvable as soon as `χ(X, Y, η)` has such a
factor (`solution_of_factor`).
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {σ : Type*}

/-- `χ(X, Y, η)`: specialization of the `Z`'s. -/
noncomputable def specZ (η : σ → L) (χ : Polynomial (Polynomial (MvPolynomial σ L))) :
    Polynomial (Polynomial L) :=
  χ.map (Polynomial.mapRingHom (MvPolynomial.eval η))

lemma eval_specZ (η : σ → L) (χ : Polynomial (Polynomial (MvPolynomial σ L)))
    (α : Polynomial (MvPolynomial σ L)) :
    (specZ η χ).eval (α.map (MvPolynomial.eval η)) =
      (χ.eval α).map (MvPolynomial.eval η) := by
  rw [specZ, ← coe_mapRingHom, eval_map, eval₂_hom, coe_mapRingHom]

/-- **Core of [Kal95, Theorem 5] and [CM06, Theorem 3.3].** -/
theorem bertini_core [UniqueFactorizationMonoid (Polynomial (MvPolynomial σ L))]
    {χ : Polynomial (Polynomial (MvPolynomial σ L))}
    (hgood : ∀ j, GoodY (χ.coeff j)) {δ : ℕ} (hdeg : χ.natDegree = δ)
    (hlead : IsUnit (χ.coeff δ))
    (hshape : ∀ j, χ.coeff j ≠ 0 → (χ.coeff j).natDegree + j ≤ δ) (hirr : Irreducible χ)
    {ζ : L} (hζ : (lineRestr χ).eval ζ = 0) (hu : (lineRestr χ).derivative.eval ζ ≠ 0)
    {D ℓ : ℕ} (hD : D < δ) (hℓ : D * δ ≤ ℓ) :
    ∃ Ψ : MvPolynomial σ L, Ψ ≠ 0 ∧
      Ψ.totalDegree ≤ ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (ℓ - j) ∧
      ∀ η : σ → L, MvPolynomial.eval η Ψ ≠ 0 →
        ∀ g h : Polynomial (Polynomial L), specZ η χ = g * h →
          ∀ m ≤ D, g.natDegree ≤ m → g.coeff m = 1 →
            (∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ m) →
              (h.map constantCoeff).eval ζ = 0 := by
  classical
  obtain ⟨α, hαgood, hα0, hαdvd⟩ := exists_truncRoot hgood hζ hu ℓ
  have hA : ∀ k p, (sysA D ℓ α k p).totalDegree ≤ k := fun k p ↦
    (goodY_X.pow _).mul (hαgood.pow _) k
  have hb : ∀ k, (sysB D ℓ α k).totalDegree ≤ k := fun k ↦
    (hαgood.pow D).neg k
  have hns : ∀ (c : MvPolynomial σ L) (u : Idx D → MvPolynomial σ L),
      (∀ k, ∑ p, sysA D ℓ α k p * u p = c * sysB D ℓ α k) → c = 0 :=
    fun c u hsys ↦ no_solution_of_irreducible hirr hdeg hlead hshape hαdvd hD hℓ hsys
  obtain ⟨Ψ, hΨ0, hΨdeg, hΨspec⟩ := exists_obstruction (sysA D ℓ α) (sysB D ℓ α) hA hb hns
  refine ⟨Ψ, hΨ0, hΨdeg, ?_⟩
  intro η hη g h hfac m hmD hgdeg hglead hgshape
  by_contra hne
  set αη := α.map (MvPolynomial.eval η)
  have hαη : X ^ (ℓ + 1) ∣ (specZ η χ).eval αη := by
    rw [eval_specZ]
    obtain ⟨q, hq⟩ := hαdvd
    exact ⟨q.map (MvPolynomial.eval η), by rw [hq, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X]⟩
  have hαη0 : αη.coeff 0 = ζ := by
    rw [coeff_map, hα0, MvPolynomial.eval_C]
  have hh : IsUnit ((h.eval αη).coeff 0) := by
    rw [coeff_zero_eval, hαη0]; exact isUnit_iff_ne_zero.mpr hne
  have hsol := solution_of_factor hfac hαη hh hmD hgdeg hglead hgshape
  apply hΨspec η hη (coeffsOf D (X ^ (D - m) * g))
  intro k
  have := hsol k
  rw [one_mul] at this
  simp only [αη, sysA_map, sysB_map] at this
  exact this

end FheSchemes.LangWeil
