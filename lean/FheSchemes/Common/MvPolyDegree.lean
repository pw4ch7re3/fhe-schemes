/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Degree under substitution

`totalDegree_bind₁_le`: substituting polynomials of degree `≤ D` for the variables of `p`
gives degree `≤ deg p · D` (used for the depth/degree count of [DGHV10, Theorem 6.2]).
-/

namespace FheSchemes.MvPoly

open MvPolynomial Finset

theorem totalDegree_bind₁_le {σ τ R : Type*} [CommRing R] (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) {D : ℕ} (hf : ∀ i, (f i).totalDegree ≤ D) :
    (bind₁ f p).totalDegree ≤ p.totalDegree * D := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * D :=
        sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i ∈ m.support, m i) * D := (sum_mul _ _ _).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

end FheSchemes.MvPoly
