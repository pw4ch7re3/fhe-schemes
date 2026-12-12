/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Assumption
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The decisional NTRU problems ([BIPPS22, §2.4, Definitions 2 and 3])

**[BIPPS22, Definition 2] (NTRU).** "Let `N > 0`, `Q > 1` be integers and
`R := ℤ[X]/⟨X^N + 1⟩`. Let `σ > 0` be a real number, `g, f ← χ_σ^N` and `f` be invertible in
`R_Q`. … The `(N, Q, σ)`-decisional-NTRU problem is to distinguish between `h := g·f⁻¹ mod Q`
and a uniformly random polynomial sampled from `R_Q`."

**[BIPPS22, Definition 3] (Matrix NTRU).** The same with `G, F ← χ_σ^{n×n}`, `F` invertible
modulo `q`, `H := G·F⁻¹ mod q`, against a uniform matrix in `ℤ_q^{n×n}`.

As for (R)LWE the assumptions are advantage definitions, not axioms.

## Modelling choices

* The distributions of `f` and `g` are parameters `Df`, `Dg` on integer coefficient vectors
  (resp. integer matrices). The paper's "`f ← χ_σ^N` and `f` invertible" is `Df` = `χ_σ^N`
  conditioned on invertibility; `ntruKey_mul` needs invertibility as a hypothesis and the
  advantage is defined for any `Df`.
* `f⁻¹` is `Ring.inverse`, which is `0` on non-units.
* Only the decisional problems are defined; the computational ones (recover `f, g`) are not
  used by any reduction yet.
-/

namespace FheSchemes.NTRU

open PMF NegacyclicRing RLWE

section Ring

variable {Q N : ℕ} [NeZero Q] [NeZero N] [Fact (1 < Q)]

/-- **Definition** ([BIPPS22, Definition 2]). The NTRU public element `h = g·f⁻¹ ∈ R_Q`. -/
noncomputable def ntruKey (f g : Fin N → ℤ) : Rq Q N :=
  ofIntCoeffs g * Ring.inverse (ofIntCoeffs f)

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
/-- `h·f = g` when `f` is invertible in `R_Q`. -/
lemma ntruKey_mul {f g : Fin N → ℤ} (hf : IsUnit (ofIntCoeffs (q := Q) (N := N) f)) :
    ntruKey f g * ofIntCoeffs f = ofIntCoeffs (q := Q) g := by
  rw [ntruKey, mul_assoc, Ring.inverse_mul_cancel _ hf, mul_one]

/-- **Definition.** The distribution of `h = g·f⁻¹`. -/
noncomputable def realDist (Df Dg : PMF (Fin N → ℤ)) : PMF (Rq Q N) :=
  Df.bind fun f => Dg.bind fun g => PMF.pure (ntruKey f g)

/-- **Definition** (decisional-NTRU advantage, [BIPPS22, Definition 2]). -/
noncomputable def advantage (Df Dg : PMF (Fin N → ℤ)) (D : Rq Q N → PMF Bool) : ℝ :=
  distAdv D (realDist Df Dg) uniformRq

end Ring

section Matrix

variable {n q : ℕ} [NeZero q]

/-- **Definition** ([BIPPS22, Definition 3]). `H = G·F⁻¹ mod q`. -/
noncomputable def matrixKey (F G : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod q) :=
  G.map (Int.cast) * (F.map (Int.cast))⁻¹

omit [NeZero q] in
/-- `H·F = G` when `F` is invertible modulo `q`. -/
lemma matrixKey_mul {F G : Matrix (Fin n) (Fin n) ℤ}
    (hF : IsUnit (F.map (Int.cast : ℤ → ZMod q)).det) :
    matrixKey (q := q) F G * F.map Int.cast = G.map Int.cast := by
  rw [matrixKey, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]

/-- **Definition.** The distribution of `H = G·F⁻¹`. -/
noncomputable def matrixRealDist (DF DG : PMF (Matrix (Fin n) (Fin n) ℤ)) :
    PMF (Matrix (Fin n) (Fin n) (ZMod q)) :=
  DF.bind fun F => DG.bind fun G => PMF.pure (matrixKey F G)

/-- **Definition** (decisional-matrix-NTRU advantage, [BIPPS22, Definition 3]). -/
noncomputable def matrixAdvantage (DF DG : PMF (Matrix (Fin n) (Fin n) ℤ))
    (D : Matrix (Fin n) (Fin n) (ZMod q) → PMF Bool) : ℝ :=
  distAdv D (matrixRealDist DF DG) (uniform (Fin n → Fin n → ZMod q))

end Matrix

end FheSchemes.NTRU
