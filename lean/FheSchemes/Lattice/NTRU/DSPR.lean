/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Assumption
import FheSchemes.Common.NegacyclicIntPoly

/-!
# The decisional small polynomial ratio assumption ([LTV12, §2.7.1, Definition 2.14])

**[LTV12, Definition 2.14] (DSPR).** "it is hard to distinguish the following two
distributions: a polynomial `h := [2g f⁻¹]_q`, where `f'` and `g` are sampled from the
distribution `χ` (conditioned on `f := 2f' + 1` being invertible over `R_q`) … and a
polynomial `u` sampled uniformly at random over `R_q`."

This is the decisional NTRU problem of [BIPPS22, Definition 2] (`Lattice/NTRU/Assumption`)
with the numerator in `2R` and the denominator `≡ 1 (mod 2)`; `dsprDist_eq_realDist` states
this. As there, the conditioning on invertibility is part of the distribution `Df'`, and the
assumption is an advantage definition, not an axiom.

[LTV12, §2.7.1] recalls that for `χ` a discrete Gaussian of width `r > √q·poly(n)` the two
distributions are statistically close [SS11b]; for the small `r` needed for homomorphic
operations DSPR is an assumption, and for "overstretched" `q` (large `q` relative to `n`) it is
broken by subfield lattice attacks [ABD16]. Neither statement is formalized here.
-/

namespace FheSchemes.NTRU

open PMF NegacyclicRing RLWE

variable {q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)]

/-- **Definition** ([LTV12, §2.7]). The key `f = 2f' + 1 ∈ R`, so `f ≡ 1 (mod 2)`. -/
noncomputable def oddKey (f' : Rz N) : Rz N := 2 * f' + 1

/-- **Definition** ([LTV12, §2.7] `Keygen`). The public key `h = [2g·f⁻¹]_q`. -/
noncomputable def dsprKey (q : ℕ) (f' g : Rz N) : Rq q N :=
  red q (2 * g) * Ring.inverse (red q (oddKey f'))

omit [NeZero q] [NeZero N] [Fact (1 < q)] in
/-- `f·h = 2g` in `R_q` when `f` is invertible in `R_q`. -/
lemma red_oddKey_mul_dsprKey {f' g : Rz N} (hf : IsUnit (red q (oddKey f'))) :
    red q (oddKey f') * dsprKey q f' g = red q (2 * g) := by
  rw [dsprKey, mul_comm, mul_assoc, Ring.inverse_mul_cancel _ hf, mul_one]

/-- **Definition.** The distribution of `h = [2g·f⁻¹]_q`, `f' ← Df'`, `g ← Dg`. -/
noncomputable def dsprDist (Df' Dg : PMF (Rz N)) : PMF (Rq q N) :=
  Df'.bind fun f' => Dg.bind fun g => PMF.pure (dsprKey q f' g)

/-- **Definition** (DSPR advantage, [LTV12, Definition 2.14]). -/
noncomputable def dsprAdvantage (Df' Dg : PMF (Rz N)) (D : Rq q N → PMF Bool) : ℝ :=
  distAdv D (dsprDist Df' Dg) uniformRq

omit [NeZero q] [Fact (1 < q)] in
lemma red_eq_ofIntCoeffs (x : Rz N) : red q x = ofIntCoeffs (coeff x) := by
  conv_lhs => rw [← ofCoeffs_coeff x]
  rw [red_ofCoeffs]; rfl

omit [NeZero q] [Fact (1 < q)] in
/-- **Theorem.** DSPR is the decisional NTRU problem of [BIPPS22, Definition 2] for the
distributions of `f = 2f' + 1` and of `2g`. -/
theorem dsprDist_eq_realDist (Df' Dg : PMF (Rz N)) :
    dsprDist (q := q) Df' Dg
      = realDist (Df'.map fun f' => coeff (oddKey f')) (Dg.map fun g => coeff (2 * g)) := by
  simp only [dsprDist, realDist, PMF.map, bind_bind, Function.comp_apply, pure_bind, dsprKey,
    ntruKey, red_eq_ofIntCoeffs]

omit [Fact (1 < q)] in
theorem dsprAdvantage_eq (Df' Dg : PMF (Rz N)) (D : Rq q N → PMF Bool) :
    dsprAdvantage Df' Dg D
      = advantage (Df'.map fun f' => coeff (oddKey f')) (Dg.map fun g => coeff (2 * g)) D := by
  rw [dsprAdvantage, advantage, dsprDist_eq_realDist]

end FheSchemes.NTRU
