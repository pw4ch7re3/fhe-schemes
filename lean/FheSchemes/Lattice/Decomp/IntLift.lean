/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Decomp.Correctness
import FheSchemes.Common.NegacyclicIntPoly

/-!
# Digit polynomials as elements of `R = ℤ[X]/(X^N+1)`

The digits `u_j` of `BitDecomp` ([BGV12, §3.2], `Decomp.digits`) have coefficients in
`[0, B)`; for noise analysis over `R` (NTRU-based schemes, [LTV12, §3.3.2],
[LN14, §2.4] `WordDecomp`) we use their integer lifts `digitsZ B ℓ x j ∈ R`, which reduce to
`digits B ℓ x j` modulo `q` and have coefficients at most `B - 1`.
-/

namespace FheSchemes.Decomp

open NegacyclicRing

variable {Q N : ℕ} [NeZero N]

/-- **Definition.** The `j`-th base-`B` digit polynomial of `x ∈ R_q`, as an element of `R`. -/
noncomputable def digitsZ (B ℓ : ℕ) (x : Rq Q N) (j : Fin ℓ) : Rz N :=
  ofCoeffs fun i => ((digitNat B (coeff x i).val j : ℕ) : ℤ)

lemma red_digitsZ (B ℓ : ℕ) (x : Rq Q N) (j : Fin ℓ) :
    red Q (digitsZ B ℓ x j) = digits B ℓ x j := by
  rw [digitsZ, red_ofCoeffs, digits]
  push_cast; rfl

lemma abs_coeff_digitsZ_le {B : ℕ} (hB : 0 < B) (ℓ : ℕ) (x : Rq Q N) (j : Fin ℓ) (i : Fin N) :
    |coeff (digitsZ B ℓ x j) i| ≤ (B : ℤ) - 1 := by
  rw [digitsZ, coeff_ofCoeffs, abs_le]
  have := digitNat_lt hB (coeff x i).val j
  constructor <;> omega

end FheSchemes.Decomp
