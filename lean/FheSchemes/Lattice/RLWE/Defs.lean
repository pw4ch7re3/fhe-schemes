/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRing

/-!
# RLWE: samples, ciphertexts and the phase

Ring-LWE over `R_q = ℤ_q[X]/(X^N+1)`: for a secret `s ∈ R_q`, a sample is `(a, a·s + e)`
with `a` uniform in `R_q` and `e` a small error polynomial. This is the simplified,
power-of-two cyclotomic form used by [BGV12, Definition 4] and [FV12, Definition 1].

*Assumption / deviation.* The original definition [LPR10, Definition 3.1] takes
`s ∈ R_q^∨` (the dual ideal) and outputs `(a, (a·s)/q + e mod R^∨)` in `R_q × K_ℝ/R^∨`.
For `X^N + 1` with `N` a power of two, `R^∨ = N⁻¹·R`, and scaling gives the form above;
we formalize only the simplified form, as the FHE papers do.

Modelling choices are the same as for LWE (`FheSchemes.Lattice.LWE.Defs`): coins are
explicit arguments, errors are given by integer coefficient vectors `e : Fin N → ℤ`, and the
phase is `b - a·s`.

-/

namespace FheSchemes.RLWE

open NegacyclicRing

/-- **Definition.** An RLWE secret `s ∈ R_q`. -/
abbrev Secret (q N : ℕ) := Rq q N

/-- **Definition.** An RLWE ciphertext `(a, b) ∈ R_q²`. -/
@[ext] structure Ciphertext (q N : ℕ) where
  /-- the mask `a ∈ R_q` -/
  a : Rq q N
  /-- the body `b ∈ R_q` -/
  b : Rq q N

variable {q N : ℕ} [NeZero N]

/-- **Definition.** The element of `R_q` whose coefficients are the integers `e_i mod q`. -/
noncomputable def ofIntCoeffs (e : Fin N → ℤ) : Rq q N := ofCoeffs fun i => (e i : ZMod q)

/-- **Definition** (RLWE sample, [BGV12, Definition 4], [FV12, Definition 1]). `(a, a·s + e)`. -/
noncomputable def sample (s : Secret q N) (a : Rq q N) (e : Fin N → ℤ) : Ciphertext q N :=
  ⟨a, a * s + ofIntCoeffs e⟩

/-- **Definition** (phase). `φ_s(a, b) = b - a·s ∈ R_q`. -/
noncomputable def phase (s : Secret q N) (c : Ciphertext q N) : Rq q N := c.b - c.a * s

omit [NeZero N] in
@[simp] lemma phase_sample (s : Secret q N) (a : Rq q N) (e : Fin N → ℤ) :
    phase s (sample s a e) = ofIntCoeffs e := by
  simp [phase, sample]

end FheSchemes.RLWE
