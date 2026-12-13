/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.AmortNTRU.Bootstrap

/-!
# Lin–Wu amortized NTRU bootstrapping: why [LW26, Algorithms 1–2] need the correction

Two concrete failures of [LW26, Algorithms 1–2] as written (`N = 4`):

1. `encS_autKS_counterexample`. The accumulators are `ACC.EncS(u) = h f_Q⁻¹ + Δu`, so
   `f_Q·c = h + f_Q Δu` (`IsNtru f_Q c (f_Q·Δu) E`). By `isNtru_autKS` (which is the computation
   of [LW26, Appendix D]), automorphism key switching yields `f_Q·c' = σ(f_Q Δu) + e'`, while an
   `EncS` encryption of `σ(u)` needs `f_Q·c' = f_Q Δσ(u) + e'`. The two differ by
   `(σ(f_Q) − f_Q)Δσ(u)`. For `Q = 64`, `f_Q = 1 + 4f'` with `f' = X` ([LW26, §3.3]
   `ACC.KeyGen`), `u = 1` and `Δ = ⌊Q/8⌉ = 8` (the scale of [LW26, Algorithm 2]), the
   difference is `32X + 32X³`: two coefficients off by `Q/2`, which no noise bound below `Q/4`
   absorbs. [LW26, Appendix D] assumes the base form `c̃ s̃ = g̃ + Δũ` instead.
2. `testVec_autNeg_counterexample`. Even on the base form, the automorphism maps
   `tv·X^u` to `σ(tv)·X^{−u}`, but `σ(tv) ≠ tv`: for `N = 4`, `tv = X²(1+X+X²+X³)
   = (−1, −1, 1, 1)` and `σ(tv) = (−1, −1, −1, 1)`. At `u = 2` the wrapped entry should hold
   `tv·X^{−2}`, whose constant coefficient is `+1`, but holds `σ(tv)·X^{−2}`, whose constant
   coefficient is `−1`; the extracted bit flips.

`AmortNTRU.Bootstrap` avoids both by keeping the base form and applying `tv` after the loop.
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu

/-- `f_Q·Δ = 8(1 + 4X)` in `ℤ_64[X]/(X⁴+1)`. -/
noncomputable def fQΔ : Rq 64 4 := ofCoeffs ![8, 32, 0, 0]

lemma fQΔ_eq : fQΔ = red 64 (ofCoeffs ![1, 4, 0, 0]) * red 64 8 := by
  rw [red_ofCoeffs, map_ofNat, fQΔ, mul_comm, show (8 : Rq 64 4) = AdjoinRoot.of _ 8 from
    (map_ofNat _ 8).symm, ← ofCoeffs_smul]
  congr 1; funext k; fin_cases k <;> simp; decide

/-- **Counterexample** ([LW26, §4.2, Appendix D] on `ACC.EncS` input). After automorphism key
switching, the message part is `σ(f_Q Δ)`; the paper's claim is `f_Q Δ σ(1) = f_Q Δ`. They differ
by `32X + 32X³ = (Q/2)(X + X³)`. -/
theorem encS_autKS_counterexample : autNeg fQΔ - fQΔ = ofCoeffs ![0, 32, 0, 32] := by
  rw [fQΔ, autNeg_ofCoeffs, ← ofCoeffs_sub]
  congr 1; funext k; fin_cases k <;> decide

lemma testVec_four : testVec 4 = ofCoeffs ![-1, -1, 1, 1] := by
  rw [testVec, ones, mono, root_pow_mul_ofCoeffs]
  congr 1; funext k; fin_cases k <;> decide

lemma autNeg_testVec_four : autNeg (testVec 4) = ofCoeffs ![-1, -1, -1, 1] := by
  rw [testVec_four, autNeg_ofCoeffs]
  congr 1; funext k; fin_cases k <;> decide

/-- **Counterexample** ([LW26, Algorithm 1, line 3] with the test vector of [LW26, Algorithm 2,
line 2]). For `N = 4` and exponent `u = 2`: the constant coefficient of `tv·X^{−u}` is `+1`, that
of `σ(tv·X^u) = σ(tv)·X^{−u}` is `−1`; in particular `σ(tv) ≠ tv`. -/
theorem testVec_autNeg_counterexample :
    coeff (mono 4 ((-2 : ZMod 8)).val * testVec 4) 0 = 1 ∧
      coeff (autNeg (mono 4 (2 : ZMod 8).val * testVec 4)) 0 = -1 ∧
      autNeg (testVec 4) ≠ testVec 4 := by
  have h6 : ((-2 : ZMod 8)).val = 6 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h6, coeff_mono_mul, testVec_four, coeff_ofCoeffs]; decide
  · rw [map_mul, show (2 : ZMod 8) = (2 : ZMod (2 * 4)) from rfl, autNeg_mono, coeff_mono_mul,
      autNeg_testVec_four, coeff_ofCoeffs]
    decide
  · intro h
    rw [autNeg_testVec_four, testVec_four] at h
    have := congrArg (fun x => coeff x 2) h
    simp only [coeff_ofCoeffs] at this
    exact absurd this (by decide)

end FheSchemes.NTRU.AmortNTRU
