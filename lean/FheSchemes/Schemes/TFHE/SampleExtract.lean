import FheSchemes.Schemes.TFHE.Canonical

/-!
# Sample extraction  ([CGGI20, §4.2])

"Given a TRLWE sample `c = (a, b) ∈ TRLWE_K(μ)` and a position `p ∈ [0, N-1]`, we call
`SampleExtract_p(c)` the TLWE sample `(a, b)` where `b = b_p` and `a_{N(i-1)+j+1}` is the
`(p - j)`-th coefficient of `a_i` (using the `N`-antiperiodic indexes)."  The extracted sample
is a TLWE sample of the `p`-th coefficient `μ_p` under the TLWE interpretation of the key, with
at most the same error amplitude (`IsSample.sampleExtract`).
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- **Algorithm.** `SampleExtract_p` ([CGGI20, §4.2]); index `N i + j` (0-based) of the mask holds
`aext (a_i) (p - j)`. -/
noncomputable def sampleExtract (pos : Fin N) (c : Fin (k + 1) → TN N) :
    Fin (k * N + 1) → Torus :=
  Fin.snoc (fun x : Fin (k * N) =>
      aext (c (finProdFinEquiv.symm x).1.castSucc) ((pos : ℤ) - (finProdFinEquiv.symm x).2))
    ((c (Fin.last k)).coeff pos)

/-- **Theorem.** The phase of the extracted sample is the `p`-th coefficient of the phase. -/
theorem phase_sampleExtract (K : Fin (k * N) → ℤ) (pos : Fin N) (c : Fin (k + 1) → TN N) :
    phase K (sampleExtract pos c) = (phase (trlweKey K) c).coeff pos := by
  rw [phase_apply, phase_apply, sub_coeff, sum_coeff]
  simp only [sampleExtract, Fin.snoc_last, Fin.snoc_castSucc, trlweKey, ofCoeffs_smul_coeff]
  congr 1
  rw [← (finProdFinEquiv (m := k) (n := N)).sum_comp, Fintype.sum_prod_type]
  simp

/-- **Theorem.** [CGGI20, §4.2]: `SampleExtract_p(c)` encodes the `p`-th coefficient of the message of `c`
with at most the same error amplitude. -/
theorem IsSample.sampleExtract {K : Fin (k * N) → ℤ} {c : Fin (k + 1) → TN N} {μ : TN N}
    {η : ℝ} (h : IsSample (trlweKey K) c μ η) (pos : Fin N) :
    IsSample K (TFHE.sampleExtract pos c) (μ.coeff pos) η := by
  unfold IsSample at *
  rw [phase_sampleExtract, ← sub_coeff]
  exact (norm_coeff_le _ _).trans h

end TFHE

end FheSchemes
