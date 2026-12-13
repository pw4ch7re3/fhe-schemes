import FheSchemes.Schemes.TFHE.Canonical

/-!
# The test vector  ([CGGI20, Algorithm 9 line 3])

`v := (1 + X + … + X^{N-1}) · X^{N/2} · μ ∈ T_N[X]`.

[CGGI20, proof of Theorem 6.2]: "the constant term of `X^p • v` is either `μ` if `p ∈ ]]N/2, 3N/2]]`,
and `-μ` otherwise". We prove the form used after the blind rotation (`p = -φ̃`):
the constant term of `X^{-m} · v` is `μ` if `⌊(m - N/2)/N⌋` is even and `-μ` otherwise
(`coeff_zero_mono_neg_smul_testVector`); for even `N`, `m` mod `2N` in `[N/2, 3N/2)` gives `μ`.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

variable {N : ℕ} [NeZero N]

/-- **Definition.** The test vector `v = (1 + X + … + X^{N-1}) · X^{N/2} · μ`. -/
noncomputable def testVector (N : ℕ) [NeZero N] (μ : Torus) : TN N :=
  ((∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) * X ^ (N / 2)) • const μ

/-- **Theorem.** The all-`μ` polynomial `(1 + X + … + X^{N-1}) · μ`. -/
theorem sum_X_pow_smul_const_coeff (μ : Torus) (i : Fin N) :
    ((∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) • (const μ : TN N)).coeff i = μ := by
  have : (∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) = ofCoeffs (fun _ : Fin N => (1 : ℤ)) := by
    rw [ofCoeffs, ← Fin.sum_univ_eq_sum_range (fun j => (X : ℤ[X]) ^ j)]
    simp
  rw [this, ofCoeffs_smul_const, one_smul]

theorem aext_of_const {w : TN N} {μ : Torus} (hw : ∀ i, w.coeff i = μ) (m : ℤ) :
    aext w m = if Even (m / N) then μ else -μ := by
  unfold aext; rw [hw]

/-- **Theorem.** The constant term of `X^{-m} · v`. -/
theorem coeff_zero_mono_neg_smul_testVector (μ : Torus) (m : ℤ) :
    (mono N (-m) • testVector N μ).coeff 0 = if Even ((m - (N / 2 : ℕ)) / N) then μ else -μ := by
  set w : TN N := (∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) • const μ
  have hv : testVector N μ = (X ^ (N / 2) : ℤ[X]) • w := by
    rw [testVector, mul_comm, mul_smul]
  have hvc : ∀ i : Fin N, (testVector N μ).coeff i = aext w ((i : ℤ) - (N / 2 : ℕ)) := by
    intro i; rw [hv, X_pow_smul_coeff]
  rw [mono_smul_coeff, aext_of_forall hvc,
    aext_of_const (sum_X_pow_smul_const_coeff μ)]
  simp

end TFHE

end FheSchemes
