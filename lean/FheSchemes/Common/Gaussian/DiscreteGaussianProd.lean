/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.DiscreteGaussian
import FheSchemes.Common.Probability.StatDist

/-!
# `D_{ℤ^{2n},σ} = D_{ℤ^n,σ} × D_{ℤ^n,σ}`

[SS11, proof of Theorem 3.2] samples `f_1, f_2 ← D_{ℤ^n,σ}` independently and treats
`(f_1, f_2)` as a sample of `D_{ℤ^{2n},σ}`. Here `ℤ^{2n} ≅ ℤ^n × ℤ^n` by blocks
(`pairEquiv`, `x ↦ (x_{(0,·)}, x_{(1,·)})` along `Fin (2n) ≅ Fin 2 × Fin n`), and
`ρ_σ(x) = ρ_σ(x_0)·ρ_σ(x_1)`, `ρ_σ(ℤ^{2n}) = ρ_σ(ℤ^n)²` give `dgauss_pair`.
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real PMF

variable {n : ℕ}

/-- **Definition.** `ℤ^{2n} ≅ ℤ^n × ℤ^n`, `x ↦ ((x_{(0,j)})_j, (x_{(1,j)})_j)`. -/
def pairEquiv (n : ℕ) : (Fin (2 * n) → ℤ) ≃ (Fin n → ℤ) × (Fin n → ℤ) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ℤ)).trans
    ((Equiv.curry _ _ _).trans (piFinTwoEquiv fun _ => Fin n → ℤ))

lemma pairEquiv_apply (x : Fin (2 * n) → ℤ) :
    pairEquiv n x = (fun j => x (finProdFinEquiv (0, j)), fun j => x (finProdFinEquiv (1, j))) :=
  rfl

lemma gw_pair (σ : ℝ) (x : Fin (2 * n) → ℤ) :
    gw σ 0 x = gw σ 0 (pairEquiv n x).1 * gw σ 0 (pairEquiv n x).2 := by
  simp only [gw, Pi.zero_apply, sub_zero, rho_eq_prod, pairEquiv_apply]
  rw [← Fin.prod_univ_two (f := fun i => ∏ j : Fin n, rho1 σ ((x (finProdFinEquiv (i, j)) : ℝ))),
    ← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl).symm

lemma gwTotal_pair {σ : ℝ} (hσ : 0 < σ) :
    gwTotal (N := 2 * n) σ 0 = gwTotal (N := n) σ 0 * gwTotal (N := n) σ 0 := by
  have hs := summable_gw (N := n) hσ 0
  have hn : Summable fun x : Fin n → ℤ => ‖gw σ 0 x‖ :=
    hs.congr fun x => (Real.norm_of_nonneg (gw_pos σ 0 x).le).symm
  rw [gwTotal, gwTotal, tsum_mul_tsum_of_summable_norm hn hn,
    ← (pairEquiv n).symm.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [gw_pair, Equiv.apply_symm_apply]

/-- **Lemma.** `(f_1, f_2)` for `f ← D_{ℤ^{2n},σ}` is distributed as two independent samples of
`D_{ℤ^n,σ}`. -/
theorem dgauss_pair {σ : ℝ} (hσ : 0 < σ) (x : Fin (2 * n) → ℤ) :
    dgauss hσ (0 : Fin (2 * n) → ℝ) x
      = dgauss hσ (0 : Fin n → ℝ) (pairEquiv n x).1 *
        dgauss hσ (0 : Fin n → ℝ) (pairEquiv n x).2 := by
  rw [dgauss_apply, dgauss_apply, dgauss_apply, ← ENNReal.ofReal_mul
    (div_nonneg (gw_pos σ 0 _).le (gwTotal_pos hσ 0).le), gw_pair, gwTotal_pair hσ]
  congr 1
  ring

end FheSchemes.Gaussian
