/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.SubgaussianScaled
import FheSchemes.Schemes.TFHE.Noise.Variants
import FheSchemes.Schemes.TFHE.Noise.KeySwitch
import FheSchemes.Schemes.TFHE.Variants.FINALDec

/-!
# FINAL bootstrapping noise, average case ([BIPPS22, §5.1, Heuristic (3), Theorem 1])

[BIPPS22, §5.1] adds the variances of the steps of Algorithm 2:

* lines 3–5, `n` external products with the CMux keys: `n N ℓ γ² Var(err(cMux))`, plus the
  `4‖M‖₂² ς²` of [BIPPS22, Lemma 5] (`isSubgaussian_finalRotateError`, start `α₀`);
* line 7, modulus switching `Q → q`: the factor `(q/Q)²` and the rounding term
  `1 + 16 N ς²` ([BIPPS22, Lemma 6]);
* line 8, key switching: `N L γ² Var(err(ksk))` (`isSubgaussian_ksError`).

The Heuristic then asserts, "under the central limit heuristic", that the output error is
at most `6·√(sum)` with overwhelming probability (Eq. (3)). We prove the subgaussian version
with no heuristic: the blind-rotation error `X` and the key-switching error `Y` are
independent subgaussian integers, modulus switching maps `X` to `(q/Q)·X` up to a bounded
rounding term `B`, and the real-scaled sum is subgaussian with the summed parameters
(`prob_near_scaledSum_le`).

* `prob_finalOutError_le` : `Pr[|err(ct')| ≥ B + c] ≤ 2 exp(−c²/(2σ²))` with
  `σ² = (q/Q)²(α₀² + 8 n ℓ N β² α²) + n̄ L β'² α'²`, the subgaussian counterpart of the
  radicand of Eq. (3). For `c = 6σ` the failure probability is `2e^{−18}`.
* `prob_final_refresh_fail_le` : [BIPPS22, Theorem 1] ("the output of Algorithm 2 can be
  correctly decrypted except with negligible probability"), in the form used by its proof:
  for two refreshed ciphertexts whose errors each follow the output law, the condition
  `16|G_i| + 20 < q` of `dec_nand_of_refreshed` fails with probability at most
  `4 exp(−c²/(2σ²))`, where `B + c = (q − 20)/16`. No independence between the two inputs is
  needed (union bound).

Differences from the paper.

* The paper uses variances and the central limit heuristic; we use subgaussian parameters,
  which bound the tail rigorously. Var and the subgaussian parameter agree for Gaussians.
* The CMux term has `8 n ℓ N β² α²` instead of the paper's `4 n N ℓ γ² Var(bsk)`, because the
  digits of `X^{±c} − 1` are bounded coefficientwise (see `Noise/Variants`).
* The rounding term of the modulus switch is a worst-case bound `B` (as in
  `FINALBootstrap.isMntru_finalBootstrap`), not a variance.
-/

namespace FheSchemes

namespace TFHE

open PMF

variable {N : ℕ} [NeZero N]

/-- **Theorem** ([BIPPS22, §5.1, Heuristic (3)], subgaussian form, our statement). The
blind-rotation error `X` (lines 3–5) and the key-switching error `Y` (line 8) are drawn
independently; the output error `g(X, Y)` is within `B` of `(q/Q)·X + Y` (line 7 rounds).
Then `Pr[|err(ct')| ≥ B + c] ≤ 2 exp(−c²/(2σ²))` with
`σ² = (q/Q)²(α₀² + 8 n ℓ N β² α²) + n̄ L β'² α'²`. -/
theorem prob_finalOutError_le {S : Type*} (ℓ : ℕ) {χ χ' : PMF ℤ} {α β α₀ α' β' : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u : ℕ → S → Fin (2 * ℓ) → Fin N → ℤ) (hu : ∀ i s r j, |(u i s r j : ℝ)| ≤ 2 * β)
    (next : ℕ → S → (Fin (2 * ℓ * N) → ℤ) → S) (k : Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n : ℕ)
    {nbar L : ℕ} (d : Fin nbar → Fin L → ℤ) (hd : ∀ i j, |(d i j : ℝ)| ≤ β')
    (a : ℝ) (hσ : 0 < a ^ 2 * (α₀ ^ 2 + 8 * n * ℓ * N * β ^ 2 * α ^ 2)
      + nbar * L * β' ^ 2 * α' ^ 2)
    (g : ℤ → ℤ → ℤ) {B : ℝ} (hg : ∀ x y, |(g x y : ℝ) - (a * x + y)| ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    prob (((procDist P (fun i => brKernel χ (u i) (next i) k) n).map Prod.snd).bind fun x =>
        ((iid χ' (nbar * L)).bind fun E => PMF.pure
          (∑ i, ∑ j, d i j * E (finProdFinEquiv (i, j)))).bind fun y => PMF.pure (g x y))
        {z | B + c ≤ |(z : ℝ)|}
      ≤ 2 * Real.exp (-(c ^ 2 / (2 * (a ^ 2 * (α₀ ^ 2 + 8 * n * ℓ * N * β ^ 2 * α ^ 2)
        + nbar * L * β' ^ 2 * α' ^ 2)))) := by
  have hX := isSubgaussian_finalRotateError ℓ hα hβ hχ u hu next k hP n
  have hY := isSubgaussian_ksError (nbar := nbar) (t := L) hα' hβ' hχ' d hd
  have e : a ^ 2 * √(α₀ ^ 2 + 8 * n * ℓ * N * β ^ 2 * α ^ 2) ^ 2
      + (β' * α' * √((nbar * L : ℕ) : ℝ)) ^ 2
      = a ^ 2 * (α₀ ^ 2 + 8 * n * ℓ * N * β ^ 2 * α ^ 2) + nbar * L * β' ^ 2 * α' ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have h := prob_near_scaledSum_le hX hY a (by rw [e]; exact hσ) g hg hc
  rwa [e] at h

/-- **Theorem** ([BIPPS22, Theorem 1], average case, our statement). Let the errors
`(G₀, G₁)` of two refreshed ciphertexts have any joint law `J` whose marginals both satisfy
`Pr[|G| ≥ (q − 20)/16] ≤ δ` (e.g. `δ = 2 exp(−c²/(2σ²))` from `prob_finalOutError_le` with
`B + c = (q − 20)/16`). Then the hypothesis `16|G₀| + 20 < q ∧ 16|G₁| + 20 < q` of
`dec_nand_of_refreshed`, under which the NAND of the two ciphertexts decrypts correctly,
fails with probability at most `2δ`. -/
theorem prob_final_refresh_fail_le {q : ℕ} (J : PMF (ℤ × ℤ)) {δ : ℝ}
    (h₀ : prob (J.map Prod.fst) {z | ((q : ℝ) - 20) / 16 ≤ |(z : ℝ)|} ≤ δ)
    (h₁ : prob (J.map Prod.snd) {z | ((q : ℝ) - 20) / 16 ≤ |(z : ℝ)|} ≤ δ) :
    prob J {z | ¬ (16 * |z.1| + 20 < (q : ℤ) ∧ 16 * |z.2| + 20 < (q : ℤ))} ≤ 2 * δ := by
  rw [prob_map] at h₀ h₁
  have hsub : {z : ℤ × ℤ | ¬ (16 * |z.1| + 20 < (q : ℤ) ∧ 16 * |z.2| + 20 < (q : ℤ))}
      ⊆ Prod.fst ⁻¹' {z : ℤ | ((q : ℝ) - 20) / 16 ≤ |(z : ℝ)|}
        ∪ Prod.snd ⁻¹' {z : ℤ | ((q : ℝ) - 20) / 16 ≤ |(z : ℝ)|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hz
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    rcases hz with h | h
    · left
      have : ((q : ℤ) : ℝ) ≤ ((16 * |z.1| + 20 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      rw [div_le_iff₀ (by norm_num)]; linarith
    · right
      have : ((q : ℤ) : ℝ) ≤ ((16 * |z.2| + 20 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      rw [div_le_iff₀ (by norm_num)]; linarith
  refine (prob_mono J hsub).trans ((prob_union_le J _ _).trans ?_)
  linarith

end TFHE

end FheSchemes
