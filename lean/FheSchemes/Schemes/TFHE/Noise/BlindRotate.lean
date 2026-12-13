import FheSchemes.Schemes.TFHE.Noise.KeySwitch
import FheSchemes.Common.NegacyclicMulCoeff
import FheSchemes.Common.Probability.SubgaussianProcess

/-!
# Average-case noise of the external product and of blind rotation
([CGGI20, Theorem 3.13 average case, Theorem 4.3 / Algorithm 4], subgaussian form)

[CGGI20, Theorem 3.13] (average case): `Var(Err(A ⊡ b)) ≤ (k+1)ℓNβ² Var(Err(A)) + (1+kN)ε² +
‖μ_A‖₂² Var(Err(b))`. The first term is the random part: `∑_r dec_r · Err(A_r)`, the digits
`dec_r ∈ ℤ_N[X]` (`‖dec_r‖∞ ≤ β`) of the accumulator times the independent errors of the
`(k+1)ℓ` rows of the TGSW sample. We work with integer error coefficients (the torus
discretized to `ℤ_q`, [CJP21, §3.2]):

* `extProdError u E k = (∑_r u_r · E_r)_k` (product in `ℤ[X]/(X^N+1)`).
* `isSubgaussian_extProdError` : for i.i.d. `α`-subgaussian coefficients of the `R = (k+1)ℓ`
  row errors and `‖u_r‖∞ ≤ β`, every coefficient is `β α √(R N)`-subgaussian (variance proxy
  `R N β² α²`, CGGI20's `(k+1)ℓNβ² ϑ`).
* `brKernel`, `isSubgaussian_blindRotateError` : blind rotation as a process. Step `i` uses
  `BK_i` only, so its row errors are fresh; the digits may depend on everything before. After
  `n` steps the random error of a fixed coefficient is `√(α₀² + n R N β² α²)`-subgaussian
  ([CGGI20, Theorem 4.3], average case, our statement), and `prob_blindRotateError_le` gives
  the failure probability `Pr[|err| ≥ x] ≤ 2 exp(−x² / (2(α₀² + n R N β² α²)))`.

The deterministic part (gadget rounding, `(1 + kN) ε` per step) is bounded as in the
worst-case theorems (`IsSample.blindRotate`) and adds to this.
-/

namespace FheSchemes

namespace TFHE

open PMF

variable {N : ℕ} [NeZero N] {R : ℕ}

/-- **Definition.** Coefficient `k` of `∑_r u_r · E_r` in `ℤ[X]/(X^N+1)`, the row errors read
from `E : Fin (R N) → ℤ`. -/
def extProdError (u : Fin R → Fin N → ℤ) (E : Fin (R * N) → ℤ) (k : Fin N) : ℤ :=
  ∑ r, negConv (u r) (fun j => E (finProdFinEquiv (r, j))) k

theorem extProdError_eq (u : Fin R → Fin N → ℤ) (E : Fin (R * N) → ℤ) (k : Fin N) :
    extProdError u E k = ∑ r, ∑ j, (negSign k (k - j) * u r (k - j)) * E (finProdFinEquiv (r, j)) := by
  unfold extProdError
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [negConv_apply_eq_sum_reindex]
  simp

/-- **Theorem.** [CGGI20, Theorem 3.13] average case, random part (subgaussian form, our
statement): every coefficient of `∑_r u_r Err(A_r)` is `β α √(R N)`-subgaussian. -/
theorem isSubgaussian_extProdError {χ : PMF ℤ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hχ : IsSubgaussian α χ) (u : Fin R → Fin N → ℤ) (hu : ∀ r j, |(u r j : ℝ)| ≤ β)
    (k : Fin N) :
    IsSubgaussian (β * α * √((R * N : ℕ) : ℝ))
      ((iid χ (R * N)).bind fun E => PMF.pure (extProdError u E k)) := by
  simp_rw [extProdError_eq]
  refine isSubgaussian_ksError hα hβ hχ (fun r j => negSign k (k - j) * u r (k - j)) ?_
  intro r j
  push_cast
  rw [abs_mul]
  have := abs_negSign k (k - j)
  rw [show |((negSign k (k - j) : ℤ) : ℝ)| = 1 by exact_mod_cast this, one_mul]
  exact hu r (k - j)

/-- **Definition.** One blind-rotation step as a kernel on (state, error): draw the fresh row
errors `E` of `BK_i`, move to `next s E`, add coefficient `k` of `∑_r u(s)_r E_r`. -/
noncomputable def brKernel {S : Type*} (χ : PMF ℤ) (u : S → Fin R → Fin N → ℤ)
    (next : S → (Fin (R * N) → ℤ) → S) (k : Fin N) (s : S) : PMF (S × ℤ) :=
  (iid χ (R * N)).bind fun E => PMF.pure (next s E, extProdError (u s) E k)

theorem brKernel_map_snd {S : Type*} (χ : PMF ℤ) (u : S → Fin R → Fin N → ℤ)
    (next : S → (Fin (R * N) → ℤ) → S) (k : Fin N) (s : S) :
    (brKernel χ u next k s).map Prod.snd =
      (iid χ (R * N)).bind fun E => PMF.pure (extProdError (u s) E k) := by
  simp [brKernel, PMF.map_bind, PMF.pure_map]

/-- **Theorem.** [CGGI20, Theorem 4.3] average case, random part (subgaussian form, our
statement): after `n` steps with conditionally fresh `α`-subgaussian key errors and digits
`≤ β`, starting from an `α₀`-subgaussian error, the error of coefficient `k` is
`√(α₀² + n R N β² α²)`-subgaussian. -/
theorem isSubgaussian_blindRotateError {S : Type*} {χ : PMF ℤ} {α β α₀ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hχ : IsSubgaussian α χ) (u : ℕ → S → Fin R → Fin N → ℤ)
    (hu : ∀ i s r j, |(u i s r j : ℝ)| ≤ β) (next : ℕ → S → (Fin (R * N) → ℤ) → S) (k : Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n : ℕ) :
    IsSubgaussian (√(α₀ ^ 2 + n * (R * N * β ^ 2 * α ^ 2)))
      ((procDist P (fun i => brKernel χ (u i) (next i) k) n).map Prod.snd) := by
  have h := isSubgaussian_procDist (β := β * α * √((R * N : ℕ) : ℝ)) hP
    (fun (i : ℕ) (s : S) => by
      rw [brKernel_map_snd χ (u i) (next i) k s]
      exact isSubgaussian_extProdError hα hβ hχ (u i s) (hu i s) k) n
  convert h using 3
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast; ring

/-- **Theorem.** Failure probability of blind rotation (our statement):
`Pr[|err_k| ≥ x] ≤ 2 exp(−x² / (2(α₀² + n R N β² α²)))`. -/
theorem prob_blindRotateError_le {S : Type*} {χ : PMF ℤ} {α β α₀ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hχ : IsSubgaussian α χ) (u : ℕ → S → Fin R → Fin N → ℤ)
    (hu : ∀ i s r j, |(u i s r j : ℝ)| ≤ β) (next : ℕ → S → (Fin (R * N) → ℤ) → S) (k : Fin N)
    {P : PMF (S × ℤ)} (hα₀ : 0 < α₀) (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    prob ((procDist P (fun i => brKernel χ (u i) (next i) k) n).map Prod.snd)
        {z | x ≤ |(z : ℝ)|} ≤
      2 * Real.exp (-(x ^ 2 / (2 * (α₀ ^ 2 + n * (R * N * β ^ 2 * α ^ 2))))) := by
  have hpos : 0 < α₀ ^ 2 + n * (R * N * β ^ 2 * α ^ 2) := by positivity
  have h := prob_le_abs_le (isSubgaussian_blindRotateError hα hβ hχ u hu next k hP n)
    (Real.sqrt_pos.mpr hpos) hx
  rwa [Real.sq_sqrt hpos.le] at h

end TFHE

end FheSchemes
