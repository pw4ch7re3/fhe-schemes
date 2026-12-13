import FheSchemes.Schemes.TFHE.Security
import FheSchemes.Common.Probability.SubgaussianSum

/-!
# Average-case noise of TLWE key switching  ([CGGI20, Algorithm 2, Theorem 4.1, average case])

[CGGI20, Theorem 4.1] bounds the key-switching error in two ways: worst case
`‖Err‖∞ ≤ ‖Err(c)‖∞ + n t A_KS + n 2^{-(t+1)}` (`TFHE/KeySwitch`) and average case
`Var(Err) ≤ Var(Err(c)) + n t ϑ_KS + n 2^{-2(t+1)}`. We prove the subgaussian form of the
average case on the discretized torus `ℤ_q` ([CJP21, §3.2]):

* `ksLWE d ksk c = (0, b) − ∑_{i,j} d_{i,j} · ksk_{i,j}` (Algorithm 2 with `f = id`, digits `d`
  of the mask `a` of `c` supplied by the caller).
* `phase_ksLWE` : exact algebra. With `ksk_{i,j} = (A_{i,j}, ⟨A_{i,j}, s⟩ + E_{i,j} + K_i g_j)`,
  `φ_s(out) = φ_K(c) + ∑_i K_i r_i − ∑_{i,j} d_{i,j} E_{i,j}`, `r_i = a_i − ∑_j d_{i,j} g_j` the
  decomposition error.
* `isSubgaussian_ksError` : for i.i.d. `α`-subgaussian key errors `E_{i,j} ← χ` and digits
  `|d_{i,j}| ≤ β`, the law of `∑ d_{i,j} E_{i,j}` is `β α √(n t)`-subgaussian (variance proxy
  `n t β² α²`; CGGI20's `n t ϑ_KS` for binary digits, `β = 1`), with the tail bound
  `prob_ksError_le`.

The digits depend only on the input ciphertext, so for a fixed input the key-switching error
is this weighted sum of independent key errors (keys sampled independently of the input).
-/

namespace FheSchemes

namespace TFHE

open PMF LWE

variable {n nbar t q : ℕ} [NeZero q]

/-- **Algorithm.** [CGGI20, Algorithm 2] (`f = id`) on `ℤ_q`: `(0, b) − ∑ d_{i,j} ksk_{i,j}`. -/
def ksLWE (d : Fin nbar → Fin t → ℤ) (ksk : Fin nbar → Fin t → Ciphertext n q)
    (c : Ciphertext nbar q) : Ciphertext n q :=
  ⟨-∑ i, ∑ j, (d i j : ZMod q) • (ksk i j).a, c.b - ∑ i, ∑ j, (d i j : ZMod q) * (ksk i j).b⟩

/-- **Theorem.** Exact phase of the key-switched sample. -/
theorem phase_ksLWE (s : Secret n q) (K : Fin nbar → ZMod q) (g : Fin t → ZMod q)
    (d : Fin nbar → Fin t → ℤ) (A : Fin nbar → Fin t → Fin n → ZMod q)
    (E : Fin nbar → Fin t → ℤ) (c : Ciphertext nbar q) :
    LWE.phase s (ksLWE d (fun i j => tlweEnc s (K i * g j) (A i j) (E i j)) c) =
      LWE.phase K c + ∑ i, K i * (c.a i - ∑ j, (d i j : ZMod q) * g j) -
        ∑ i, ∑ j, (d i j : ZMod q) * (E i j : ZMod q) := by
  simp only [LWE.phase, ksLWE, tlweEnc, addMsg, LWE.sample, dotProduct, Finset.sum_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x i => ∑ j, (d i j : ZMod q) * A i j x * s x)]
  have e1 : ∀ i, ∑ j, ∑ x, (d i j : ZMod q) * A i j x * s x =
      ∑ j, ∑ x, (d i j : ZMod q) * (A i j x * s x) := fun i => by
    simp only [mul_assoc]
  have e2 : ∀ i j, (d i j : ZMod q) * (K i * g j) = K i * ((d i j : ZMod q) * g j) :=
    fun i j => by ring
  simp only [e2, mul_assoc]
  ring_nf
  have h3 : ∑ x, ∑ x_1, ∑ x_2, (d x x_1 : ZMod q) * A x x_1 x_2 * s x_2 =
      ∑ x, ∑ x_1, ∑ x_2, (d x x_2 : ZMod q) * A x x_2 x_1 * s x_1 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h4 : ∑ i, c.a i * K i = ∑ x, K x * c.a x :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h3, h4]
  ring

/-- Flattening `Fin n̄ × Fin t ≃ Fin (n̄ t)`. -/
def flatDigits (d : Fin nbar → Fin t → ℤ) : Fin (nbar * t) → ℤ :=
  fun x => d (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

theorem sum_flatDigits (d E : Fin nbar → Fin t → ℤ) :
    ∑ x : Fin (nbar * t), flatDigits d x * E (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 =
      ∑ i, ∑ j, d i j * E i j := by
  rw [← Fintype.sum_prod_type', ← (finProdFinEquiv (m := nbar) (n := t)).symm.sum_comp]
  simp [flatDigits]

/-- **Theorem.** [CGGI20, Theorem 4.1] average case, subgaussian form (our statement): for
i.i.d. `α`-subgaussian key errors and digits `|d_{i,j}| ≤ β`, the key-switching error
`∑ d_{i,j} E_{i,j}` is `β α √(n̄ t)`-subgaussian. -/
theorem isSubgaussian_ksError {χ : PMF ℤ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hχ : IsSubgaussian α χ) (d : Fin nbar → Fin t → ℤ) (hd : ∀ i j, |(d i j : ℝ)| ≤ β) :
    IsSubgaussian (β * α * √((nbar * t : ℕ) : ℝ))
      ((iid χ (nbar * t)).bind fun E => PMF.pure
        (∑ i, ∑ j, d i j * E (finProdFinEquiv (i, j)))) := by
  have h := iid_bind_linSum χ (flatDigits d)
  have e : ∀ E : Fin (nbar * t) → ℤ, ∑ i, ∑ j, d i j * E (finProdFinEquiv (i, j)) =
      ∑ x, flatDigits d x * E x := fun E => by
    rw [← sum_flatDigits d (fun i j => E (finProdFinEquiv (i, j)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  simp_rw [e, h]
  exact isSubgaussian_linSumDist_of_le _ hβ hα (fun x => hd _ _) (fun _ => hχ)
    (fun _ => (abs_of_nonneg hα).le)

/-- **Theorem.** Tail bound for the key-switching error:
`Pr[|∑ d E| ≥ x] ≤ 2 exp(-x² / (2 β² α² n̄ t))`. -/
theorem prob_ksError_le {χ : PMF ℤ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : IsSubgaussian α χ) (d : Fin nbar → Fin t → ℤ) (hd : ∀ i j, |(d i j : ℝ)| ≤ β)
    (hm : 0 < nbar * t) {x : ℝ} (hx : 0 ≤ x) :
    prob ((iid χ (nbar * t)).bind fun E => PMF.pure
        (∑ i, ∑ j, d i j * E (finProdFinEquiv (i, j)))) {z | x ≤ |(z : ℝ)|} ≤
      2 * Real.exp (-(x ^ 2 / (2 * (β * α * √((nbar * t : ℕ) : ℝ)) ^ 2))) :=
  prob_le_abs_le (isSubgaussian_ksError hα.le hβ.le hχ d hd)
    (by have : (0 : ℝ) < ((nbar * t : ℕ) : ℝ) := by exact_mod_cast hm
        positivity) hx

end TFHE

end FheSchemes
