/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LPR.Correctness
import FheSchemes.Common.Probability.Event
import FheSchemes.Common.Probability.Subgaussian

/-!
# Decryption failure probability of `LPR.ES` for `B`-bounded errors

[BGV12, Definition 3]: a distribution `χ` over `R` is `B`-bounded if
`Pr_{e←χ}[‖e‖∞ > B]` is negligible. [FV12, §3.2] samples five elements `s, e, u, e₁, e₂ ← χ`
in `LPR.ES`. We make the negligible quantity explicit: if `‖x‖∞ > B` with probability at
most `δ` for `x ← χ`, then by the union bound all five samples are `B`-bounded except with
probability `5δ`, and then decryption is correct by `LPR.decrypt_encrypt` ([FV12, Lemma 1]
with our corrected condition). The element `a` may have any distribution (it is uniform in
`R_q` in [FV12, §3.2]).
-/

namespace FheSchemes.LPR

open PMF NegacyclicRing

variable {q N t : ℕ} [NeZero N]

/-- **Definition** (the correctness experiment). Draw the key and encryption coins, encrypt
`m`, and decrypt. -/
noncomputable def decExp (t : ℕ) (χ : PMF (Fin N → ℤ)) (AD : PMF (Rq q N))
    (m : Fin N → ZMod t) : PMF (Fin N → ZMod t) :=
  χ.bind fun s => AD.bind fun a => χ.bind fun e => χ.bind fun u => χ.bind fun e₁ =>
    χ.bind fun e₂ =>
      PMF.pure (decrypt t (secretKeyGen s) (encrypt t (publicKeyGen (secretKeyGen s) a e) m u e₁ e₂))

/-- **Definition.** The event `‖x‖∞ > B`. -/
def unbounded (B : ℤ) : Set (Fin N → ℤ) := {x | ¬ ∀ i, |x i| ≤ B}

/-- **Theorem** (decryption failure of `LPR.ES`). If `χ` is `(B, δ)`-bounded and
`2(t·(2NB² + B) + r_t(q)·⌊t/2⌋) < q`, decryption errs with probability at most `5δ`. -/
theorem prob_decrypt_ne_le [Fact (1 < q)] [NeZero q] [NeZero t] (χ : PMF (Fin N → ℤ))
    (AD : PMF (Rq q N)) (m : Fin N → ZMod t) {B : ℤ} {δ : ℝ}
    (hχ : prob χ (unbounded B) ≤ δ)
    (hq : 2 * ((t : ℤ) * (2 * N * B ^ 2 + B) + scaleRem q t * (t / 2 : ℕ)) < q) :
    prob (decExp t χ AD m) {x | x ≠ m} ≤ 5 * δ := by
  have hδ : 0 ≤ δ := (prob_nonneg _ _).trans hχ
  have good : ∀ x, x ∉ unbounded (N := N) B → ∀ i, |x i| ≤ B := by
    intro x hx; simpa [unbounded] using hx
  unfold decExp
  refine (prob_bind_le_add χ _ _ (unbounded B) (δ := 4 * δ) (by linarith)
    fun s hs => ?_).trans (by linarith)
  refine prob_bind_le _ _ _ (by linarith) fun a => ?_
  refine (prob_bind_le_add χ _ _ (unbounded B) (δ := 3 * δ) (by linarith)
    fun e he => ?_).trans (by linarith)
  refine (prob_bind_le_add χ _ _ (unbounded B) (δ := 2 * δ) (by linarith)
    fun u hu => ?_).trans (by linarith)
  refine (prob_bind_le_add χ _ _ (unbounded B) (δ := δ) hδ
    fun e₁ he₁ => ?_).trans (by linarith)
  refine (prob_bind_le_add χ _ _ (unbounded B) (δ := 0) le_rfl
    fun e₂ he₂ => ?_).trans (by linarith)
  refine (prob_pure_of_not_mem ?_).le
  simp only [Set.mem_ofPred_eq, not_not]
  exact decrypt_encrypt (good s hs) (good e he) (good u hu) (good e₁ he₁) (good e₂ he₂) hq a m

/-- **Theorem** (decryption failure for subgaussian errors). If every coefficient of `x ← χ`
is `α`-subgaussian ([BIPPS22, Definition 1]), decryption errs with probability at most
`10N·exp(-(B+1)²/(2α²))` (five samples, `N` coefficients each, two tails). -/
theorem prob_decrypt_ne_le_of_subgaussian [Fact (1 < q)] [NeZero q] [NeZero t]
    (χ : PMF (Fin N → ℤ)) (AD : PMF (Rq q N)) (m : Fin N → ZMod t) {B : ℤ} (hB : 0 ≤ B)
    {α : ℝ} (hα : 0 < α) (hχ : ∀ i, IsSubgaussian α (χ.map fun x => x i))
    (hq : 2 * ((t : ℤ) * (2 * N * B ^ 2 + B) + scaleRem q t * (t / 2 : ℕ)) < q) :
    prob (decExp t χ AD m) {x | x ≠ m}
      ≤ 10 * N * Real.exp (-(((B : ℝ) + 1) ^ 2 / (2 * α ^ 2))) := by
  have h := prob_decrypt_ne_le χ AD m (prob_unbounded_le hχ hα hB) hq
  linarith

end FheSchemes.LPR
