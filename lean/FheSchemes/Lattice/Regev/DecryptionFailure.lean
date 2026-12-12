/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Regev.Correctness
import FheSchemes.Common.Probability.Event

/-!
# Decryption failure probability of Regev's cryptosystem ([Reg05, Lemma 5.1])

**[Reg05, Lemma 5.1].** Assume that for every `k ≤ m`, a sum `e` of `k` independent samples
of `χ` satisfies `Pr[|e| < ⌊p/2⌋/2] > 1 - δ`. Then decryption errs with probability at
most `δ`.

We state the hypothesis for the error vector `e = (e_1, …, e_m)` directly: for every subset
`T ⊆ [m]`, `Pr_e[2·|Σ_{i∈T} e_i| < ⌊p/2⌋] ≥ 1 - δ`. For `e ← χ^m` this is the paper's
hypothesis, since `Σ_{i∈T} e_i` is distributed as `χ^{⋆|T|}`. The secret, the vectors `a_i`
and the subset `S` may have any distribution: the bound holds for each of their values
(the paper's proof, "according to our assumption, `|Σ_{i∈S} e_i|` is less than `⌊p/2⌋/2`
with probability at least `1 - δ`").
-/

namespace FheSchemes.Regev

open PMF LWE

variable {n m q : ℕ}

/-- **Definition** (the correctness experiment of [Reg05, Lemma 5.1]). Draw the coins, encrypt
`bit`, and decrypt. -/
noncomputable def decExp (SK : PMF (Secret n q)) (AD : PMF (Fin m → Fin n → ZMod q))
    (ED : PMF (Fin m → ℤ)) (SD : PMF (Finset (Fin m))) (bit : Bool) : PMF Bool :=
  SK.bind fun s => AD.bind fun a => SD.bind fun T => ED.bind fun e =>
    PMF.pure (decrypt s (encrypt (publicKeyGen s a e) bit T))

/-- **Definition.** The event that the error of subset `T` is too large. -/
def badErr (q : ℕ) (T : Finset (Fin m)) : Set (Fin m → ℤ) :=
  {e | ¬ 2 * |∑ i ∈ T, e i| < ((q / 2 : ℕ) : ℤ)}

/-- **Theorem** ([Reg05, Lemma 5.1]). If for every `T ⊆ [m]` the error of `T` is too large
with probability at most `δ`, then decryption errs with probability at most `δ`. -/
theorem prob_decrypt_ne_le [NeZero q] (SK : PMF (Secret n q))
    (AD : PMF (Fin m → Fin n → ZMod q)) (ED : PMF (Fin m → ℤ)) (SD : PMF (Finset (Fin m)))
    (bit : Bool) {δ : ℝ} (hδ : ∀ T, prob ED (badErr q T) ≤ δ) :
    prob (decExp SK AD ED SD bit) {x | x ≠ bit} ≤ δ := by
  have hδ0 : 0 ≤ δ := (prob_nonneg _ _).trans (hδ ∅)
  refine prob_bind_le _ _ _ hδ0 fun s => prob_bind_le _ _ _ hδ0 fun a =>
    prob_bind_le _ _ _ hδ0 fun T => ?_
  have := prob_bind_le_add ED _ {x | x ≠ bit} (badErr q T) le_rfl fun e he =>
    (prob_pure_of_not_mem (by
      simp only [Set.mem_ofPred_eq, not_not]
      exact decrypt_encrypt s a e bit T (by simpa [badErr] using he))).le
  linarith [hδ T]

end FheSchemes.Regev
