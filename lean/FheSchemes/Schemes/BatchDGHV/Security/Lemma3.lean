/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Lemma12

/-!
# [CLT13, Lemma 3]: the `ℓ`-decisional problem is as hard as the search problem

"**Lemma 3.** The `ℓ`-decisional-Approximate-GCD problem is hard if the
error-free-approximate-GCD problem is hard." ([CLT13, §3.4], proved in App. C from Lemmas 11
and 12.)

`lemma_3` composes `lemma_11` (`ℓ`-decisional → 1-decisional, adversary `redA1 B`) with
`lemma_12` (1-decisional → search, solver `solverL12`), for the KLYC13-style key distribution
`pqDistQ` (`q_0` independent of the primes, see `BatchToSingle`) and the noise gap of [CLT14, §6]
between the decisional noise `ρ` and the search noise `ρ_s`.
-/

namespace FheSchemes.BatchDGHV.L12

open PMF Finset ApproxGCD FheSchemes.DGHV FheSchemes.DGHV.CMNT11

variable {β N : ℕ} {σ : Type*}

/-- The advantage of `A_1 = redA1 B` guaranteed by Lemma 11 from an advantage `ε` of `B`. -/
noncomputable def epsL11 (η n : ℕ) (ε : ℝ) : ℝ := ε / (n + 1) - 4 * n / #(etaPrimes η)

/-- **[CLT13, Lemma 3]** (KLYC13-style `q_0`, noise gap of [CLT14, §6], explicit constants):
if `B` has advantage `≥ ε` against the `(ρ, η)`-error-free `ℓ`-decisional approximate-GCD
problem (`ℓ = n + 1`, Definition 3) with `(p⃗, q_0) ← pqDistQ η ℓ Q λ`, then with
`ε₁ = ε/ℓ − 4(ℓ − 1)/#{η-bit primes}`, the solver `solverL12` built on `A_1 = redA1 B` (for one
orientation of `A_1`'s guess) solves the error-free approximate-GCD search problem with noise
`ρ_s` with probability `≥ max(0, ε₁ − M/#R)·(1 − (1 − s₀(ε₁))^T − T·β₀^L)`. -/
theorem lemma_3 {η Q lam ρs ρ γ n n' fuel k L T M : ℕ} (B : EFDecAdversary (n + 1) N σ)
    (hne : (primeTuples η (n + 1)).Nonempty)
    (hη : η ≤ lam ^ 2) (h4 : 4 * 2 ^ ρs < 2 ^ (η - 1)) (hQ1 : 1 < Q) (hQ : Q ≤ 2 ^ γ)
    (hn2 : 2 * γ < n') (hf2 : γ < fuel) (hM : 0 < M) {ε t : ℝ}
    (hε0 : 0 < epsL11 η n ε) (ht : 0 < t)
    (htδ : (N + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ epsL11 η n ε / 4)
    (herr : errL12 n' fuel k (epsL11 η n ε) ≤ 1) (hpz : 0 ≤ pzEF ρs M)
    (hB : ε ≤ efDecAdvD (pqDistQ η (n + 1) Q lam) ρ B) :
    ∃ flip : Bool, max 0 (epsL11 η n ε - M / #(roughQ Q lam)) *
        (1 - (1 - sL12 β Q ρs M n' fuel k (epsL11 η n ε) t) ^ T - T * betaEF ρs η M ^ L) ≤
      efSearchAdvQ η Q lam ρs (nSamplesEF β L T)
        (solverL12 η ρs ρ n' fuel k L T (redA1 η ρ B) flip) := by
  have h11 := lemma_11 Q lam ρ hη hne B
  have hA : epsL11 η n ε ≤ efDecAdvD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) := by
    unfold epsL11
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hn]
    linarith
  exact lemma_12 (redA1 η ρ B) hη h4 hQ1 hQ hn2 hf2 hM hε0 ht htδ herr hpz hA

end FheSchemes.BatchDGHV.L12
