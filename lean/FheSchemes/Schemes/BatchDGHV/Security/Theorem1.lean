/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Lemma2
import FheSchemes.Schemes.BatchDGHV.Security.Lemma3

/-!
# [CLT13, Theorem 1]: semantic security of batch DGHV from error-free approximate GCD

"**Theorem 1.** The batch DGHV scheme is semantically secure under the
error-free-approximate-GCD assumption." ([CLT13, §3.3]; "Combined with Lemma 2 [Lemma 3] proves
Theorem 1", §3.4.)

For the KLYC13-style KeyGen (`pkeD (pqDistQ η ℓ Q λ)`: `q_0` a uniform `2^{λ²}`-rough integer in
`(0, Q)`, independent of the `η`-bit primes; see `BatchToSingle` for why CLT13's own
`q_0 < 2^γ/∏p_i` does not support Lemma 11):

* `badD_pqDistQ`: the moduli `(q_0, p⃗)` are always pairwise coprime when `η ≤ λ²`, so the
  event `bad` of Lemma 2 has probability `0`;
* `theorem_1`: an IND-CPA adversary `A` with advantage `ε` yields, through `B_β = advB A β`
  (Lemma 2), `A_1 = redA1 B_β` (Lemma 11) and `solverL12` (Lemma 12), a solver of the error-free
  approximate-GCD search problem with success
  `≥ max(0, ε₁ − M/#R)·(1 − (1 − s₀(ε₁))^T − T·β₀^L)`, where
  `ε₁ = ε_B/ℓ − 4(ℓ − 1)/#{η-bit primes}` and `ε_B = (ε − 2ε_A − 2ε_1)/2`.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD FheSchemes.DGHV FheSchemes.DGHV.CMNT11 L12

variable {τ : ℕ}

/-- For `η ≤ λ²` the moduli `(q_0, p⃗)` of `pqDistQ` are always pairwise coprime. -/
theorem badD_pqDistQ {η ℓ Q lam : ℕ} (hη : η ≤ lam ^ 2) (hne : (primeTuples η ℓ).Nonempty)
    (hQ1 : 1 < Q) : badD (pqDistQ η ℓ Q lam) = 0 := by
  classical
  have hR1 : 1 ∈ roughQ Q lam := by
    simp only [roughQ, mem_filter, mem_range]
    exact ⟨hQ1, one_pos, fun l hl => by simp at hl⟩
  have hRne : (roughQ Q lam).Nonempty := ⟨1, hR1⟩
  unfold badD
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  split_ifs with h
  · rfl
  refine (PMF.apply_eq_zero_iff _ _).mpr fun hx => h ?_
  unfold pqDistQ at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨P, hPs, hx'⟩ := hx
  rw [PMF.support_map] at hx'
  obtain ⟨q0, hq0s, rfl⟩ := hx'
  have hP := mem_support_unifFinset hne hPs
  have hq := mem_support_unifFinset hRne hq0s
  simp only [roughQ, mem_filter] at hq
  exact crtModuli_of_primeTuples hη hq.2 hP

/-- `ε_B = (ε − 2ε_A − 2ε_1)/2`: the advantage of one of Lemma 2's `B_β`. -/
noncomputable def epsB (Q ℓ τ ρ ρ' α α' : ℕ) (ε : ℝ) : ℝ :=
  (ε - 2 * (epsAQ Q ℓ τ ρ ρ' α α').toReal - 2 * (eps1 ℓ ρ ρ').toReal) / 2

/-- **[CLT13, Theorem 1]** (KLYC13-style `q_0`, noise gap of [CLT14, §6], explicit constants):
if `A` has IND-CPA advantage `≥ ε` against batch DGHV with `ℓ = n + 1` slots and KeyGen on
`pqDistQ η ℓ Q λ`, then for some `β` and orientation `flip`, `solverL12` run on
`A_1 = redA1 (advB A β)` solves the `(ρ_s, η)`-error-free approximate-GCD search problem with
probability `≥ max(0, ε₁ − M/#R)·(1 − (1 − s₀(ε₁))^T − T·β₀^L)`,
`ε₁ = epsL11 η n (epsB … ε)`. -/
theorem theorem_1 {σ : Type*} {η Q lam ρ ρ' α α' ρs γ n n' fuel k L T M β : ℕ}
    (A : CPAAdversary (PublicKey (n + 1) τ) (Fin (n + 1) → ZMod 2) ℤ σ)
    (hne : (primeTuples η (n + 1)).Nonempty) (hη : η ≤ lam ^ 2)
    (hρ : 1 ≤ ρ) (hP : (n + 1) * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ)
    (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2))
    (h4 : 4 * 2 ^ ρs < 2 ^ (η - 1)) (hQ1 : 1 < Q) (hQ : Q ≤ 2 ^ γ)
    (hn2 : 2 * γ < n') (hf2 : γ < fuel) (hM : 0 < M) {ε t : ℝ}
    (hε0 : 0 < epsL11 η n (epsB Q (n + 1) τ ρ ρ' α α' ε)) (ht : 0 < t)
    (htδ : (nQ (n + 1) τ + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤
      epsL11 η n (epsB Q (n + 1) τ ρ ρ' α α' ε) / 4)
    (herr : errL12 n' fuel k (epsL11 η n (epsB Q (n + 1) τ ρ ρ' α α' ε)) ≤ 1)
    (hpz : 0 ≤ pzEF ρs M)
    (hA : ε ≤ cpaAdv (pkeD (pqDistQ η (n + 1) Q lam) ρ ρ' α α') A) :
    ∃ (b flip : Bool), max 0 (epsL11 η n (epsB Q (n + 1) τ ρ ρ' α α' ε) - M / #(roughQ Q lam)) *
        (1 - (1 - sL12 β Q ρs M n' fuel k (epsL11 η n (epsB Q (n + 1) τ ρ ρ' α α' ε)) t) ^ T -
          T * betaEF ρs η M ^ L) ≤
      efSearchAdvQ η Q lam ρs (nSamplesEF β L T)
        (solverL12 η ρs ρ n' fuel k L T (redA1 η ρ (advB ρ' α' A b)) flip) := by
  set D := pqDistQ η (n + 1) Q lam
  have hD : ∀ x ∈ D.support, x.2 ≤ Q ∧ Rough (2 ^ (lam ^ 2)) x.2 := by
    intro x hx
    have hR1 : 1 ∈ roughQ Q lam := by
      simp only [roughQ, mem_filter, mem_range]
      exact ⟨hQ1, one_pos, fun l hl => by simp at hl⟩
    simp only [D] at hx
    unfold pqDistQ at hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨P, -, hx'⟩ := hx
    rw [PMF.support_map] at hx'
    obtain ⟨q0, hq0s, rfl⟩ := hx'
    have hq := mem_support_unifFinset ⟨1, hR1⟩ hq0s
    simp only [roughQ, mem_filter, mem_range] at hq
    exact ⟨hq.1.le, hq.2.2⟩
  have h2 := lemma_2_gen (τ := τ) D Q lam ρ ρ' α α' hD A (by omega) hρ hP hτ hα
  rw [badD_pqDistQ hη hne hQ1, add_zero, add_zero] at h2
  -- one of the two reductions has advantage `≥ ε_B`
  have hb : ∃ b : Bool, epsB Q (n + 1) τ ρ ρ' α α' ε ≤ efDecAdvD D ρ (advB ρ' α' A b) := by
    by_contra hc
    push Not at hc
    have h0 := hc false
    have h1 := hc true
    unfold epsB at h0 h1
    linarith
  obtain ⟨b, hb⟩ := hb
  obtain ⟨flip, hfl⟩ := lemma_3 (β := β) (n' := n') (k := k) (L := L) (T := T) (advB ρ' α' A b)
    hne hη h4 hQ1 hQ hn2 hf2 hM hε0 ht htδ herr hpz hb
  exact ⟨b, flip, hfl⟩

end FheSchemes.BatchDGHV
