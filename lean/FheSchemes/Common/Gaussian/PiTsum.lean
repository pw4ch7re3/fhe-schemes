/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Sums of products over `Fin N → α`

`∑' x : Fin N → α, ∏ i, f i (x i) = ∏ i, ∑' a, f i a` for absolutely summable factors
(`tsum_pi_prod`), and the same identity in `ENNReal` without summability conditions
(`ENNReal.tsum_pi_prod`). This is how an `N`-dimensional spherical Gaussian sum over `ℤ^N`
factors into one-dimensional sums ([SS11, §2.1]: `ρ_σ(x) = exp(−π‖x‖²/σ²)` is a product of
one-dimensional Gaussians).
-/

namespace FheSchemes.Gaussian

variable {α : Type*} {R : Type*} [NormedField R] [CompleteSpace R]

/-- **Lemma.** Absolutely summable factors: the product over `Fin N` of the sums is the sum of
the products, and the products are absolutely summable. -/
theorem tsum_pi_prod_aux : ∀ (N : ℕ) (f : Fin N → α → R),
    (∀ i, Summable fun a => ‖f i a‖) →
      Summable (fun x : Fin N → α => ∏ i, ‖f i (x i)‖) ∧
        ∑' x : Fin N → α, ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, f, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp [tsum_fintype]
  | N + 1, f, hf => by
    obtain ⟨hs, ht⟩ := tsum_pi_prod_aux N (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => α)
    have hn : ∀ x : Fin N → α, ‖∏ i, f i.succ (x i)‖ = ∏ i, ‖f i.succ (x i)‖ := fun x =>
      norm_prod _ _
    have hs₁ : Summable fun x : Fin N → α => ‖∏ i, f i.succ (x i)‖ := hs.congr fun x => (hn x).symm
    have hs' : Summable fun z : α × (Fin N → α) => ‖f 0 z.1‖ * ∏ i, ‖f i.succ (z.2 i)‖ := by
      refine (Summable.mul_norm (hf 0) hs₁).congr fun z => ?_
      rw [norm_mul, hn]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      refine hs'.congr fun z => ?_
      simp [e, Fin.prod_univ_succ]
    · rw [Fin.prod_univ_succ, ← ht, tsum_mul_tsum_of_summable_norm (hf 0) hs₁, ← e.tsum_eq]
      congr 1; ext z
      simp [e, Fin.prod_univ_succ]

theorem tsum_pi_prod {N : ℕ} (f : Fin N → α → R) (hf : ∀ i, Summable fun a => ‖f i a‖) :
    ∑' x : Fin N → α, ∏ i, f i (x i) = ∏ i, ∑' a, f i a :=
  (tsum_pi_prod_aux N f hf).2

theorem summable_pi_prod {N : ℕ} (f : Fin N → α → R) (hf : ∀ i, Summable fun a => ‖f i a‖) :
    Summable fun x : Fin N → α => ∏ i, f i (x i) :=
  Summable.of_norm <| ((tsum_pi_prod_aux N f hf).1).congr fun x => by simp [norm_prod]

/-- **Lemma.** The same identity in `ENNReal` (no summability needed). -/
theorem ENNReal.tsum_pi_prod : ∀ {N : ℕ} (f : Fin N → α → ENNReal),
    ∑' x : Fin N → α, ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, f => by simp [tsum_fintype]
  | N + 1, f => by
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => α)
    have h : ∀ c, ∏ i, f i (e c i) = f 0 c.1 * ∏ i, f i.succ (c.2 i) := fun c => by
      simp [e, Fin.prod_univ_succ]
    rw [Fin.prod_univ_succ, ← ENNReal.tsum_pi_prod (fun i => f i.succ), ← e.tsum_eq,
      tsum_congr h, tsum_prod (f := fun (a : α) (x : Fin N → α) => f 0 a * ∏ i : Fin N, f i.succ (x i)),
      ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => ENNReal.tsum_mul_left

end FheSchemes.Gaussian
