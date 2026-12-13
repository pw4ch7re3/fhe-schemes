/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.Qary

/-!
# The smoothing parameter of a `q`-ary lattice and [SS11, Lemma 2.2]

[SS11, §2.1]: "For `δ > 0`, we define the smoothing parameter `η_δ(L)` as the smallest `σ > 0`
such that `ρ_{1/σ}(L̂ \ 0) ≤ δ`." Since `ρ_{1/σ}(w)` decreases in `σ`, `σ ≥ η_δ(L)` is the
condition `ρ_{1/σ}(L̂ \ 0) ≤ δ`, which is how the hypothesis is stated here.

For `L_H = {x ∈ ℤ^N : x mod q ∈ H}` the dual is `L̂_H = (1/q)·L_{H^⊥}` and
`ρ_{1/σ}(w/q) = ρ_{q/σ}(w)` (`rho_inv_div`), so `ρ_{1/σ}(L̂_H \ 0) = dualTail σ H`.

**[SS11, Lemma 2.2]** ([MR04, proof of Lemma 4.4]). "For any full-rank lattice `L ⊆ ℝⁿ`,
`c ∈ ℝⁿ`, `δ ∈ (0, 1)` and `σ ≥ η_δ(L)`, we have `ρ_{σ,c}(L) = σⁿ/det(L)·(1 + ε)`, with
`|ε| ≤ δ`. As a consequence, we have `ρ_{σ,c}(L)/ρ_σ(L) ∈ [(1−δ)/(1+δ), 1]`."

Here for `q`-ary lattices and their cosets, `det L_H = q^N/|H|`:
* `lemma2_2`: `|ρ_σ(L_H + v) − (σ/q)^N·|H|| ≤ (σ/q)^N·|H|·ρ_{1/σ}(L̂_H \ 0)`;
* `cosetLatSum_le`: `ρ_σ(L_H + v) ≤ ρ_σ(L_H)` (the upper end of the ratio);
* `lemma2_2_ratio`: `ρ_σ(L_H + v)/ρ_σ(L_H) ∈ [(1−δ)/(1+δ), 1]`.
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real Complex

variable {q N : ℕ} [NeZero q]

lemma rho_inv_div (σ : ℝ) (w : Fin N → ℤ) :
    rho σ⁻¹ (fun i => (w i : ℝ) / q) = rho (q / σ) (fun i => (w i : ℝ)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [rho_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rho1_div _ _ _ hq]; congr 1

open Classical in
/-- **Definition.** `ρ_{1/σ}(L̂_H \ 0) = Σ_{w ∈ L_{H^⊥} \ 0} ρ_{q/σ}(w)` for `L̂_H = (1/q)·L_{H^⊥}`.
`σ ≥ η_δ(L_H)` is `dualTail σ H ≤ δ`. -/
noncomputable def dualTail (σ : ℝ) (H : AddSubgroup (Fin N → ZMod q)) : ℝ :=
  ∑' w : Fin N → ℤ, if modq w ∈ perp H ∧ w ≠ 0 then rho (q / σ) (fun i => (w i : ℝ)) else 0

open Classical in
lemma summable_dualTail {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q)) :
    Summable fun w : Fin N → ℤ =>
      if modq w ∈ perp H ∧ w ≠ 0 then rho (q / σ) (fun i => (w i : ℝ)) else 0 := by
  classical
  refine (summable_rho_qs (q := q) (N := N) hσ).of_nonneg_of_le (fun w => ?_) (fun w => ?_)
  · split_ifs <;> simp [(rho_pos _ _).le]
  · split_ifs <;> simp [(rho_pos _ _).le]

open Classical in
lemma dualTail_nonneg (σ : ℝ) (H : AddSubgroup (Fin N → ZMod q)) : 0 ≤ dualTail σ H := by
  classical
  exact tsum_nonneg fun w => by split_ifs <;> simp [(rho_pos _ _).le]

/-- `perp` is antitone: `H ≤ K → K^⊥ ≤ H^⊥`. -/
lemma perp_anti {H K : AddSubgroup (Fin N → ZMod q)} (hHK : H ≤ K) : perp K ≤ perp H :=
  fun _ hy h hh => hy h (hHK hh)

/-- The smoothing condition passes to superlattices: `L_H ⊆ L_K` gives
`ρ_{1/σ}(L̂_K \ 0) ≤ ρ_{1/σ}(L̂_H \ 0)`. -/
lemma dualTail_anti {σ : ℝ} (hσ : 0 < σ) {H K : AddSubgroup (Fin N → ZMod q)} (hHK : H ≤ K) :
    dualTail σ K ≤ dualTail σ H := by
  classical
  refine Summable.tsum_le_tsum (fun w => ?_) (summable_dualTail hσ K) (summable_dualTail hσ H)
  by_cases h : modq w ∈ perp K ∧ w ≠ 0
  · simp only [h, (⟨perp_anti hHK h.1, h.2⟩ : modq w ∈ perp H ∧ w ≠ 0),
      le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> simp [(rho_pos _ _).le]

lemma summable_cosetSum_terms {s : ℝ} (hs : 0 < s) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    Summable fun m : Fin N → ℤ => rho s (fun i => (liftZ g i : ℝ) + q * m i + u i) := by
  simp only [rho_eq_prod]
  refine summable_pi_prod (R := ℝ) (fun i (m : ℤ) => rho1 s ((liftZ g i : ℝ) + q * m + u i))
    fun i => ?_
  simp only [Real.norm_of_nonneg (rho1_nonneg _ _)]
  exact (summable_rho1_qmul hs.ne' ((liftZ g i : ℝ) + u i)).congr fun m => by
    congr 1; ring

lemma cosetSum_pos {s : ℝ} (hs : 0 < s) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    0 < cosetSum s g u :=
  (summable_cosetSum_terms hs g u).tsum_pos (fun _ => (rho_pos _ _).le) 0 (rho_pos _ _)

lemma cosetLatSum_pos {s : ℝ} (hs : 0 < s) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) : 0 < cosetLatSum s H g u := by
  classical
  exact Finset.sum_pos (fun h _ => cosetSum_pos hs _ _) ⟨⟨0, H.zero_mem⟩, Finset.mem_univ _⟩

open Classical in
/-- The Poisson series of `ρ_s(L_H + g̃ + u)`: summable, constant term `1`. -/
private lemma poisson_series {s : ℝ} (hs : 0 < s) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    let F : (Fin N → ℤ) → ℂ := fun w => if modq w ∈ perp H then
      ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ) * ZMod.stdAddChar (dot (modq w) g)
        * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q) else 0
    (∀ w, ‖F w‖ = if modq w ∈ perp H then rho (q / s) (fun i => (w i : ℝ)) else 0) ∧
      Summable (fun w => ‖F w‖) ∧ F 0 = 1 := by
  intro F
  have hn : ∀ w, ‖F w‖ = if modq w ∈ perp H then rho (q / s) (fun i => (w i : ℝ)) else 0 := by
    intro w
    simp only [F]
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos _ _).le,
        norm_cexp_two_pi_I, mul_one]
      have : ‖ZMod.stdAddChar (dot (modq w) g)‖ = 1 := by
        rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
      rw [this, mul_one]
    · simp
  refine ⟨hn, ?_, ?_⟩
  · refine (summable_rho_qs (q := q) (N := N) hs).of_nonneg_of_le (fun w => norm_nonneg _)
      (fun w => ?_)
    rw [hn]; split_ifs <;> simp [(rho_pos _ _).le]
  · have h0 : modq (q := q) (0 : Fin N → ℤ) = 0 := by funext i; simp [modq]
    simp only [F, h0, (perp H).zero_mem, ↓reduceIte, dot_comm (0 : Fin N → ZMod q) g]
    simp [rho, dot]

/-- **Lemma** ([SS11, Lemma 2.2] for `q`-ary lattices and their cosets):
`ρ_σ(L_H + v) = (σ^N/det L_H)(1 + ε)` with `|ε| ≤ ρ_{1/σ}(L̂_H \ 0)`, `v = g̃ + u`. -/
theorem lemma2_2 {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    |cosetLatSum σ H g u - (σ / q) ^ N * Nat.card H|
      ≤ (σ / q) ^ N * Nat.card H * dualTail σ H := by
  classical
  obtain ⟨hn, hs, h0⟩ := poisson_series hσ H g u
  set F : (Fin N → ℤ) → ℂ := fun w => if modq w ∈ perp H then
      ((rho (q / σ) (fun i => (w i : ℝ)) : ℝ) : ℂ) * ZMod.stdAddChar (dot (modq w) g)
        * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q) else 0 with hF
  have hP := poisson_qary hσ H g u
  rw [← hF, hs.of_norm.tsum_eq_add_tsum_ite 0, h0] at hP
  have hA : 0 ≤ (σ / q) ^ N * (Nat.card H : ℝ) := by positivity
  have hdiff : ((cosetLatSum σ H g u - (σ / q) ^ N * Nat.card H : ℝ) : ℂ)
      = (((σ / q) ^ N * Nat.card H : ℝ) : ℂ) * ∑' w, ite (w = 0) 0 (F w) := by
    push_cast; rw [hP]; push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have hs' : Summable fun w => ‖ite (w = 0) 0 (F w)‖ :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by split_ifs <;> simp
  refine (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum (fun w => ?_) hs'
    (summable_dualTail hσ H))
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte, norm_zero, ne_eq, not_true_eq_false, and_false, le_refl]
  · simp only [hw, ↓reduceIte]; rw [hn]
    split_ifs with h1 h2 <;> simp_all

open Classical in
/-- `ρ_σ(L_H) = (σ/q)^N·|H|·Σ_{w ∈ L_{H^⊥}} ρ_{q/σ}(w)` (Poisson summation at `v = 0`). -/
theorem cosetLatSum_zero_eq {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q)) :
    cosetLatSum σ H 0 0 = (σ / q) ^ N * Nat.card H
      * ∑' w : Fin N → ℤ, if modq w ∈ perp H then rho (q / σ) (fun i => (w i : ℝ)) else 0 := by
  have hP0 := poisson_qary hσ H 0 0
  have h00 : ((cosetLatSum σ H 0 0 : ℝ) : ℂ) = (((σ / q) ^ N * Nat.card H : ℝ) : ℂ)
      * ((∑' w : Fin N → ℤ, if modq w ∈ perp H then rho (q / σ) (fun i => (w i : ℝ)) else 0 : ℝ)
        : ℂ) := by
    rw [hP0, Complex.ofReal_tsum]; push_cast
    congr 1; refine tsum_congr fun w => ?_
    split_ifs <;> simp [dot_comm _ 0, dot_zero_left]
  exact_mod_cast h00

open Classical in
/-- `ρ_σ(L_H + v) ≤ (σ/q)^N·|H|·Σ_{w ∈ L_{H^⊥}} ρ_{q/σ}(w)` (Poisson summation, triangle
inequality). -/
theorem cosetLatSum_le_series {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    cosetLatSum σ H g u ≤ (σ / q) ^ N * Nat.card H
      * ∑' w : Fin N → ℤ, if modq w ∈ perp H then rho (q / σ) (fun i => (w i : ℝ)) else 0 := by
  obtain ⟨hn, hs, -⟩ := poisson_series hσ H g u
  have hP := poisson_qary hσ H g u
  have hA : 0 ≤ (σ / q) ^ N * (Nat.card H : ℝ) := by positivity
  have hpos := cosetLatSum_pos hσ H g u
  rw [← abs_of_pos hpos, ← Real.norm_eq_abs, ← Complex.norm_real, hP, norm_mul]
  have : ‖((σ / q : ℝ) : ℂ) ^ N * (Nat.card H : ℂ)‖ = (σ / q) ^ N * Nat.card H := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg hA]
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ hA
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun w => hn w))

/-- **Lemma** ([SS11, Lemma 2.2], upper end): `ρ_σ(L_H + v) ≤ ρ_σ(L_H)`. -/
theorem cosetLatSum_le {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    cosetLatSum σ H g u ≤ cosetLatSum σ H 0 0 := by
  rw [cosetLatSum_zero_eq hσ H]
  exact cosetLatSum_le_series hσ H g u

/-- **Lemma** ([SS11, Lemma 2.2], consequence): for `σ ≥ η_δ(L_H)`, `δ < 1`,
`ρ_σ(L_H + v)/ρ_σ(L_H) ∈ [(1−δ)/(1+δ), 1]`. With `v = −c` this is
`ρ_{σ,c}(L_H)/ρ_σ(L_H) ∈ [(1−δ)/(1+δ), 1]`. -/
theorem lemma2_2_ratio {σ δ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q))
    (hδ : dualTail σ H ≤ δ) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    (1 - δ) / (1 + δ) ≤ cosetLatSum σ H g u / cosetLatSum σ H 0 0 ∧
      cosetLatSum σ H g u / cosetLatSum σ H 0 0 ≤ 1 := by
  have h0 := cosetLatSum_pos hσ H 0 0
  refine ⟨?_, (div_le_one h0).mpr (cosetLatSum_le hσ H g u)⟩
  have hA : 0 < (σ / q) ^ N * (Nat.card H : ℝ) := by
    have : 0 < Nat.card H := Nat.card_pos
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have ht := dualTail_nonneg σ H
  have h1 := abs_le.mp ((lemma2_2 hσ H g u).trans (mul_le_mul_of_nonneg_left hδ hA.le))
  have h2 := abs_le.mp ((lemma2_2 hσ H 0 0).trans (mul_le_mul_of_nonneg_left hδ hA.le))
  have ha := cosetLatSum_pos hσ H g u
  have hδ0 : 0 ≤ δ := ht.trans hδ
  rw [div_le_div_iff₀ (by linarith) h0]
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have e1 := mul_le_mul_of_nonneg_left (show cosetLatSum σ H 0 0 ≤ (σ / q) ^ N * Nat.card H * (1 + δ) from by
        linarith [h2.2])
      (show 0 ≤ 1 - δ by linarith)
    have e2 := mul_le_mul_of_nonneg_right
      (show (σ / q) ^ N * Nat.card H * (1 - δ) ≤ cosetLatSum σ H g u from by linarith [h1.1])
      (show 0 ≤ 1 + δ by linarith)
    nlinarith
  · nlinarith

end FheSchemes.Gaussian
