/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.DiscreteGaussianKL

/-!
# KL divergence of discrete Gaussians on `ℤⁿ` ([LMSS22, Lemma 6])

[LMSS22, Lemma 6]: "For any `ρ > 0`, `n ∈ ℕ`, the Gaussian mechanism is `ρ`-KLDP", with proof
"By sub-additivity of the KL divergence and Proposition 1, `D(X‖Y) ≤ ‖D̂(X‖Y)‖₁ =
(ρ/t²)‖x − y‖₂² ≤ ρ`", where `X = N_{ℤⁿ}(x, t²/(2ρ) I_n)`.

We prove the needed fact as an *equality* for product distributions (`kl_prod`: KL is additive
over independent coordinates, under absolute summability), derive
`D(N_{ℤⁿ}(x, σ²) ‖ N_{ℤⁿ}(y, σ²)) = ‖x − y‖₂²/(2σ²)` (`klZn_pmfZn`) by induction on `n` through
`Fin.consEquiv`, and conclude Lemma 6 for all `n` (`gaussianMechZn_kldp`).
-/

namespace FheSchemes.DiscreteGaussian

open Real

/-- KL divergence of functions on a countable type. -/
noncomputable def kl {α : Type*} (P Q : α → ℝ) : ℝ := ∑' a, P a * log (P a / Q a)

/-- The integrand `P log(P/Q)`. -/
noncomputable def klTerm {α : Type*} (P Q : α → ℝ) (a : α) : ℝ := P a * log (P a / Q a)

/-- Hypotheses on a pair of p.m.f.s used for additivity. -/
structure GoodPair {α : Type*} (P Q : α → ℝ) : Prop where
  posP : ∀ a, 0 < P a
  posQ : ∀ a, 0 < Q a
  sumP : Summable fun a => ‖P a‖
  totP : ∑' a, P a = 1
  sumT : Summable fun a => ‖klTerm P Q a‖

lemma klTerm_prod {α β : Type*} {P Q : α → ℝ} {P' Q' : β → ℝ} (h : GoodPair P Q)
    (h' : GoodPair P' Q') (x : α × β) :
    klTerm (fun x : α × β => P x.1 * P' x.2) (fun x => Q x.1 * Q' x.2) x =
      klTerm P Q x.1 * P' x.2 + P x.1 * klTerm P' Q' x.2 := by
  simp only [klTerm]
  rw [mul_div_mul_comm, log_mul (div_pos (h.posP _) (h.posQ _)).ne'
    (div_pos (h'.posP _) (h'.posQ _)).ne']
  ring

/-- Products of good pairs are good pairs. -/
lemma GoodPair.prod {α β : Type*} {P Q : α → ℝ} {P' Q' : β → ℝ} (h : GoodPair P Q)
    (h' : GoodPair P' Q') :
    GoodPair (fun x : α × β => P x.1 * P' x.2) (fun x => Q x.1 * Q' x.2) where
  posP x := mul_pos (h.posP _) (h'.posP _)
  posQ x := mul_pos (h.posQ _) (h'.posQ _)
  sumP := h.sumP.mul_norm h'.sumP
  totP := by
    rw [← tsum_mul_tsum_of_summable_norm h.sumP h'.sumP, h.totP, h'.totP, one_mul]
  sumT := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
      ((h.sumT.mul_norm h'.sumP).add (h.sumP.mul_norm h'.sumT))
    rw [klTerm_prod h h' x]
    exact norm_add_le _ _

/-- **KL is additive over independent coordinates.** -/
theorem kl_prod {α β : Type*} {P Q : α → ℝ} {P' Q' : β → ℝ} (h : GoodPair P Q)
    (h' : GoodPair P' Q') :
    kl (fun x : α × β => P x.1 * P' x.2) (fun x => Q x.1 * Q' x.2) = kl P Q + kl P' Q' := by
  have e : ∀ x : α × β, (fun x : α × β => P x.1 * P' x.2) x *
      log ((fun x : α × β => P x.1 * P' x.2) x / (fun x : α × β => Q x.1 * Q' x.2) x) =
      klTerm P Q x.1 * P' x.2 + P x.1 * klTerm P' Q' x.2 := klTerm_prod h h'
  rw [kl, tsum_congr e, (summable_mul_of_summable_norm h.sumT h'.sumP).tsum_add
    (summable_mul_of_summable_norm h.sumP h'.sumT), ← tsum_mul_tsum_of_summable_norm h.sumT
    h'.sumP, ← tsum_mul_tsum_of_summable_norm h.sumP h'.sumT, h.totP, h'.totP, mul_one, one_mul]
  rfl

/-- KL and the good-pair property are invariant under relabeling. -/
lemma kl_comp_equiv {α β : Type*} (e : α ≃ β) (P Q : β → ℝ) : kl (P ∘ e) (Q ∘ e) = kl P Q :=
  e.tsum_eq (fun b => P b * log (P b / Q b))

lemma GoodPair.comp_equiv {α β : Type*} (e : α ≃ β) {P Q : β → ℝ} (h : GoodPair P Q) :
    GoodPair (P ∘ e) (Q ∘ e) where
  posP a := h.posP _
  posQ a := h.posQ _
  sumP := (e.summable_iff (f := fun b => ‖P b‖)).2 h.sumP
  totP := by rw [← h.totP]; exact e.tsum_eq P
  sumT := (e.summable_iff (f := fun b => ‖klTerm P Q b‖)).2 h.sumT

variable {σ : ℝ}

/-- One-dimensional discrete Gaussians form a good pair. -/
lemma goodPair_pmf (hσ : σ ≠ 0) (μ ν : ℤ) : GoodPair (pmf σ μ) (pmf σ ν) where
  posP x := div_pos (exp_pos _) (normConst_pos hσ)
  posQ x := div_pos (exp_pos _) (normConst_pos hσ)
  sumP := by
    have : Summable fun x => pmf σ μ x :=
      ((Equiv.subRight μ).summable_iff (f := rho σ)).2 (summable_rho hσ) |>.div_const _
    exact this.congr fun x => by
      have hp : 0 < pmf σ μ x := div_pos (exp_pos _) (normConst_pos hσ)
      rw [Real.norm_eq_abs, abs_of_pos hp]
  totP := by
    simp only [pmf]
    rw [tsum_div_const, show ∑' x : ℤ, rho σ (x - μ) = normConst σ from
      (Equiv.subRight μ).tsum_eq (rho σ), div_self (normConst_pos hσ).ne']
  sumT := by
    have hZ := normConst_pos hσ
    set d : ℝ := (μ : ℝ) - ν
    set G : ℤ → ℝ := fun y => 1 / (normConst σ * (2 * σ ^ 2)) *
      (2 * d * ((y : ℝ) * rho σ y) + d ^ 2 * rho σ y)
    have hterm : ∀ x : ℤ, klTerm (pmf σ μ) (pmf σ ν) x = G (x - μ) := fun x => by
      have hρ : ∀ y, 0 < rho σ y := fun _ => exp_pos _
      simp only [klTerm, G]
      rw [pmf, pmf, div_div_div_cancel_right₀ hZ.ne', log_div (hρ _).ne' (hρ _).ne', rho, rho,
        log_exp, log_exp]
      simp only [d]
      push_cast
      field_simp
      ring
    have hG : Summable G := by
      have hs1 : Summable fun y : ℤ => (y : ℝ) * rho σ y := by
        simpa using summable_pow_mul_rho hσ 1
      exact ((hs1.mul_left _).add ((summable_rho hσ).mul_left _)).mul_left _
    have hGs : Summable fun x : ℤ => G (x - μ) := ((Equiv.subRight μ).summable_iff (f := G)).2 hG
    simp only [hterm, Real.norm_eq_abs]
    exact hGs.abs

/-- `klDivZ` is `kl`. -/
lemma klDivZ_eq_kl (P Q : ℤ → ℝ) : klDivZ P Q = kl P Q := rfl

/-- **Definition** (`N_{ℤⁿ}(x, σ² I_n)`, [LMSS22, Definition 16], independent coordinates). -/
noncomputable def pmfZn (σ : ℝ) : (n : ℕ) → (Fin n → ℤ) → (Fin n → ℤ) → ℝ
  | _, x, v => ∏ i, pmf σ (x i) (v i)

lemma pmfZn_cons (σ : ℝ) (n : ℕ) (x : Fin (n + 1) → ℤ) (p : ℤ × (Fin n → ℤ)) :
    pmfZn σ (n + 1) x (Fin.consEquiv (fun _ => ℤ) p) =
      pmf σ (x 0) p.1 * pmfZn σ n (Fin.tail x) p.2 := by
  simp only [pmfZn, Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]

/-- The `n`-dimensional pairs are good, and their KL is `Σ_i (y_i − x_i)²/(2σ²)`. -/
theorem goodPair_and_kl_pmfZn (hσ : σ ≠ 0) : ∀ (n : ℕ) (x y : Fin n → ℤ),
    GoodPair (pmfZn σ n x) (pmfZn σ n y) ∧
      kl (pmfZn σ n x) (pmfZn σ n y) = ∑ i, ((y i : ℝ) - x i) ^ 2 / (2 * σ ^ 2)
  | 0, x, y => by
    have hP : ∀ v, pmfZn σ 0 x v = 1 := fun v => by simp [pmfZn]
    have hQ : ∀ v, pmfZn σ 0 y v = 1 := fun v => by simp [pmfZn]
    refine ⟨⟨fun v => by rw [hP]; exact one_pos, fun v => by rw [hQ]; exact one_pos,
      by simp only [hP, norm_one]; exact Summable.of_finite, by simp [hP],
      by simp only [klTerm, hP, hQ]; exact Summable.of_finite⟩, ?_⟩
    simp [kl, hP, hQ]
  | n + 1, x, y => by
    obtain ⟨hgood, hkl⟩ := goodPair_and_kl_pmfZn hσ n (Fin.tail x) (Fin.tail y)
    have h1 := goodPair_pmf hσ (x 0) (y 0)
    set e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have hPe : pmfZn σ (n + 1) x = (fun p : ℤ × (Fin n → ℤ) =>
        pmf σ (x 0) p.1 * pmfZn σ n (Fin.tail x) p.2) ∘ e.symm := by
      funext v; simp only [Function.comp, ← pmfZn_cons, Equiv.apply_symm_apply, e]
    have hQe : pmfZn σ (n + 1) y = (fun p : ℤ × (Fin n → ℤ) =>
        pmf σ (y 0) p.1 * pmfZn σ n (Fin.tail y) p.2) ∘ e.symm := by
      funext v; simp only [Function.comp, ← pmfZn_cons, Equiv.apply_symm_apply, e]
    have hprod := h1.prod hgood
    refine ⟨by rw [hPe, hQe]; exact hprod.comp_equiv e.symm, ?_⟩
    rw [hPe, hQe, kl_comp_equiv, kl_prod h1 hgood, ← klDivZ_eq_kl, klDivZ_pmf hσ, hkl,
      Fin.sum_univ_succ]
    rfl

/-- **Theorem** ([LMSS22, Proposition 1] for `ℤⁿ`). -/
theorem klZn_pmfZn (hσ : σ ≠ 0) (n : ℕ) (x y : Fin n → ℤ) :
    kl (pmfZn σ n x) (pmfZn σ n y) = ∑ i, ((y i : ℝ) - x i) ^ 2 / (2 * σ ^ 2) :=
  (goodPair_and_kl_pmfZn hσ n x y).2

/-- **Theorem** ([LMSS22, Lemma 6]). With `σ = t/√(2ρ)`, `‖x − x'‖₂ ≤ t` implies
`D(M_t(x) ‖ M_t(x')) ≤ ρ` on `ℤⁿ`. -/
theorem gaussianMechZn_kldp {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (n : ℕ) (x x' : Fin n → ℤ)
    (h : ∑ i, ((x i : ℝ) - x' i) ^ 2 ≤ t ^ 2) :
    kl (pmfZn (t / √(2 * ρ)) n x) (pmfZn (t / √(2 * ρ)) n x') ≤ ρ := by
  have hσ : t / √(2 * ρ) ≠ 0 := (div_pos ht (sqrt_pos.2 (by positivity))).ne'
  rw [klZn_pmfZn hσ, ← Finset.sum_div, div_pow, sq_sqrt (by positivity)]
  have h2 : ∑ i, ((x' i : ℝ) - x i) ^ 2 ≤ t ^ 2 := by
    rw [show ∑ i, ((x' i : ℝ) - x i) ^ 2 = ∑ i, ((x i : ℝ) - x' i) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring]
    exact h
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

end FheSchemes.DiscreteGaussian
