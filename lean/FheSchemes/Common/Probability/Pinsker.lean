/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.FiniteDivergence

/-!
# Pinsker's inequality for finite distributions

[MW17, §3] and [LMSS22, Theorem 1] use that `δ(P, Q) = √(D(P‖Q)/2)` is a *pythagorean* measure:
for joint distributions the statistical distance is at most the `ℓ₂` norm of the conditional
`δ`'s. For the KL divergence this is the chain rule (`Common/Probability/AdaptiveTranscript`)
together with Pinsker's inequality `Δ(P, Q)² ≤ D(P‖Q)/2`, which [MW17] and [LMSS22] cite from the
literature ([MW17, §3]: "see e.g. [5, 39] for proofs"). We prove it here:

* `logSum`: the log-sum inequality `Σ_T p ln(p/q) ≥ (Σ_T p) ln(Σ_T p / Σ_T q)`;
* `binKL_ge`: the two-point case `2(p − q)² ≤ p ln(p/q) + (1−p) ln((1−p)/(1−q))`, by the
  derivative `(x − p)(1 − 2x)²/(x(1 − x))` in `q = x`;
* `tvDist_sq_le_klDiv_half`: Pinsker, by the log-sum inequality on `{x | Q x ≤ P x}` and its
  complement.
-/

namespace FheSchemes.FiniteDist

open Finset Real Set

/-- **Lemma** (log-sum inequality). -/
theorem logSum {ι : Type*} (T : Finset ι) {p q : ι → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpq : ∀ x, 0 < p x → 0 < q x) :
    (∑ x ∈ T, p x) * log ((∑ x ∈ T, p x) / ∑ x ∈ T, q x) ≤ ∑ x ∈ T, p x * log (p x / q x) := by
  set a := ∑ x ∈ T, p x
  set b := ∑ x ∈ T, q x
  rcases (show 0 ≤ a from sum_nonneg fun x (_ : x ∈ T) => hp x).eq_or_lt with ha | ha
  · rw [← ha, zero_mul]
    have : ∀ x ∈ T, p x = 0 := (sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 ha.symm
    rw [sum_eq_zero fun x hx => by rw [this x hx, zero_mul]]
  obtain ⟨y, hyT, hy⟩ : ∃ y ∈ T, 0 < p y := by
    by_contra h; push_neg at h
    have : a ≤ 0 := sum_nonpos fun x hx => h x hx
    linarith
  have hb : 0 < b := lt_of_lt_of_le (hpq y hy) (single_le_sum (fun x _ => hq x) hyT)
  have hterm : ∀ x ∈ T, p x * log (a / b) + p x - q x * (a / b) ≤ p x * log (p x / q x) := by
    intro x _
    rcases (hp x).eq_or_lt with e | hpx
    · rw [← e]; simp; exact mul_nonneg (hq x) (div_nonneg ha.le hb.le)
    have hqx := hpq x hpx
    have hl := log_le_sub_one_of_pos (show 0 < q x * a / (p x * b) by positivity)
    have e : log (q x * a / (p x * b)) = log (a / b) - log (p x / q x) := by
      rw [← log_div (by positivity) (by positivity)]; congr 1; field_simp
    rw [e] at hl
    have : p x * (q x * a / (p x * b) - 1) = q x * (a / b) - p x := by field_simp
    nlinarith
  have := sum_le_sum hterm
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul] at this
  change a * log (a / b) + a - b * (a / b) ≤ _ at this
  have e : b * (a / b) = a := by field_simp
  linarith

/-- The binary case at `p = 0`: `2q² ≤ −ln(1 − q)` for `0 ≤ q < 1`. -/
lemma binKL_zero {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 2 * q ^ 2 ≤ -log (1 - q) := by
  let f : ℝ → ℝ := fun x => -log (1 - x) - 2 * x ^ 2
  have hd : ∀ x, x < 1 → HasDerivAt f ((1 - x)⁻¹ - 4 * x) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => log (1 - x)) ((1 - x)⁻¹ * (-1)) x :=
      (hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_sub 1)
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * x)) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_mul 2
    have := h1.neg.sub h2
    convert this using 1; ring
  have hmono : MonotoneOn f (Icc 0 q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (1 - x)⁻¹ - 4 * x)
      (convex_Icc 0 q) (fun x hx => (hd x (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.2])).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have : (1 - x)⁻¹ - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by field_simp; ring
      rw [this]; positivity
  have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [f, sub_zero, log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at this
  linarith

/-- The binary case for `0 < p < 1`, `0 < q < 1`. -/
lemma binKL_interior {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) := by
  let f : ℝ → ℝ := fun x => -p * log x - (1 - p) * log (1 - x) - 2 * (p - x) ^ 2
  let f' : ℝ → ℝ := fun x => (x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))
  have hderiv : ∀ x, 0 < x → x < 1 → HasDerivAt f (f' x) x := by
    intro x hx0 hx1
    have hx1' : 1 - x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => log (1 - x)) ((1 - x)⁻¹ * (-1)) x :=
      (hasDerivAt_log hx1').comp x ((hasDerivAt_id x).const_sub 1)
    have h0 := hasDerivAt_log hx0.ne'
    have h2 : HasDerivAt (fun x : ℝ => 2 * (p - x) ^ 2) (2 * (2 * (p - x) * (-1))) x := by
      have := (((hasDerivAt_id x).const_sub p).pow 2).const_mul 2
      simpa using this
    have := ((h0.const_mul (-p)).sub (h1.const_mul (1 - p))).sub h2
    convert this using 1
    simp only [f']
    field_simp; ring
  have hcont : ∀ a b, 0 < a → b < 1 → ContinuousOn f (Icc a b) := by
    intro a b ha hb x hx
    exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have key : f p ≤ f q := by
    rcases le_total p q with hpq | hpq
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc p q) (hcont p q hp0 hq1)
        (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
      · rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
        exact div_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg _)) this.le
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc q p) (hcont q p hq0 hp1)
        (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
      · rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
          (sq_nonneg _)) this.le
  simp only [f] at key
  rw [log_div hp0.ne' hq0.ne', log_div (by linarith) (by linarith)]
  nlinarith

/-- **Lemma** (binary Pinsker inequality). -/
theorem binKL_ge {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : 0 < p → 0 < q) (h1 : 0 < 1 - p → 0 < 1 - q) :
    2 * (p - q) ^ 2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) := by
  rcases hp0.eq_or_lt with e | hp0'
  · subst e
    have hq1' : q < 1 := by linarith [h1 (by norm_num)]
    have := binKL_zero hq0 hq1'
    simp only [zero_sub, neg_sq, zero_mul, zero_add, sub_zero, one_mul, one_div, log_inv]
    linarith
  rcases hp1.eq_or_lt with e | hp1'
  · subst e
    have hq0' := h0 hp0'
    have := binKL_zero (q := 1 - q) (by linarith) (by linarith)
    rw [sub_sub_cancel] at this
    simp only [sub_self, zero_mul, add_zero, one_div, log_inv, one_mul]
    nlinarith
  exact binKL_interior hp0' hp1' (h0 hp0') (by linarith [h1 (by linarith)])

variable {α : Type*} [Fintype α]

/-- **Theorem** (Pinsker's inequality, `Δ(P, Q)² ≤ D(P‖Q)/2`). -/
theorem tvDist_sq_le_klDiv_half {P Q : α → ℝ} (hP : IsDist P) (hQ : IsDist Q)
    (hPQ : AbsCont P Q) : tvDist P Q ^ 2 ≤ klDiv P Q / 2 := by
  classical
  let S : Finset α := univ.filter fun x => Q x ≤ P x
  set a := ∑ x ∈ S, P x
  set b := ∑ x ∈ S, Q x
  have hSc : ∀ F : α → ℝ, ∑ x ∈ Sᶜ, F x = ∑ x, F x - ∑ x ∈ S, F x := fun F => by
    rw [eq_sub_iff_add_eq, add_comm, sum_add_sum_compl]
  have hPc : ∑ x ∈ Sᶜ, P x = 1 - a := by rw [hSc, hP.2]
  have hQc : ∑ x ∈ Sᶜ, Q x = 1 - b := by rw [hSc, hQ.2]
  -- `Δ = a − b`
  have htv : tvDist P Q = a - b := by
    have h1 : ∑ x, |P x - Q x| = ∑ x ∈ S, (P x - Q x) + ∑ x ∈ Sᶜ, (Q x - P x) := by
      rw [← sum_add_sum_compl S]
      congr 1
      · exact sum_congr rfl fun x hx => abs_of_nonneg (by simp [S] at hx; linarith)
      · exact sum_congr rfl fun x hx => by
          simp [S] at hx; rw [abs_of_neg (by linarith)]; ring
    rw [tvDist, h1, sum_sub_distrib, sum_sub_distrib, hPc, hQc]; ring
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hP.1 x
  have hb0 : 0 ≤ b := sum_nonneg fun x _ => hQ.1 x
  have ha1 : a ≤ 1 := by have := sum_nonneg fun x (_ : x ∈ Sᶜ) => hP.1 x; linarith
  have hb1 : b ≤ 1 := by have := sum_nonneg fun x (_ : x ∈ Sᶜ) => hQ.1 x; linarith
  have hab : 0 < a → 0 < b := fun h => by
    obtain ⟨y, hy, hpy⟩ : ∃ y ∈ S, 0 < P y := by
      by_contra hc; push_neg at hc; linarith [sum_nonpos hc]
    exact lt_of_lt_of_le (hPQ y hpy) (single_le_sum (fun x _ => hQ.1 x) hy)
  have hab' : 0 < 1 - a → 0 < 1 - b := fun h => by
    rw [← hPc] at h; rw [← hQc]
    obtain ⟨y, hy, hpy⟩ : ∃ y ∈ Sᶜ, 0 < P y := by
      by_contra hc; push_neg at hc; linarith [sum_nonpos hc]
    exact lt_of_lt_of_le (hPQ y hpy) (single_le_sum (fun x _ => hQ.1 x) hy)
  have hbin := binKL_ge ha0 ha1 hb0 hb1 hab hab'
  have hl1 := logSum S hP.1 hQ.1 hPQ
  have hl2 := logSum Sᶜ hP.1 hQ.1 hPQ
  rw [hPc, hQc] at hl2
  have hkl : klDiv P Q = ∑ x ∈ S, P x * log (P x / Q x) + ∑ x ∈ Sᶜ, P x * log (P x / Q x) := by
    rw [klDiv, sum_add_sum_compl]
  rw [htv, hkl]
  linarith

end FheSchemes.FiniteDist
