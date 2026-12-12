/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Size of an integer polynomial evaluated at small integers

[DGHV10, §3.2, Lemma 3.5]: an integer circuit computes a multivariate polynomial `f`; if its
inputs have absolute value at most `B ≥ 1` then its output has absolute value at most
`|f⃗| · B^d`, where `|f⃗|` is the `ℓ₁` norm of the coefficient vector of `f` and `d` is its
(total) degree. The paper uses this to bound noise growth ("By the triangle inequality ...").

This is plain arithmetic, independent of any scheme, so it lives in `Common`.
-/

namespace FheSchemes.MvPoly

open MvPolynomial Finset

variable {σ : Type*}

/-- **Definition** (`|f⃗|`, the `ℓ₁` norm of the coefficient vector, [DGHV10, Lemma 3.5]). -/
def l1 (f : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ f.support, (f.coeff m).natAbs

/-- A monomial in inputs of size `≤ B` (with `B ≥ 1`) has size `≤ B^d` once its degree is
at most `d`. -/
lemma abs_monomial_le (x : σ → ℤ) {B : ℝ} (hB : 1 ≤ B) (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (m : σ →₀ ℕ) {d : ℕ} (hd : (m.sum fun _ e => e) ≤ d) :
    |((m.prod fun i e => x i ^ e : ℤ) : ℝ)| ≤ B ^ d := by
  rw [Finsupp.prod, Int.cast_prod, abs_prod]
  calc ∏ i ∈ m.support, |((x i ^ m i : ℤ) : ℝ)|
      ≤ ∏ i ∈ m.support, B ^ m i := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [Int.cast_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = B ^ (m.sum fun _ e => e) := by rw [Finsupp.sum, prod_pow_eq_pow_sum]
    _ ≤ B ^ d := pow_le_pow_right₀ hB hd

/-- **Lemma** ([DGHV10, §3.2], the bound behind Lemma 3.5). If every input satisfies
`|x_i| ≤ B` with `B ≥ 1`, then `|f(x)| ≤ |f⃗| · B^{deg f}`. -/
theorem abs_eval_le (f : MvPolynomial σ ℤ) (x : σ → ℤ) {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ i, |(x i : ℝ)| ≤ B) :
    |((eval x f : ℤ) : ℝ)| ≤ (l1 f : ℝ) * B ^ f.totalDegree := by
  rw [eval_eq, Int.cast_sum, l1, Nat.cast_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := abs_monomial_le x hB hx m (le_totalDegree hm)
  simpa [Finsupp.prod] using this

lemma one_le_l1_of_ne_zero {f : MvPolynomial σ ℤ} (hf : f ≠ 0) : 1 ≤ l1 f := by
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hf
  have hmem : m ∈ f.support := mem_support_iff.mpr hm
  calc 1 ≤ (f.coeff m).natAbs := Int.natAbs_pos.mpr hm
    _ ≤ l1 f := single_le_sum (f := fun m => (f.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hmem

lemma l1_zero : l1 (0 : MvPolynomial σ ℤ) = 0 := by simp [l1]

end FheSchemes.MvPoly
