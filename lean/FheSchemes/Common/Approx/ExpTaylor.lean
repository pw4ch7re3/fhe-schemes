/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Taylor approximation of `exp(iy)` ([CHKKS18, §3.2])

[CHKKS18, §3.2] start the evaluation of the complex exponential from its Taylor polynomial of
degree `d₀` and bound the error "from the Taylor remainder theorem" by `|y|^{d₀+1}/(d₀+1)!`.
For complex-valued functions the Lagrange form of the remainder does not apply directly; we
prove the bound by induction on the degree, since `R_{n+1}' = i·R_n` for
`R_n(y) = exp(iy) − Σ_{k<n} (iy)^k/k!`, and the fencing (mean value) inequality.

* `expTaylor n z = Σ_{k<n} z^k/k!` (degree `n − 1`);
* `norm_exp_mul_I_sub_expTaylor`: `‖exp(iy) − expTaylor n (iy)‖ ≤ |y|^n/n!`.
-/

namespace FheSchemes.Approx

open Complex Finset

/-- **Definition** (Taylor polynomial of `exp` with `n` terms, degree `n − 1`). -/
noncomputable def expTaylor (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range n, z ^ k / (k.factorial : ℂ)

/-- The remainder `R_n(y) = exp(iy) − expTaylor n (iy)`. -/
noncomputable def expRem (n : ℕ) (y : ℝ) : ℂ := exp (y * I) - expTaylor n (y * I)

lemma hasDerivAt_ofReal_mul_I (s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
  simpa using ((hasDerivAt_id s).ofReal_comp).mul_const I

lemma hasDerivAt_expTaylor (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => expTaylor (n + 1) (s * I)) (I * expTaylor n (s * I)) s := by
  induction n with
  | zero =>
    simp only [expTaylor, zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, range_zero, sum_empty, mul_zero]
    exact hasDerivAt_const s 1
  | succ n ih =>
    have hterm : HasDerivAt (fun s : ℝ => ((s : ℂ) * I) ^ (n + 1) / ((n + 1).factorial : ℂ))
        (I * (((s : ℂ) * I) ^ n / (n.factorial : ℂ))) s := by
      have := ((hasDerivAt_ofReal_mul_I s).pow (n + 1)).div_const ((n + 1).factorial : ℂ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
    have := ih.add hterm
    convert this using 1
    · funext s; simp only [expTaylor, sum_range_succ, Pi.add_apply]
    · simp only [expTaylor, sum_range_succ]; ring

lemma hasDerivAt_expRem (n : ℕ) (s : ℝ) :
    HasDerivAt (expRem (n + 1)) (I * expRem n s) s := by
  have he : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I)) (exp ((s : ℂ) * I) * I) s :=
    (hasDerivAt_ofReal_mul_I s).cexp
  have := he.sub (hasDerivAt_expTaylor n s)
  convert this using 1
  · funext s; rfl
  · simp only [expRem]; ring

lemma expRem_zero (n : ℕ) : expRem (n + 1) 0 = 0 := by
  simp [expRem, expTaylor, sum_range_succ', zero_pow]

lemma expRem_neg (n : ℕ) (y : ℝ) : expRem n (-y) = (starRingEnd ℂ) (expRem n y) := by
  have h : ((-y : ℝ) : ℂ) * I = (starRingEnd ℂ) ((y : ℂ) * I) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [expRem, expTaylor, h, map_sub, map_sum, map_div₀, map_pow, ← Complex.exp_conj,
    map_natCast]

lemma norm_expRem_of_nonneg : ∀ (n : ℕ) {y : ℝ}, 0 ≤ y → ‖expRem n y‖ ≤ y ^ n / n.factorial
  | 0, y, _ => by simp [expRem, expTaylor, Complex.norm_exp_ofReal_mul_I]
  | n + 1, y, hy => by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (f := expRem (n + 1)) (f' := fun x => I * expRem n x)
      (B := fun x => x ^ (n + 1) / (n + 1).factorial) (B' := fun x => x ^ n / n.factorial)
      (fun x _ => (hasDerivAt_expRem n x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_expRem n x).hasDerivWithinAt)
      (by rw [expRem_zero]; simp)
      (fun x => by
        have := ((hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ))
        convert this using 1
        rw [Nat.factorial_succ]; push_cast
        have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        field_simp)
      (fun x hx => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_expRem_of_nonneg n hx.1)
      ⟨hy, le_rfl⟩
    simpa using this

/-- **Theorem** (Taylor remainder for `exp(iy)`, [CHKKS18, §3.2]). -/
theorem norm_exp_mul_I_sub_expTaylor (n : ℕ) (y : ℝ) :
    ‖exp (y * I) - expTaylor n (y * I)‖ ≤ |y| ^ n / n.factorial := by
  change ‖expRem n y‖ ≤ _
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact norm_expRem_of_nonneg n hy
  · have := norm_expRem_of_nonneg n (neg_nonneg.2 hy)
    rw [expRem_neg, Complex.norm_conj] at this
    rwa [abs_of_nonpos hy]

end FheSchemes.Approx
