/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ModSwitch.Correctness
import FheSchemes.Common.NegacyclicMul

/-!
# Modulus switching over `R = ℤ[X]/(X^N + 1)` ([BGV12, Lemma 4], general `d`)

[BGV12, Lemma 4] for a ring `R` of degree `d`: with `c' ← Scale(c, q, p, r)` entrywise on the
coefficients and `‖[⟨c, s⟩]_q‖ < q/2 - (q/p)·(r/2)·√d·γ(R)·ℓ₁^{(R)}(s)`,
`[⟨c', s⟩]_p = [⟨c, s⟩]_q mod r` and `‖[⟨c', s⟩]_p‖ ≤ (p/q)·‖[⟨c, s⟩]_q‖ + (r/2)·√d·γ(R)·ℓ₁^{(R)}(s)`.

We state it for `R = ℤ[X]/(X^N+1)` with the coefficient infinity norm, where the paper's
`√d·γ(R)` factor becomes the expansion factor `N` (`abs_negConv_le`) and `ℓ₁^{(R)}(s)`
becomes `Σ_j ‖s_j‖_∞`. Ring elements are integer coefficient vectors, products are
`negConv` (`= ofCoeffs` multiplication, `NegacyclicRing.ofCoeffs_mul`), and everything is an
integer statement: the `Scale` condition `|c' - (p/q)·c| ≤ r/2` is written
`2·|q·c' - p·c| ≤ q·r` (`isScale_iff`).

*Remark.* As in the `R = ℤ` case, the paper's strict `<` in the noise bound fails for
`s = 0`; we prove `≤`.
-/

namespace FheSchemes.ModSwitch

variable {N k : ℕ}

/-- The `Scale` condition without division. -/
lemma isScale_iff {n q p r : ℕ} (hq : 0 < q) (c c' : Fin n → ℤ) :
    IsScale q p r c c' ↔
      (∀ j, (r : ℤ) ∣ c' j - c j) ∧ ∀ j, 2 * |(q : ℤ) * c' j - p * c j| ≤ q * r := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  have e : ((c' j : ℝ) - p / q * c j) = ((q * c' j - p * c j : ℤ) : ℝ) / q := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hq', div_le_iff₀ hq']
  constructor <;> intro h
  · have : (2 * |((q * c' j - p * c j : ℤ) : ℝ)|) ≤ q * r := by linarith
    exact_mod_cast this
  · have : ((2 * |(q : ℤ) * c' j - p * c j| : ℤ) : ℝ) ≤ ((q * r : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢; linarith

/-- `negConv` is additive in its first argument. -/
lemma negConv_sub_left (x x' y : Fin N → ℤ) :
    negConv (x - x') y = negConv x y - negConv x' y := by
  simp [negConv, sub_smul, Finset.sum_sub_distrib]

lemma negConv_smul_left (a : ℤ) (x y : Fin N → ℤ) : negConv (a • x) y = a • negConv x y := by
  simp only [negConv, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- If `r` divides every coefficient of `x`, it divides every coefficient of `x·y`. -/
lemma dvd_negConv {r : ℤ} {x : Fin N → ℤ} (hx : ∀ i, r ∣ x i) (y : Fin N → ℤ) (i : Fin N) :
    r ∣ negConv x y i := by
  unfold negConv
  rw [Finset.sum_apply]
  exact Finset.dvd_sum fun j _ => by
    rw [Pi.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_left (hx j) _

/-- **Definition.** The inner product `⟨c, s⟩ = Σ_j c_j·s_j` in `ℤ[X]/(X^N+1)`, on coefficient
vectors. -/
def ip (c s : Fin k → Fin N → ℤ) : Fin N → ℤ := ∑ j, negConv (c j) (s j)

/-- **Theorem** ([BGV12, Lemma 4], `R = ℤ[X]/(X^N+1)`). Coefficient `i` of the switched
inner product is congruent to that of the original modulo `r` and is small. -/
theorem centered_scale_ip {q p r : ℕ} [NeZero q] [NeZero p] (hqp : (r : ℤ) ∣ (q : ℤ) - p)
    {c c' s : Fin k → Fin N → ℤ}
    (hdvd : ∀ j i, (r : ℤ) ∣ c' j i - c j i)
    (hscale : ∀ j i, 2 * |(q : ℤ) * c' j i - p * c j i| ≤ q * r)
    {S : Fin k → ℤ} (hs : ∀ j i, |s j i| ≤ S j) (i : Fin N)
    (hsmall : 2 * p * |centered ((ip c s i : ℤ) : ZMod q)| + q * r * N * ∑ j, S j < p * q) :
    (r : ℤ) ∣ centered ((ip c' s i : ℤ) : ZMod p) - centered ((ip c s i : ℤ) : ZMod q) ∧
      2 * q * |centered ((ip c' s i : ℤ) : ZMod p)|
        ≤ 2 * p * |centered ((ip c s i : ℤ) : ZMod q)| + q * r * N * ∑ j, S j := by
  set E := centered ((ip c s i : ℤ) : ZMod q) with hE
  have hq0 : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨K₀, hK⟩ := centered_eq_add_mul (q := q) (ip c s i)
  rw [← hE] at hK
  set K := -K₀
  set ep : ℤ := ip c' s i - K * p with hep
  -- `q·e_p = p·E + ⟨q c' - p c, s⟩_i`
  have hid : (q : ℤ) * ep = p * E + ∑ j, negConv ((q : ℤ) • c' j - (p : ℤ) • c j) (s j) i := by
    simp only [negConv_sub_left, negConv_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ j, negConv (c' j) (s j) i = ip c' s i := by simp [ip, Finset.sum_apply]
    have h2 : ∑ j, negConv (c j) (s j) i = ip c s i := by simp [ip, Finset.sum_apply]
    rw [h1, h2, hep]
    simp only [K]; linear_combination (-(p : ℤ)) * hK
  -- bound the error term
  have hterm : 2 * |∑ j, negConv ((q : ℤ) • c' j - (p : ℤ) • c j) (s j) i|
      ≤ q * r * N * ∑ j, S j := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    -- `2·|x·y| ≤ N·(2·max|x|)·max|y|` with `2·max|x| ≤ q r`
    have hx : ∀ l, |((2 : ℤ) • ((q : ℤ) • c' j - (p : ℤ) • c j)) l| ≤ q * r := by
      intro l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_two]
      exact hscale j l
    have := abs_negConv_le hx (hs j) i
    rw [negConv_smul_left] at this
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_two] at this
    linarith
  have hbound : 2 * q * |ep| ≤ 2 * p * |E| + q * r * N * ∑ j, S j := by
    have : 2 * |(q : ℤ) * ep| ≤ 2 * (p * |E|) + q * r * N * ∑ j, S j := by
      rw [hid]
      have := abs_add_le (p * E) (∑ j, negConv ((q : ℤ) • c' j - (p : ℤ) • c j) (s j) i)
      rw [abs_mul (p : ℤ) E, abs_of_pos hp0] at this
      linarith
    rw [abs_mul, abs_of_pos hq0] at this
    linarith
  have hcent : centered ((ip c' s i : ℤ) : ZMod p) = ep := by
    have : ((ip c' s i : ℤ) : ZMod p) = ((ep : ℤ) : ZMod p) := by simp [hep]
    rw [this]
    refine centered_intCast_of_small ?_
    -- `2 q |e_p| < p q`
    have h : 2 * q * |ep| < p * q := lt_of_le_of_lt hbound hsmall
    have : q * (2 * |ep|) < q * p := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left this hq0.le
  refine ⟨?_, by rw [hcent]; exact hbound⟩
  rw [hcent]
  have : ep - E = ∑ j, negConv (c' j - c j) (s j) i + K * ((q : ℤ) - p) := by
    simp only [negConv_sub_left, Pi.sub_apply, Finset.sum_sub_distrib]
    have h1 : ∑ j, negConv (c' j) (s j) i = ip c' s i := by simp [ip, Finset.sum_apply]
    have h2 : ∑ j, negConv (c j) (s j) i = ip c s i := by simp [ip, Finset.sum_apply]
    rw [h1, h2, hep]
    simp only [K]; linear_combination (-1 : ℤ) * hK
  rw [this]
  exact dvd_add (Finset.dvd_sum fun j _ => dvd_negConv (fun l => by
    simpa using hdvd j l) _ _) (dvd_mul_of_dvd_right hqp _)

end FheSchemes.ModSwitch
