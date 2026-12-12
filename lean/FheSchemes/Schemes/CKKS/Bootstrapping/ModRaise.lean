/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Defs
import FheSchemes.Common.CoeffBound

/-!
# Modulus raising and the bound on `I` ([CHKKS18, §5.1, §5.3])

[CHKKS18, §5.1] (ModRaise): for a ciphertext `ct` modulo `q` with `m = [⟨ct, sk⟩]_q`, the
inner product over the integers is `t = ⟨ct, sk⟩ = qI + m` with `‖I‖_∞ < K`, and `ct` read
modulo `Q₀ ≫ q` is an encryption of `t` since `[⟨ct, sk⟩]_{Q₀} = t`.
[CHKKS18, §5.3]: "each coefficient of `⟨ct, sk⟩ = c₀ + c₁s` can be considered to be the sum of
`(h + 1)` elements in `ℤ_q`, which is bounded by `(q/2)(h + 1)`. Hence all the coefficient of
`I(X) = ⌊(1/q)⟨ct, sk⟩⌉` is bounded by `(h + 1)/2`."

We take `I = (t − [t]_q)/q` coefficientwise, with the centered representative
`[t]_q ∈ (−q/2, q/2]` of the repository, and prove (with `‖s‖₁ ≤ h`, e.g. ternary of weight `h`)

* `abs_phase_coeff_le`: `2|t_i| ≤ (h + 1)q`;
* `two_mul_abs_modRaiseI_le`: `2|I_i| ≤ h + 2`, and `2|I_i| ≤ h + 1` when `q` is odd;
* `centered_phase_coeff`: `[t_i]_{Q₀} = t_i` when `(h + 1)q < Q₀` (ModRaise is exact).

The paper's `(h + 1)/2` needs the extra `1/2` when `q` is even: the coefficient `q/2` of `ℤ_q`
can make `t_i = −(2k + 1)q/2`, whose centered residue is `+q/2`, so `I_i = −(k + 1)`.
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical Finset

variable {N : ℕ} [NeZero N]

lemma mul_abs_negShift_le {y : Fin N → ℤ} {D B : ℤ} (hy : ∀ j, D * |y j| ≤ B) (k : Fin N) :
    D * |negShift y k| ≤ B := by
  unfold negShift; split_ifs <;> simp [abs_neg, hy]

lemma mul_abs_negShift_iterate_le {y : Fin N → ℤ} {D B : ℤ} (hy : ∀ j, D * |y j| ≤ B)
    (i : ℕ) (k : Fin N) : D * |negShift^[i] y k| ≤ B := by
  induction i generalizing k with
  | zero => exact hy k
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact mul_abs_negShift_le ih k

/-- **Lemma** (`D·|(x·y)_k| ≤ ‖x‖₁ · B` when `D·|y_j| ≤ B`, in `ℤ[X]/(X^N+1)`). -/
lemma mul_abs_negConv_le_l1 {x y : Fin N → ℤ} {D B : ℤ} (hD : 0 ≤ D)
    (hy : ∀ j, D * |y j| ≤ B) (k : Fin N) :
    D * |negConv x y k| ≤ (∑ i, |x i|) * B := by
  unfold negConv
  rw [Finset.sum_apply, sum_mul]
  calc D * |∑ i : Fin N, (x i • negShift^[i] y) k|
      ≤ D * ∑ i : Fin N, |(x i • negShift^[i] y) k| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hD
    _ = ∑ i : Fin N, |x i| * (D * |negShift^[i] y k|) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]; ring
    _ ≤ ∑ i : Fin N, |x i| * B := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (mul_abs_negShift_iterate_le hy i k) (abs_nonneg _)

/-- **Definition** (`I = (t − [t]_q)/q` coefficientwise, [CHKKS18, §5.1]). -/
noncomputable def modRaiseI (q : ℕ) (t : Fin N → ℤ) : Fin N → ℤ :=
  fun i => (t i - centered ((t i : ZMod q))) / q

lemma modRaiseI_spec (q : ℕ) (t : Fin N → ℤ) (i : Fin N) :
    t i = q * modRaiseI q t i + centered ((t i : ZMod q)) := by
  have : (q : ℤ) ∣ t i - centered ((t i : ZMod q)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  obtain ⟨d, hd⟩ := this
  rcases eq_or_ne (q : ℤ) 0 with hq | hq
  · rw [hq, zero_mul, sub_eq_zero] at hd; rw [hq, zero_mul, zero_add]; exact hd
  · simp only [modRaiseI, hd, Int.mul_ediv_cancel_left _ hq]; linarith

/-- **Lemma** ([CHKKS18, §5.3]): `2|⟨ct, sk⟩_i| ≤ (h + 1)q` for `‖S‖₁ ≤ h`. -/
theorem abs_phase_coeff_le {q : ℕ} [NeZero q] (S : NegacyclicRing ℤ N) (c : Ct q N) {h : ℤ}
    (hS : ∑ i, |coeff S i| ≤ h) (i : Fin N) :
    2 * |coeff (phaseZ S c) i| ≤ (h + 1) * q := by
  have hc : ∀ (x : Rq q N) j, 2 * |coeff (liftZ x) j| ≤ q := fun x j => by
    rw [IntLift.coeff_liftZ]
    obtain ⟨h1, h2⟩ := centered_mul_two_mem_Ioc (coeff x j)
    rcases abs_cases (centered (coeff x j)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hcoeff : coeff (phaseZ S c) i =
      coeff (liftZ c.c0) i + negConv (coeff S) (coeff (liftZ c.c1)) i := by
    rw [phaseZ, map_add, mul_comm, CoeffLe.coeff_mul]; rfl
  have hS0 : 0 ≤ ∑ i, |coeff S i| := sum_nonneg fun _ _ => abs_nonneg _
  have hconv : 2 * |negConv (coeff S) (coeff (liftZ c.c1)) i| ≤ h * q := by
    have := mul_abs_negConv_le_l1 (x := coeff S) (D := 2) (B := q) (by norm_num)
      (fun j => hc c.c1 j) i
    nlinarith [Nat.cast_nonneg (α := ℤ) q]
  rw [hcoeff]
  have h0 := hc c.c0 i
  calc 2 * |coeff (liftZ c.c0) i + negConv (coeff S) (coeff (liftZ c.c1)) i|
      ≤ 2 * |coeff (liftZ c.c0) i| + 2 * |negConv (coeff S) (coeff (liftZ c.c1)) i| := by
        linarith [abs_add_le (coeff (liftZ c.c0) i) (negConv (coeff S) (coeff (liftZ c.c1)) i)]
    _ ≤ q + h * q := add_le_add h0 hconv
    _ = (h + 1) * q := by ring

/-- **Theorem** ([CHKKS18, §5.3], bound on `I`; the paper states `(h + 1)/2`). -/
theorem two_mul_abs_modRaiseI_le {q : ℕ} [NeZero q] (S : NegacyclicRing ℤ N) (c : Ct q N)
    {h : ℤ} (hS : ∑ i, |coeff S i| ≤ h) (i : Fin N) :
    2 * |modRaiseI q (coeff (phaseZ S c)) i| ≤ h + 2 ∧
      (Odd q → 2 * |modRaiseI q (coeff (phaseZ S c)) i| ≤ h + 1) := by
  set t := coeff (phaseZ S c)
  set I := modRaiseI q t i
  set r := centered ((t i : ZMod q))
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht := abs_phase_coeff_le S c hS i
  have hspec := modRaiseI_spec q t i
  have hr := centered_mul_two_mem_Ioc ((t i : ZMod q))
  have hr' : 2 * |r| ≤ q := by
    obtain ⟨h1, h2⟩ := hr
    rcases abs_cases r with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  -- `2q|I| ≤ 2|t| + 2|r| ≤ (h + 2)q`
  have hI : 2 * q * |I| ≤ (h + 2) * q := by
    have : (q : ℤ) * I = t i - r := by linarith
    have h1 : |(q : ℤ) * I| ≤ |t i| + |r| := by rw [this]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos hq] at h1
    nlinarith
  refine ⟨by nlinarith, fun hodd => ?_⟩
  -- for odd `q`, `2|r| ≤ q − 1` and `2|c_j| ≤ q − 1`, so `2q|I| < (h + 2)q`
  obtain ⟨k, hk⟩ := hodd
  have hr'' : 2 * |r| ≤ q - 1 := by
    have : 2 * |r| ≠ q := by
      intro e; have : (2 : ℤ) ∣ q := ⟨|r|, e.symm⟩
      rw [hk] at this; push_cast at this; omega
    omega
  have hht : 2 * |t i| ≤ (h + 1) * q := ht
  have hlt : 2 * q * |I| < (h + 2) * q := by
    have : (q : ℤ) * I = t i - r := by linarith
    have h1 : |(q : ℤ) * I| ≤ |t i| + |r| := by rw [this]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos hq] at h1
    nlinarith
  have : 2 * |I| < h + 2 := by
    by_contra hc; push_neg at hc; nlinarith
  omega

/-- **Theorem** ([CHKKS18, §5.1], ModRaise): if `(h + 1)q < Q₀`, the phase reduced modulo `Q₀`
is the integer phase `t` itself. -/
theorem centered_phase_coeff {q Q₀ : ℕ} [NeZero q] [NeZero Q₀] (S : NegacyclicRing ℤ N)
    (c : Ct q N) {h : ℤ} (hS : ∑ i, |coeff S i| ≤ h) (hQ : (h + 1) * q < Q₀) (i : Fin N) :
    centered (((coeff (phaseZ S c) i : ℤ) : ZMod Q₀)) = coeff (phaseZ S c) i :=
  centered_intCast_of_small ((abs_phase_coeff_le S c hS i).trans_lt hQ)

end FheSchemes.CKKS.Bootstrapping
