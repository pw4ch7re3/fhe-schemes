/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Error variance-minimizing approximation ([LLKKNK22, §4.4–5.1, Theorems 1–2])

[LLKKNK22, Eq. 3] choose the coefficients `c` of `p = Σ c_i φ_i` to minimize

  `J(c) = Var[p(T) − f(T)] + Σ_i w_i c_i²`,

where the weights `w_i` are the variances of the basis errors (§4.3), and show

* **Theorem 1**: the minimizer solves the linear system `(T + W)c = y` with
  `T_{ij} = E[φ_i φ_j]`, `y_j = E[f φ_j]` (Eq. 4), hence is found in polynomial time;
* **Theorem 2**: if `Pr_T` is even, `f` is odd and `φ_i` has the parity of `i`, the minimizer is
  odd (only odd-index coefficients survive).

We work with a finitely supported distribution `Pr_T` (a `Finset S` with weights `P ≥ 0`); the
paper notes that "the integral can be directly calculated or approximated by the sum of
discretized values" (§4.4). `E[e²]` is used as the variance, which is how [LLKKNK22] use it once
`E[e] = 0` (true in the setting of Theorem 2). The weights are `w_i = Var(e_basis,i)` (§4.3);
`finVar_pos` shows they are positive for any basis error that is not almost surely constant, and
`theorem1_var` states Theorem 1 with that choice. Positivity is what makes the paper's minimizer
unique.

Main results: `J_add` (exact expansion around `c`), `isMin_of_normal`, `eq_of_normal_of_le`
(uniqueness), `exists_normal` (existence via injectivity of `T + W`), `normal_iff_mulVec`
(the system of Eq. 4), `theorem1`, and `theorem2_odd`.
-/

namespace FheSchemes.Approx.VarMin

open Finset

variable {n : ℕ}

/-- The data of [LLKKNK22, Eq. 3]: support `S` and weights `P` of `Pr_T`, target `f`, basis `φ`,
basis-error weights `w`. -/
structure Problem (n : ℕ) where
  S : Finset ℝ
  P : ℝ → ℝ
  f : ℝ → ℝ
  φ : Fin n → ℝ → ℝ
  w : Fin n → ℝ

variable (Q : Problem n)

/-- `p(t) = Σ_i c_i φ_i(t)`. -/
def eval (c : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, c i * Q.φ i t

/-- **Definition** ([LLKKNK22, Eq. 3]): `J(c) = E[(f − p)²] + Σ w_i c_i²`. -/
def J (c : Fin n → ℝ) : ℝ :=
  ∑ t ∈ Q.S, Q.P t * (Q.f t - eval Q c t) ^ 2 + ∑ i, Q.w i * c i ^ 2

/-- The quadratic form `dᵀ(T + W)d = E[(Σ d_i φ_i)²] + Σ w_i d_i²`. -/
def quad (d : Fin n → ℝ) : ℝ :=
  ∑ t ∈ Q.S, Q.P t * eval Q d t ^ 2 + ∑ i, Q.w i * d i ^ 2

/-- Normal equations `∂J/∂c_j = 0`: `E[φ_j (f − p)] = w_j c_j`. -/
def Normal (c : Fin n → ℝ) : Prop :=
  ∀ j, ∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) = Q.w j * c j

lemma eval_add (c d : Fin n → ℝ) (t : ℝ) : eval Q (c + d) t = eval Q c t + eval Q d t := by
  simp [eval, add_mul, sum_add_distrib]

/-- **Lemma** (exact expansion): `J(c + d) = J(c) − 2 Σ_j d_j (E[φ_j(f − p_c)] − w_j c_j) + quad d`. -/
theorem J_add (c d : Fin n → ℝ) :
    J Q (c + d) = J Q c -
      2 * ∑ j, d j * (∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) - Q.w j * c j) +
        quad Q d := by
  have hswap : ∑ j, d j * ∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) =
      ∑ t ∈ Q.S, Q.P t * (Q.f t - eval Q c t) * eval Q d t := by
    simp only [mul_sum, eval]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring
  have h1 : ∑ t ∈ Q.S, Q.P t * (Q.f t - eval Q (c + d) t) ^ 2 =
      ∑ t ∈ Q.S, Q.P t * (Q.f t - eval Q c t) ^ 2 -
        2 * ∑ t ∈ Q.S, Q.P t * (Q.f t - eval Q c t) * eval Q d t +
          ∑ t ∈ Q.S, Q.P t * eval Q d t ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [eval_add]; ring
  have h2 : ∑ i, Q.w i * (c + d) i ^ 2 =
      ∑ i, Q.w i * c i ^ 2 + 2 * ∑ j, d j * (Q.w j * c j) + ∑ i, Q.w i * d i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]; ring
  have h3 : ∑ j, d j * (∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) - Q.w j * c j) =
      ∑ j, d j * ∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) -
        ∑ j, d j * (Q.w j * c j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [J, J, quad, h1, h2, h3, hswap]
  ring

variable {Q}

lemma quad_nonneg (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 ≤ Q.w i) (d : Fin n → ℝ) :
    0 ≤ quad Q d :=
  add_nonneg (sum_nonneg fun t ht => mul_nonneg (hP t ht) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))

lemma quad_pos (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 < Q.w i) {d : Fin n → ℝ} (hd : d ≠ 0) :
    0 < quad Q d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h; push Not at h; exact hd (funext h)
  refine add_pos_of_nonneg_of_pos (sum_nonneg fun t ht => mul_nonneg (hP t ht) (sq_nonneg _)) ?_
  exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hw i) (by positivity)⟩

/-- A solution of the normal equations minimizes `J`. -/
theorem isMin_of_normal (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 ≤ Q.w i) {c : Fin n → ℝ}
    (hc : Normal Q c) (c' : Fin n → ℝ) : J Q c ≤ J Q c' := by
  have := J_add Q c (c' - c)
  rw [add_sub_cancel] at this
  rw [this, sum_eq_zero fun j _ => by rw [hc j, sub_self, mul_zero], mul_zero, sub_zero]
  linarith [quad_nonneg hP hw (c' - c)]

/-- Uniqueness: with `w_i > 0`, any `c'` with `J c' ≤ J c` equals the normal solution `c`. -/
theorem eq_of_normal_of_le (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 < Q.w i) {c c' : Fin n → ℝ}
    (hc : Normal Q c) (hle : J Q c' ≤ J Q c) : c' = c := by
  by_contra hne
  have := J_add Q c (c' - c)
  rw [add_sub_cancel] at this
  rw [this, sum_eq_zero fun j _ => by rw [hc j, sub_self, mul_zero], mul_zero, sub_zero] at hle
  linarith [quad_pos hP hw (sub_ne_zero.2 hne)]

/-- The matrix `T + W` of [LLKKNK22, Eq. 4]. -/
def gram (Q : Problem n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ t ∈ Q.S, Q.P t * Q.φ i t * Q.φ j t + if i = j then Q.w i else 0

/-- The vector `y` of [LLKKNK22, Eq. 4]. -/
def rhs (Q : Problem n) : Fin n → ℝ := fun j => ∑ t ∈ Q.S, Q.P t * Q.f t * Q.φ j t

lemma gram_mulVec (c : Fin n → ℝ) (j : Fin n) :
    (gram Q).mulVec c j = ∑ t ∈ Q.S, Q.P t * Q.φ j t * eval Q c t + Q.w j * c j := by
  simp only [Matrix.mulVec, dotProduct, gram, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte, eval, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

/-- The normal equations are the linear system `(T + W)c = y` of [LLKKNK22, Eq. 4]. -/
theorem normal_iff_mulVec (c : Fin n → ℝ) : Normal Q c ↔ (gram Q).mulVec c = rhs Q := by
  have key : ∀ j, ∑ t ∈ Q.S, Q.P t * Q.φ j t * (Q.f t - eval Q c t) =
      rhs Q j - ∑ t ∈ Q.S, Q.P t * Q.φ j t * eval Q c t := by
    intro j; rw [rhs, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
  constructor
  · intro h; funext j; rw [gram_mulVec]; have := h j; rw [key] at this; linarith
  · intro h j; have := congrFun h j; rw [gram_mulVec] at this; rw [key]; linarith

/-- `dᵀ(T + W)d = quad d`. -/
lemma dot_gram_mulVec (d : Fin n → ℝ) : d ⬝ᵥ (gram Q).mulVec d = quad Q d := by
  simp only [dotProduct, gram_mulVec, mul_add, sum_add_distrib, quad]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have h : ∀ j, d j * (Q.P t * Q.φ j t * eval Q d t) = (Q.P t * eval Q d t) * (d j * Q.φ j t) :=
      fun j => by ring
    simp_rw [h]
    rw [← mul_sum, ← eval]
    ring
  · exact sum_congr rfl fun i _ => by ring

/-- Existence: `T + W` is injective (positive definite), hence the system is solvable. -/
theorem exists_normal (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 < Q.w i) :
    ∃ c, Normal Q c := by
  have hinj : Function.Injective (gram Q).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    by_contra hne
    have h0 : d ⬝ᵥ (gram Q).mulVec d = 0 := by
      rw [show (gram Q).mulVec d = 0 from hd, dotProduct_zero]
    rw [dot_gram_mulVec] at h0
    exact (quad_pos hP hw hne).ne' h0
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) (rhs Q)
  exact ⟨c, (normal_iff_mulVec c).2 hc⟩

/-- **Theorem 1** ([LLKKNK22]): `J` has a unique minimizer, and it is the solution of
`(T + W)c = y` (Eq. 4). -/
theorem theorem1 (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 < Q.w i) :
    ∃! c, ∀ c', J Q c ≤ J Q c' ∧ ((gram Q).mulVec c = rhs Q) := by
  obtain ⟨c, hc⟩ := exists_normal hP hw
  refine ⟨c, fun c' => ⟨isMin_of_normal hP (fun i => (hw i).le) hc c', (normal_iff_mulVec c).1 hc⟩,
    fun c'' h => ?_⟩
  exact eq_of_normal_of_le hP hw hc (h c).1

/-- The reflected coefficients of `−p(−t)` when `φ_i` has the parity of `i`. -/
def reflect (c : Fin n → ℝ) : Fin n → ℝ := fun i => -((-1) ^ (i : ℕ) * c i)

/-- **Theorem 2** ([LLKKNK22]): if `Pr_T` is even (`S = −S`, `P(−t) = P(t)`), `f` is odd on `S` and
`φ_i(−t) = (−1)^i φ_i(t)`, then the minimizer has `c_i = 0` for every even `i`. -/
theorem theorem2_odd (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (hw : ∀ i, 0 < Q.w i)
    (hS : ∀ t ∈ Q.S, -t ∈ Q.S) (hPe : ∀ t, Q.P (-t) = Q.P t) (hf : ∀ t ∈ Q.S, Q.f (-t) = -Q.f t)
    (hφ : ∀ i t, Q.φ i (-t) = (-1) ^ (i : ℕ) * Q.φ i t) {c : Fin n → ℝ}
    (hmin : ∀ c', J Q c ≤ J Q c') : ∀ i : Fin n, Even (i : ℕ) → c i = 0 := by
  -- `J (reflect c) = J c`
  have heval : ∀ t, eval Q (reflect c) t = -eval Q c (-t) := by
    intro t
    simp only [eval, reflect, hφ, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hJ : J Q (reflect c) = J Q c := by
    rw [J, J]
    congr 1
    · have himg : Q.S.image (fun t => -t) = Q.S := by
        apply subset_antisymm
        · intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.1 hx; exact hS t ht
        · intro x hx; exact mem_image.2 ⟨-x, hS x hx, neg_neg x⟩
      conv_rhs => rw [← himg]
      rw [sum_image fun a _ b _ h => neg_injective h]
      refine sum_congr rfl fun t ht => ?_
      rw [heval, hPe, hf t ht]; ring
    · refine sum_congr rfl fun i _ => ?_
      simp only [reflect]
      have : (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; simp
      linear_combination (Q.w i * c i ^ 2) * this
  obtain ⟨c₀, hc₀⟩ := exists_normal hP hw
  have h1 : c = c₀ := eq_of_normal_of_le hP hw hc₀ (hmin c₀)
  have h2 : reflect c = c₀ := eq_of_normal_of_le hP hw hc₀ (hJ ▸ hmin c₀)
  intro i hi
  have := congrFun (h2.trans h1.symm) i
  simp only [reflect, hi.neg_one_pow, one_mul] at this
  linarith

/-! ### The weights are variances, hence positive

[LLKKNK22, §4.3]: "`w_i` in (1) corresponds to `Var(e_basis,i)`", the variance of the basis error,
which contains (at least) a rescaling error ([LLKKNK22, §5.3, Lemma 1]). For a finitely supported
error distribution the variance is positive as soon as the error is not almost surely constant. -/

/-- The variance `Σ_x Q(x)(x − μ)²`, `μ = Σ_x Q(x) x`, of a finitely supported distribution. -/
def finVar (A : Finset ℝ) (Q : ℝ → ℝ) : ℝ :=
  ∑ x ∈ A, Q x * (x - ∑ y ∈ A, Q y * y) ^ 2

/-- **Lemma.** A distribution with non-negative weights that gives positive mass to two distinct
values has positive variance. -/
theorem finVar_pos {A : Finset ℝ} {Q : ℝ → ℝ} (hQ : ∀ x ∈ A, 0 ≤ Q x) {a b : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hQa : 0 < Q a) (hQb : 0 < Q b) :
    0 < finVar A Q := by
  set μ := ∑ y ∈ A, Q y * y
  have hnn : ∀ x ∈ A, 0 ≤ Q x * (x - μ) ^ 2 := fun x hx => mul_nonneg (hQ x hx) (sq_nonneg _)
  by_cases h : a = μ
  · have hb' : b - μ ≠ 0 := by rw [← h]; exact sub_ne_zero.2 (Ne.symm hab)
    exact lt_of_lt_of_le (mul_pos hQb (by positivity))
      (single_le_sum (f := fun x => Q x * (x - μ) ^ 2) hnn hb)
  · have ha' : a - μ ≠ 0 := sub_ne_zero.2 h
    exact lt_of_lt_of_le (mul_pos hQa (by positivity))
      (single_le_sum (f := fun x => Q x * (x - μ) ^ 2) hnn ha)

/-- **[LLKKNK22, Theorem 1]** with `w_i = Var(e_basis,i)` (§4.3): if each basis error is a
finitely supported, not almost surely constant random variable, the weights are positive and
`J` has a unique minimizer solving Eq. (4). -/
theorem theorem1_var (hP : ∀ t ∈ Q.S, 0 ≤ Q.P t) (A : Fin n → Finset ℝ) (E : Fin n → ℝ → ℝ)
    (hE : ∀ i, ∀ x ∈ A i, 0 ≤ E i x) (hwv : ∀ i, Q.w i = finVar (A i) (E i))
    (hnc : ∀ i, ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b ∧ 0 < E i a ∧ 0 < E i b) :
    ∃! c, ∀ c', J Q c ≤ J Q c' ∧ ((gram Q).mulVec c = rhs Q) := by
  refine theorem1 hP fun i => ?_
  obtain ⟨a, ha, b, hb, hab, hQa, hQb⟩ := hnc i
  rw [hwv i]
  exact finVar_pos (hE i) ha hb hab hQa hQb

end FheSchemes.Approx.VarMin
