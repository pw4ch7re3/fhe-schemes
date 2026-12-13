/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.BertiniCore

/-!
# The generic plane restriction `χ` ([CM06, §3.2], [Kal95, §4])

For `f ∈ L[X₁,…,X_n]` (here `n = r + 1`, `X₁` is index `0`) and `ν ∈ Lⁿ`, `ω ∈ L^{n-1}`,
[CM06, §3.2] (after [Kal95, §4]) considers
`χ(X, Y, Z₂,…,Z_n) := f(X + ν₁, ω₂X + Z₂Y + ν₂, …, ω_nX + Z_nY + ν_n)`.
We build `χ` in `L[Z][Y][X]` as `aeval (gen ν ω) f` and prove the structural facts used in
[Kal95, proof of Theorem 5]:
* `Shape`: the `X^j Y^k`-coefficient has degree `≤ k` in the `Z`'s and vanishes unless
  `j + k ≤ deg f` (`shape_chi`);
* `χ(X, 0) = f(X + ν₁, ω₂X + ν₂, …)`, the restriction of `f` to a line (`lineRestr_chi`);
* the `X^δ`-coefficient of `χ` is the constant `ldcf_X χ(X, 0)` (`coeff_chi_top`).
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- `χ ∈ L[Z][Y][X]` has the shape of [Kal95, p. 20]: the `X^j Y^k`-coefficient has `Z`-degree
`≤ k`, and is zero unless `j + k ≤ d`. -/
def Shape (d : ℕ) (P : Polynomial (Polynomial (MvPolynomial (Fin r) L))) : Prop :=
  ∀ j k, ((P.coeff j).coeff k).totalDegree ≤ k ∧ ((P.coeff j).coeff k ≠ 0 → j + k ≤ d)

section Shape

variable {d e : ℕ} {P Q : Polynomial (Polynomial (MvPolynomial (Fin r) L))}

lemma Shape.mono (hP : Shape d P) (hde : d ≤ e) : Shape e P := fun j k ↦
  ⟨(hP j k).1, fun h ↦ ((hP j k).2 h).trans hde⟩

lemma shape_zero : Shape d (0 : Polynomial (Polynomial (MvPolynomial (Fin r) L))) :=
  fun j k ↦ by simp

lemma Shape.add (hP : Shape d P) (hQ : Shape d Q) : Shape d (P + Q) := by
  intro j k
  simp only [coeff_add]
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le (hP j k).1 (hQ j k).1), fun h ↦ ?_⟩
  by_cases h1 : (P.coeff j).coeff k = 0
  · rw [h1, zero_add] at h; exact (hQ j k).2 h
  · exact (hP j k).2 h1

lemma Shape.mul (hP : Shape d P) (hQ : Shape e Q) : Shape (d + e) (P * Q) := by
  intro j k
  rw [coeff_mul, finsetSum_coeff]
  simp only [coeff_mul]
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ MvPolynomial.totalDegree_finsetSum_le
    fun y hy ↦ ?_, fun h ↦ ?_⟩
  · have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := (hP x.1 y.1).1; have := (hQ x.2 y.2).1; omega
  · obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    have h1 := (hP x.1 y.1).2 (left_ne_zero_of_mul hy0)
    have h2 := (hQ x.2 y.2).2 (right_ne_zero_of_mul hy0)
    omega

lemma shape_one : Shape 0 (1 : Polynomial (Polynomial (MvPolynomial (Fin r) L))) := by
  intro j k
  simp only [coeff_one]
  split_ifs with h
  · rw [coeff_one]; split_ifs with h' <;> simp [h, h']
  · simp

lemma Shape.pow (hP : Shape d P) (n : ℕ) : Shape (d * n) (P ^ n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact shape_one
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hP

lemma shape_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial (Polynomial (MvPolynomial (Fin r) L))}
    (h : ∀ i ∈ s, Shape d (f i)) : Shape d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using shape_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma shape_C_C_C (a : L) :
    Shape 0 (C (C (MvPolynomial.C a)) : Polynomial (Polynomial (MvPolynomial (Fin r) L))) := by
  intro j k
  rw [coeff_C]
  split_ifs with h
  · rw [coeff_C]; split_ifs with h' <;> simp [h, h']
  · simp

lemma shape_X : Shape 1 (X : Polynomial (Polynomial (MvPolynomial (Fin r) L))) := by
  intro j k
  rw [coeff_X]
  split_ifs with h
  · rw [coeff_one]; split_ifs with h' <;> simp [h', ← h]
  · simp

lemma shape_C_ZY (i : Fin r) :
    Shape 1 (C (C (MvPolynomial.X i) * X) : Polynomial (Polynomial (MvPolynomial (Fin r) L))) := by
  intro j k
  rw [coeff_C]
  split_ifs with h
  · rw [coeff_C_mul_X]; split_ifs with h' <;> simp [h, h']
  · simp

/-- Products of shapes with total weight. -/
lemma shape_prod {ι : Type*} (s : Finset ι) (g : ι → Polynomial (Polynomial (MvPolynomial (Fin r) L)))
    (w : ι → ℕ) (h : ∀ i ∈ s, Shape (w i) (g i)) : Shape (∑ i ∈ s, w i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using shape_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Shape

/-- The substitution `X₁ ↦ X + ν₁`, `X_i ↦ ω_iX + Z_iY + ν_i` of [CM06, §3.2]. -/
noncomputable def gen (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    Fin (r + 1) → Polynomial (Polynomial (MvPolynomial (Fin r) L)) :=
  Fin.cases (X + C (C (MvPolynomial.C (ν 0))))
    (fun i ↦ C (C (MvPolynomial.C (ω i))) * X + C (C (MvPolynomial.X i) * X) +
      C (C (MvPolynomial.C (ν i.succ))))

/-- `χ(X, Y, Z) = f(X + ν₁, ω₂X + Z₂Y + ν₂, …, ω_nX + Z_nY + ν_n)` ([CM06, §3.2]). -/
noncomputable def chi (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    Polynomial (Polynomial (MvPolynomial (Fin r) L)) :=
  MvPolynomial.aeval (gen ν ω) f

lemma shape_gen (ν : Fin (r + 1) → L) (ω : Fin r → L) (i : Fin (r + 1)) :
    Shape 1 (gen ν ω i) := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [gen, Fin.cases_zero]
    exact shape_X.add ((shape_C_C_C _).mono (Nat.zero_le _))
  · have h1 : Shape 1 (C (C (MvPolynomial.C (ω i))) * X :
        Polynomial (Polynomial (MvPolynomial (Fin r) L))) := by
      have := (shape_C_C_C (r := r) (ω i)).mul shape_X
      rwa [zero_add] at this
    have h2 : Shape 1 (C (C (MvPolynomial.C (ν i.succ))) :
        Polynomial (Polynomial (MvPolynomial (Fin r) L))) :=
      (shape_C_C_C _).mono (Nat.zero_le _)
    have h3 := (h1.add (shape_C_ZY i)).add h2
    simpa only [gen, Fin.cases_succ] using h3

/-- **Shape of `χ`** ([Kal95, p. 20]: `deg_{z's}(ψ_k) ≤ k`; total `(X, Y)`-degree `≤ δ`). -/
theorem shape_chi (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L) (ω : Fin r → L) :
    Shape f.totalDegree (chi f ν ω) := by
  classical
  rw [chi, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine shape_sum _ fun s hs ↦ ?_
  have hterm : Shape (∑ i, s i) (∏ i, gen ν ω i ^ s i) := by
    have := shape_prod Finset.univ (fun i ↦ gen ν ω i ^ s i) (fun i ↦ 1 * s i)
      (fun i _ ↦ (shape_gen ν ω i).pow (s i))
    simp only [one_mul] at this
    exact this
  have hC : algebraMap L (Polynomial (Polynomial (MvPolynomial (Fin r) L))) (f.coeff s) =
      C (C (MvPolynomial.C (f.coeff s))) := by
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [hC]
  refine ((shape_C_C_C _).mul hterm).mono ?_
  rw [zero_add]
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma Shape.goodY {d : ℕ} {P : Polynomial (Polynomial (MvPolynomial (Fin r) L))} (hP : Shape d P)
    (j : ℕ) : GoodY (P.coeff j) := fun k ↦ (hP j k).1

lemma Shape.natDegree_coeff_add_le {d : ℕ} {P : Polynomial (Polynomial (MvPolynomial (Fin r) L))}
    (hP : Shape d P) (j : ℕ) (hj : P.coeff j ≠ 0) : (P.coeff j).natDegree + j ≤ d := by
  have := (hP j _).2 (mt leadingCoeff_eq_zero.mp hj)
  omega

lemma Shape.natDegree_le {d : ℕ} {P : Polynomial (Polynomial (MvPolynomial (Fin r) L))}
    (hP : Shape d P) : P.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  by_contra h
  have := hP.natDegree_coeff_add_le j h
  omega

/-- The `X^d`-coefficient of a shape-`d` polynomial is a constant of `L`. -/
lemma Shape.coeff_top {d : ℕ} {P : Polynomial (Polynomial (MvPolynomial (Fin r) L))}
    (hP : Shape d P) :
    P.coeff d = C (MvPolynomial.C (MvPolynomial.constantCoeff ((P.coeff d).coeff 0))) := by
  ext1; ext k : 1
  rw [coeff_C]
  split_ifs with hk
  · subst hk
    exact eq_C_of_totalDegree_zero (Nat.le_zero.mp (hP d 0).1)
  · by_contra h
    have := (hP d k).2 h
    omega

end FheSchemes.LangWeil
