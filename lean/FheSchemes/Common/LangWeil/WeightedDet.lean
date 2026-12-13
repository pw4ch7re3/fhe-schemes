/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Degree of a determinant with weighted entries

If the entries of a square matrix `M` over `R[X]` satisfy `deg M i j + r i ≤ c j` (whenever
`M i j ≠ 0`) for row weights `r` and column weights `c`, then
`deg (det M) ≤ Σ c − Σ r`. This is the standard degree count behind the bound
`deg_X Res_Y(f, g) ≤ deg f · deg g` for bivariate `f, g` (used for the plane Bézout bound in
the proof of [CM06, Lemma 2.2]).
-/

namespace FheSchemes.LangWeil

open Polynomial Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-- A product of polynomials whose nonzero factors obey the weights has degree
`≤ Σ c − Σ r`. -/
lemma natDegree_prod_perm_le (M : Matrix (Fin N) (Fin N) R[X]) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j ≠ 0 → (M i j).natDegree + r i ≤ c j) (σ : Equiv.Perm (Fin N)) :
    (∏ j, M (σ j) j).natDegree ≤ ∑ j, c j - ∑ i, r i := by
  by_cases hz : ∃ j, M (σ j) j = 0
  · obtain ⟨j, hj⟩ := hz
    have : ∏ k, M (σ k) k = 0 := Finset.prod_eq_zero (i := j) (Finset.mem_univ j) hj
    rw [this, natDegree_zero]; exact Nat.zero_le _
  · push Not at hz
    have h1 : (∏ j, M (σ j) j).natDegree ≤ ∑ j, (M (σ j) j).natDegree :=
      natDegree_prod_le _ _
    have h2 : ∑ j, ((M (σ j) j).natDegree + r (σ j)) ≤ ∑ j, c j :=
      sum_le_sum fun j _ ↦ h _ _ (hz j)
    rw [sum_add_distrib, Equiv.sum_comp σ r] at h2
    omega

/-- **Weighted degree bound for determinants**: `deg (det M) ≤ Σ_j c j − Σ_i r i`. -/
theorem natDegree_det_le (M : Matrix (Fin N) (Fin N) R[X]) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j ≠ 0 → (M i j).natDegree + r i ≤ c j) :
    M.det.natDegree ≤ ∑ j, c j - ∑ i, r i := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (natDegree_smul_le _ _).trans ?_
  -- `sign σ • p` is `±p`
  exact natDegree_prod_perm_le M r c h σ

end FheSchemes.LangWeil

namespace FheSchemes.LangWeil

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- Column weights of the Sylvester matrix: `n + j₁` on the `g`-block, `m + j₁` on the
`f`-block. -/
def sylWeight (m n : ℕ) (j : Fin (m + n)) : ℕ :=
  Fin.addCases (fun j₁ : Fin m ↦ n + j₁) (fun j₁ : Fin n ↦ m + j₁) j

lemma sum_fin_val (k : ℕ) : ∑ i : Fin k, (i : ℕ) = k * (k - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) k, Finset.sum_range_id]

lemma sum_sylWeight (m n : ℕ) :
    ∑ j, sylWeight m n j - ∑ i : Fin (m + n), (i : ℕ) = m * n := by
  rw [Fin.sum_univ_add]
  simp only [sylWeight, Fin.addCases_left, Fin.addCases_right]
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul, sum_fin_val, sum_fin_val,
    sum_fin_val]
  -- `n·m + m(m−1)/2 + m·n + n(n−1)/2 − (m+n)(m+n−1)/2 = m·n`
  have e1 : (m + n) * (m + n - 1) / 2 = m * (m - 1) / 2 + n * (n - 1) / 2 + m * n := by
    have h2 : ∀ k, 2 * (k * (k - 1) / 2) = k * (k - 1) := fun k ↦
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have := h2 (m + n); have := h2 m; have := h2 n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hmn : (m + n) * (m + n - 1) = m * (m - 1) + n * (n - 1) + 2 * (m * n) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show m' + 1 + (n' + 1) - 1 = m' + n' + 1 by omega]
      ring
    omega
  rw [e1, Nat.mul_comm n m]; omega

/-- **`deg_X Res_Y(f, g) ≤ m·n`**: if every coefficient `f_k` (of `Y^k`) has `deg_X f_k + k ≤ m`
and every `g_k` has `deg_X g_k + k ≤ n` (total degrees `≤ m`, `≤ n`), the resultant with
respect to `Y`, taken with formal degrees `m, n`, has `X`-degree at most `m·n`. -/
theorem natDegree_resultant_le (f g : R[X][X]) (m n : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → (f.coeff k).natDegree + k ≤ m)
    (hg : ∀ k, g.coeff k ≠ 0 → (g.coeff k).natDegree + k ≤ n) :
    (resultant f g m n).natDegree ≤ m * n := by
  rw [resultant, ← sum_sylWeight m n]
  refine natDegree_det_le _ (fun i ↦ (i : ℕ)) (sylWeight m n) fun i j hij ↦ ?_
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, sylWeight] at hij ⊢
    split_ifs at hij with hI
    · rw [ite_eq_left hI]; have := hg _ hij; simp only [Set.mem_Icc] at hI; omega
    · exact absurd rfl hij
  | right j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, sylWeight] at hij ⊢
    split_ifs at hij with hI
    · rw [ite_eq_left hI]; have := hf _ hij; simp only [Set.mem_Icc] at hI; omega
    · exact absurd rfl hij

end FheSchemes.LangWeil

/-! ### The same bounds for total degrees of multivariate coefficients -/

namespace FheSchemes.LangWeil

open Polynomial Finset

variable {R : Type*} [CommRing R] {σ : Type*} {N : ℕ}

lemma totalDegree_prod_perm_le (M : Matrix (Fin N) (Fin N) (MvPolynomial σ R))
    (r c : Fin N → ℕ) (h : ∀ i j, M i j ≠ 0 → (M i j).totalDegree + r i ≤ c j)
    (σ' : Equiv.Perm (Fin N)) :
    (∏ j, M (σ' j) j).totalDegree ≤ ∑ j, c j - ∑ i, r i := by
  by_cases hz : ∃ j, M (σ' j) j = 0
  · obtain ⟨j, hj⟩ := hz
    have : ∏ k, M (σ' k) k = 0 := Finset.prod_eq_zero (i := j) (Finset.mem_univ j) hj
    rw [this, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · push Not at hz
    have h1 : (∏ j, M (σ' j) j).totalDegree ≤ ∑ j, (M (σ' j) j).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have h2 : ∑ j, ((M (σ' j) j).totalDegree + r (σ' j)) ≤ ∑ j, c j :=
      sum_le_sum fun j _ ↦ h _ _ (hz j)
    rw [sum_add_distrib, Equiv.sum_comp σ' r] at h2
    omega

theorem totalDegree_det_le (M : Matrix (Fin N) (Fin N) (MvPolynomial σ R)) (r c : Fin N → ℕ)
    (h : ∀ i j, M i j ≠ 0 → (M i j).totalDegree + r i ≤ c j) :
    M.det.totalDegree ≤ ∑ j, c j - ∑ i, r i := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ' _ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with hs | hs
  · rw [hs, one_smul]; exact totalDegree_prod_perm_le M r c h σ'
  · rw [hs, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]
    exact totalDegree_prod_perm_le M r c h σ'

/-- **`deg Res_Y(f, g) ≤ m·n` (total degree)** for `f, g` over `R[X₁,…]` whose
`Y^k`-coefficients have total degree `≤ m − k`, `≤ n − k`. -/
theorem totalDegree_resultant_le (f g : (MvPolynomial σ R)[X]) (m n : ℕ)
    (hf : ∀ k, f.coeff k ≠ 0 → (f.coeff k).totalDegree + k ≤ m)
    (hg : ∀ k, g.coeff k ≠ 0 → (g.coeff k).totalDegree + k ≤ n) :
    (resultant f g m n).totalDegree ≤ m * n := by
  rw [resultant, ← sum_sylWeight m n]
  refine totalDegree_det_le _ (fun i ↦ (i : ℕ)) (sylWeight m n) fun i j hij ↦ ?_
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, sylWeight] at hij ⊢
    split_ifs at hij with hI
    · rw [ite_eq_left hI]; have := hg _ hij; simp only [Set.mem_Icc] at hI; omega
    · exact absurd rfl hij
  | right j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, sylWeight] at hij ⊢
    split_ifs at hij with hI
    · rw [ite_eq_left hI]; have := hf _ hij; simp only [Set.mem_Icc] at hI; omega
    · exact absurd rfl hij

end FheSchemes.LangWeil
