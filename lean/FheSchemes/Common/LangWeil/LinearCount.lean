/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Basic

/-!
# Hyperplanes: the case `δ = 1` of [CM06, Theorem 5.2]

"First we observe that the theorem is obviously true if `δ = 1`" ([CM06, proof of Theorem 5.2]):
a polynomial `f` of total degree `1` defines an affine hyperplane, which has exactly `q^{n−1}`
rational points (`zeroCount_of_totalDegree_eq_one`).

Proof: for `k` with `a_k = [X_k]f ≠ 0`, `f(x + t·e_k) = f(x) + a_k t` (`eval_add_single`), so the
translations `x ↦ x + (c/a_k)·e_k` map the fibre `{f = 0}` onto `{f = c}`; the `q` fibres
partition `𝔽_qⁿ`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- A monomial of degree `≤ 1` is `0` or `e_j`. -/
lemma exponent_of_degree_le_one {v : Fin n →₀ ℕ} (hv : (v.sum fun _ e ↦ e) ≤ 1) :
    v = 0 ∨ ∃ j, v = Finsupp.single j 1 := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  · right
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact h0 (Finsupp.ext h)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hv
    have hle : ∀ i, v i ≤ ∑ i, v i := fun i ↦
      Finset.single_le_sum (f := fun i ↦ v i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨j, Finsupp.ext fun i ↦ ?_⟩
    rw [Finsupp.single_apply]
    split_ifs with hij
    · subst hij; have := hle j; omega
    · have hsum : v i + v j ≤ ∑ i, v i := by
        rw [← Finset.sum_pair (f := fun i ↦ v i) (Ne.symm hij)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega

omit [Fintype F] [DecidableEq F] in
/-- For `deg f ≤ 1`: `f(x + t·e_k) = f(x) + [X_k]f · t`. -/
lemma eval_add_single {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ 1) (x : Fin n → F)
    (k : Fin n) (t : F) :
    eval (x + Pi.single k t) f = eval x f + f.coeff (Finsupp.single k 1) * t := by
  classical
  have hterm : ∀ v ∈ f.support,
      eval (x + Pi.single k t) (monomial v (f.coeff v)) =
        eval x (monomial v (f.coeff v)) + if v = Finsupp.single k 1 then f.coeff v * t else 0 := by
    intro v hv
    have hdeg := le_trans (le_totalDegree hv) hf
    rcases exponent_of_degree_le_one hdeg with h | ⟨j, rfl⟩
    · subst h
      have : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 := by
        intro h; have := congrArg (fun v ↦ v k) h; simp at this
      simp [this]
    · simp only [eval_monomial, Finsupp.prod_single_index, pow_one, pow_zero]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · have : Finsupp.single j 1 ≠ Finsupp.single k 1 := by
          intro h; exact hjk (Finsupp.single_left_injective one_ne_zero h)
        simp [hjk, this]
  have e : ∀ y : Fin n → F, eval y f = ∑ v ∈ f.support, eval y (monomial v (f.coeff v)) :=
    fun y ↦ by conv_lhs => rw [f.as_sum]
               rw [map_sum]
  rw [e, e x, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' f.support (Finsupp.single k 1)]
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.mp hk, zero_mul, add_zero]

/-- **Hyperplanes** ([CM06, proof of Theorem 5.2], case `δ = 1`): `deg f = 1` ⇒ `N = q^{n−1}`. -/
theorem zeroCount_of_totalDegree_eq_one {f : MvPolynomial (Fin n) F} (hf : f.totalDegree = 1) :
    zeroCount f = Fintype.card F ^ (n - 1) := by
  classical
  -- a variable with nonzero coefficient
  obtain ⟨k, hk⟩ : ∃ k, f.coeff (Finsupp.single k 1) ≠ 0 := by
    have hne : f ≠ 0 := by rintro rfl; simp at hf
    obtain ⟨v, hv, hsup⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hne)
      (fun s ↦ s.sum fun _ e ↦ e)
    have hv1 : (v.sum fun _ e ↦ e) = 1 := by rw [← hf, totalDegree, hsup]
    rcases exponent_of_degree_le_one hv1.le with h | ⟨j, rfl⟩
    · subst h; simp at hv1
    · exact ⟨j, mem_support_iff.mp hv⟩
  set a := f.coeff (Finsupp.single k 1)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Fin.elim0 k)
  -- all fibres have the same size
  have hfib : ∀ c : F, #{x : Fin n → F | eval x f = c} = zeroCount f := by
    intro c
    unfold zeroCount zeroSet
    have hac : a * (c / a) = c := by field_simp
    refine (card_bij (fun x _ ↦ x + Pi.single k (c / a)) ?_ ?_ ?_).symm
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [eval_add_single hf.le, hx, zero_add]
      exact hac
    · intro x _ y _ h; simpa using h
    · intro y hy
      refine ⟨y - Pi.single k (c / a), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := eval_add_single hf.le (y - Pi.single k (c / a)) k (c / a)
      rw [sub_add_cancel, hy] at this
      change c = _ + a * (c / a) at this
      rw [hac] at this
      linear_combination -this
  have hsum : Fintype.card F ^ n = Fintype.card F * zeroCount f := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → F)))
      (t := (univ : Finset F)) (f := fun x ↦ eval x f) (fun _ _ ↦ mem_univ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
    rw [this, Finset.sum_congr rfl (fun c _ ↦ hfib c), sum_const, card_univ, smul_eq_mul]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hpow : Fintype.card F ^ n = Fintype.card F * Fintype.card F ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow] at hsum
  exact (Nat.eq_of_mul_eq_mul_left hq hsum).symm
