/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.PlaneRestr
import FheSchemes.Common.LangWeil.PlaneAverage

/-!
# Plane counts and planes on which `f` vanishes ([CM06, §5.1])

* `planeCount_eq`: for the parametrization (10), `u = (1, ω)`, `v = (0, η)`, the count `N(f_L)`
  of `PlaneAverage` is the number of zeros of `f_L = planePoly f ν ω η` in `𝔽_q²`.
* `topDehom f = f_δ(1, X₂, …, X_n)`, the dehomogenized top form; it is nonzero
  (`topDehom_ne_zero`), of degree `≤ δ`, and it is the `X^δ`-coefficient of every line
  restriction (`coeff_linePoly_top`).
* `card_planePoly_eq_zero_le`: the term `C = #Π_{q−1}` of [CM06, §5.1]. If `f_L ≡ 0` then both
  lines `Y = 0` and `Y = X` of `L` lie in `V(f)`, so `f_δ(1, ω) = 0` and `f_δ(1, ω + η) = 0`;
  hence at most `q^n · (δ q^{n−2})² = δ² q^{3n−4}` parameters `(ν, ω, η)` have `f_L ≡ 0`.

**Finding.** [CM06] bounds `C` through "a simple recursive argument" reducing to `f` not being a
polynomial in `n − 2` variables and [CM06, Lemma 2.2] (whose proof assumes a coprime pair, see
`FamilyBezout`). The top-form argument above gives the same bound `C/A ≤ δ²/q` directly.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

section Generic

variable {L : Type*} [Field L] {r : ℕ}

/-- `f_δ(1, X₂, …, X_n)`: the top homogeneous component of `f` with `X₁ = 1`. -/
noncomputable def topDehom (f : MvPolynomial (Fin (r + 1)) L) : MvPolynomial (Fin r) L :=
  ∑ d ∈ f.support, if (∑ i, d i) = f.totalDegree then monomial (Finsupp.tail d) (f.coeff d) else 0

lemma sum_le_totalDegree {f : MvPolynomial (Fin (r + 1)) L} {d : Fin (r + 1) →₀ ℕ}
    (hd : d ∈ f.support) : ∑ i, d i ≤ f.totalDegree := by
  have := le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma tail_sum_le (d : Fin (r + 1) →₀ ℕ) : ∑ i, Finsupp.tail d i ≤ ∑ i, d i := by
  rw [Fin.sum_univ_succ (f := fun i ↦ d i)]
  simp [Finsupp.tail_apply]

lemma totalDegree_topDehom_le (f : MvPolynomial (Fin (r + 1)) L) :
    (topDehom f).totalDegree ≤ f.totalDegree := by
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  split_ifs with h
  · refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (tail_sum_le d).trans (sum_le_totalDegree hd)
  · simp

/-- `f_δ(1, ·) ≠ 0` for `f ≠ 0` (distinct exponents of degree `δ` have distinct tails). -/
theorem topDehom_ne_zero {f : MvPolynomial (Fin (r + 1)) L} (hf : f ≠ 0) : topDehom f ≠ 0 := by
  classical
  obtain ⟨d0, hd0, hd0deg⟩ : ∃ d0 ∈ f.support, ∑ i, d0 i = f.totalDegree := by
    obtain ⟨d0, hd0, hsup⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      (fun s ↦ s.sum fun _ e ↦ e)
    refine ⟨d0, hd0, ?_⟩
    rw [MvPolynomial.totalDegree, hsup, Finsupp.sum_fintype _ _ (by simp)]
  intro h0
  have h := congrArg (fun p : MvPolynomial (Fin r) L ↦ p.coeff (Finsupp.tail d0)) h0
  simp only [topDehom, coeff_sum] at h
  rw [Finset.sum_eq_single d0] at h
  · rw [if_pos hd0deg, coeff_monomial, if_pos rfl] at h
    exact mem_support_iff.mp hd0 (by simpa using h)
  · intro d hd hne
    split_ifs with hdeg
    · rw [coeff_monomial, if_neg]
      intro htail
      apply hne
      have h0' : d 0 = d0 0 := by
        have e1 : ∑ i, d i = d 0 + ∑ i, Finsupp.tail d i := by
          rw [Fin.sum_univ_succ]; simp [Finsupp.tail_apply]
        have e2 : ∑ i, d0 i = d0 0 + ∑ i, Finsupp.tail d0 i := by
          rw [Fin.sum_univ_succ]; simp [Finsupp.tail_apply]
        rw [htail] at e1
        omega
      rw [← Finsupp.cons_tail d, ← Finsupp.cons_tail d0, h0', htail]
    · simp
  · intro h; exact absurd hd0 h

open Polynomial in
/-- Products of polynomials of degree `≤ 1`: degree `≤ Σ dᵢ` with top coefficient `Π aᵢ^{dᵢ}`. -/
lemma prod_pow_linear {ι : Type*} (s : Finset ι) (g : ι → Polynomial L) (d : ι → ℕ)
    (hg : ∀ i, (g i).natDegree ≤ 1) :
    (∏ i ∈ s, g i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, g i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff 1 ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hpa : (g a ^ d a).natDegree ≤ d a := by
      have := natDegree_pow_le (p := g a) (n := d a)
      nlinarith [hg a]
    refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hpa ih.1, ih.2]
    congr 1
    have := coeff_pow_of_natDegree_le (m := d a) (hg a)
    rwa [mul_one] at this

open Polynomial in
lemma lineGen_natDegree_le (ν : Fin (r + 1) → L) (ω : Fin r → L) (i : Fin (r + 1)) :
    (lineGen ν ω i).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [lineGen, Fin.cases_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  · simp only [lineGen, Fin.cases_succ]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))

open Polynomial in
lemma lineGen_coeff_one (ν : Fin (r + 1) → L) (ω : Fin r → L) (i : Fin (r + 1)) :
    (lineGen ν ω i).coeff 1 = (Fin.cons 1 ω : Fin (r + 1) → L) i := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [lineGen]
  · simp [lineGen]

/-- **The top coefficient of a line restriction** is `f_δ(1, ω)`, independent of `ν`. -/
theorem coeff_linePoly_top (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω : Fin r → L) : (linePoly f ν ω).coeff f.totalDegree = eval ω (topDehom f) := by
  classical
  rw [linePoly, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, topDehom, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.coeff_C_mul]
  obtain ⟨hdeg, hcoeff⟩ := prod_pow_linear Finset.univ (lineGen ν ω) (fun i ↦ d i)
    (lineGen_natDegree_le ν ω)
  split_ifs with h
  · rw [← h, hcoeff, eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    rw [Fin.prod_univ_succ]
    simp [lineGen_coeff_one, Finsupp.tail_apply]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero, map_zero]
    exact lt_of_le_of_lt hdeg (lt_of_le_of_ne (sum_le_totalDegree hd) h)

lemma eval_aeval_eq {σ τ : Type*} (x : τ → L) (g : σ → MvPolynomial τ L) (f : MvPolynomial σ L) :
    eval x (aeval g f) = eval (fun i ↦ eval x (g i)) f := by
  have := congrArg (fun φ ↦ φ f) (comp_aeval g (aeval (R := L) x))
  simpa [coe_aeval_eq_eval] using this

open Polynomial in
/-- The line `Y = c·X` of the plane `L`: substituting `(X, cX)` into `f_L`. -/
lemma aeval_planePoly_line (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω η : Fin r → L) (c : L) :
    MvPolynomial.aeval ![(Polynomial.X : Polynomial L), Polynomial.C c * Polynomial.X]
      (planePoly f ν ω η) = linePoly f ν (ω + c • η) := by
  rw [planePoly, linePoly]
  have := congrArg (fun φ : MvPolynomial (Fin (r + 1)) L →ₐ[L] Polynomial L ↦ φ f)
    (comp_aeval (planeGen ν ω η) (MvPolynomial.aeval (R := L)
      ![(Polynomial.X : Polynomial L), Polynomial.C c * Polynomial.X]))
  simp only [AlgHom.comp_apply] at this
  rw [this]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [planeGen, lineGen]
  · simp [planeGen, lineGen]
    ring

/-- `f_L ≡ 0` forces `f_δ(1, ω) = 0` and `f_δ(1, ω + η) = 0`. -/
theorem topDehom_of_planePoly_eq_zero {f : MvPolynomial (Fin (r + 1)) L} {ν : Fin (r + 1) → L}
    {ω η : Fin r → L} (h : planePoly f ν ω η = 0) :
    eval ω (topDehom f) = 0 ∧ eval (ω + η) (topDehom f) = 0 := by
  have h0 := aeval_planePoly_line f ν ω η 0
  have h1 := aeval_planePoly_line f ν ω η 1
  rw [h, map_zero, zero_smul, add_zero] at h0
  rw [h, map_zero, one_smul] at h1
  rw [← coeff_linePoly_top f ν, ← coeff_linePoly_top f ν, ← h0, ← h1]
  simp

end Generic

section Finite

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- `N(f_L)` for the parametrization (10) is the number of zeros of `f_L` in `𝔽_q²`. -/
theorem planeCount_eq (f : MvPolynomial (Fin (r + 1)) F) (ν : Fin (r + 1) → F)
    (ω η : Fin r → F) :
    planeCount f ν (Fin.cons 1 ω) (Fin.cons 0 η) =
      #{st : F × F | eval ![st.1, st.2] (planePoly f ν ω η) = 0} := by
  unfold planeCount
  congr 1
  ext st
  simp only [mem_filter, mem_univ, true_and, planePoly, eval_aeval_eq]
  have : (fun i ↦ eval ![st.1, st.2] (planeGen ν ω η i)) = planePt ν (Fin.cons 1 ω)
      (Fin.cons 0 η) st.1 st.2 := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [planeGen, planePt]; ring
    · simp [planeGen, planePt]; ring
  rw [this]

/-- **The term `C` of [CM06, §5.1]** (parametrized): at most `δ² q^{3n−4}` parameters
`(ν, ω, η)` (`n = r + 1 ≥ 2`) have `f_L ≡ 0`. -/
theorem card_planePoly_eq_zero_le (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F} (hf : f ≠ 0) :
    #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        planePoly f t.1.1 t.1.2 t.2 = 0} ≤
      f.totalDegree ^ 2 * Fintype.card F ^ (3 * r - 1) := by
  classical
  set T := topDehom f
  set Z := zeroSet T
  have hZ : #Z ≤ f.totalDegree * Fintype.card F ^ (r - 1) :=
    (zeroCount_le (topDehom_ne_zero hf) hr).trans
      (Nat.mul_le_mul_right _ (totalDegree_topDehom_le f))
  have hsub : #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        planePoly f t.1.1 t.1.2 t.2 = 0} ≤ #((univ : Finset (Fin (r + 1) → F)) ×ˢ Z ×ˢ Z) := by
    refine card_le_card_of_injOn (fun t ↦ (t.1.1, t.1.2, t.1.2 + t.2)) ?_ ?_
    · intro t ht
      have h := topDehom_of_planePoly_eq_zero (by simpa using ht)
      simp [Z, zeroSet, h.1, h.2, T]
    · intro t _ t' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have : t.2 = t'.2 := by rw [h2] at h3; exact add_left_cancel h3
      exact Prod.ext (Prod.ext h1 h2) this
  rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin] at hsub
  refine hsub.trans ?_
  calc Fintype.card F ^ (r + 1) * (#Z * #Z)
      ≤ Fintype.card F ^ (r + 1) * ((f.totalDegree * Fintype.card F ^ (r - 1)) *
          (f.totalDegree * Fintype.card F ^ (r - 1))) := by gcongr
    _ = f.totalDegree ^ 2 * Fintype.card F ^ (3 * r - 1) := by
      have : 3 * r - 1 = (r + 1) + (r - 1) + (r - 1) := by omega
      rw [this, pow_add, pow_add]; ring

end Finite

end FheSchemes.LangWeil
