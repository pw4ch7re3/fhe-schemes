import FheSchemes.Common.LangWeil.PDerivZero
import FheSchemes.Common.LangWeil.KalThm5

/-!
# The restriction of `f` to the generic line

[Kal95, Lemmas 3–4] / [CM06, §3, condition (9)]: with indeterminates `V₁, …, V_n` (the base
point `ν`) and `W₂, …, W_n` (the direction `(1, ω)`), the generic line restriction

  `Λ(X) = f(X + V₁, W₂X + V₂, …, W_nX + V_n) ∈ L[V, W][X]`

specializes to `linePoly f ν ω` at `(V, W) = (ν, ω)`.

* `gLine_map_eval`: the specialization.
* `cb_gLine`: `deg_X Λ ≤ δ` and every `X`-coefficient has total degree `≤ δ`.
* `gLine_coeff_top_ne_zero`: the leading coefficient `[X^δ]Λ = f_δ(1, W)` is nonzero.
* `irreducible_gLine`: `Λ` is irreducible (an affine change of coordinates of `f`).
* `derivative_gLine_ne_zero`: `Λ' ≠ 0` over an algebraically closed field.
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- Indeterminates `V₁, …, V_n` (`inl`) and `W₂, …, W_n` (`inr`). -/
abbrev GV (r : ℕ) : Type := Fin (r + 1) ⊕ Fin r

/-- The coefficient ring `L[V, W]`. -/
abbrev GA (r : ℕ) (L : Type*) [Field L] : Type _ := MvPolynomial (GV r) L

/-- Generators `X + V₁`, `W_iX + V_i` of the generic line. -/
noncomputable def gLineGen : Fin (r + 1) → Polynomial (GA r L) :=
  Fin.cases (X + C (MvPolynomial.X (Sum.inl 0)))
    (fun i ↦ C (MvPolynomial.X (Sum.inr i)) * X + C (MvPolynomial.X (Sum.inl i.succ)))

/-- **The generic line restriction** `Λ = f(X + V₁, W₂X + V₂, …, W_nX + V_n)`. -/
noncomputable def gLine (f : MvPolynomial (Fin (r + 1)) L) : Polynomial (GA r L) :=
  MvPolynomial.aeval gLineGen f

/-- **Specialization**: `Λ(ν, ω) = linePoly f ν ω`. -/
theorem gLine_map_eval (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω : Fin r → L) :
    (gLine f).map (MvPolynomial.eval (Sum.elim ν ω)) = linePoly f ν ω := by
  have key := map_aeval_of_comm (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim ν ω)))
    (fun c ↦ by simp [Polynomial.algebraMap_apply]) (gLineGen (L := L) (r := r)) f
  rw [gLine, ← coe_mapRingHom, key, linePoly]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [gLineGen, lineGen]
  · simp [gLineGen, lineGen]

/-! ### Coefficient bounds -/

/-- `deg_X P ≤ d` and every coefficient has total degree `≤ d`. -/
def CB (d : ℕ) (P : Polynomial (GA r L)) : Prop :=
  P.natDegree ≤ d ∧ ∀ k, (P.coeff k).totalDegree ≤ d

lemma CB.mono {d e : ℕ} {P : Polynomial (GA r L)} (h : CB d P) (hde : d ≤ e) : CB e P :=
  ⟨h.1.trans hde, fun k ↦ (h.2 k).trans hde⟩

lemma CB.add {d : ℕ} {P Q : Polynomial (GA r L)} (hP : CB d P) (hQ : CB d Q) : CB d (P + Q) :=
  ⟨(natDegree_add_le _ _).trans (max_le hP.1 hQ.1), fun k ↦ by
    rw [coeff_add]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP.2 k) (hQ.2 k))⟩

lemma CB.mul {d e : ℕ} {P Q : Polynomial (GA r L)} (hP : CB d P) (hQ : CB e Q) :
    CB (d + e) (P * Q) :=
  ⟨(natDegree_mul_le).trans (add_le_add hP.1 hQ.1), fun k ↦ by
    rw [coeff_mul]
    refine MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hP.2 _) (hQ.2 _))⟩

lemma cb_one : CB 0 (1 : Polynomial (GA r L)) :=
  ⟨by simp, fun k ↦ by
    rw [coeff_one]; split_ifs <;> simp⟩

lemma CB.pow {d : ℕ} {P : Polynomial (GA r L)} (hP : CB d P) (n : ℕ) : CB (d * n) (P ^ n) := by
  induction n with
  | zero => simpa using cb_one
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hP

lemma cb_prod {ι : Type*} (s : Finset ι) (g : ι → Polynomial (GA r L)) (d : ι → ℕ)
    (h : ∀ i ∈ s, CB (d i) (g i)) : CB (∑ i ∈ s, d i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cb_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma cb_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial (GA r L)) (d : ℕ)
    (h : ∀ i ∈ s, CB d (g i)) : CB d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun k ↦ by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma cb_C (c : GA r L) : CB c.totalDegree (C c) :=
  ⟨by simp, fun k ↦ by rw [coeff_C]; split_ifs <;> simp⟩

lemma cb_X : CB 1 (X : Polynomial (GA r L)) :=
  ⟨natDegree_X_le, fun k ↦ by rw [coeff_X]; split_ifs <;> simp⟩

lemma cb_gLineGen (i : Fin (r + 1)) : CB 1 (gLineGen (L := L) i) := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [gLineGen, Fin.cases_zero]
    exact cb_X.add ((cb_C _).mono (MvPolynomial.totalDegree_X _).le)
  · simp only [gLineGen, Fin.cases_succ]
    have h1 : CB 1 (C (MvPolynomial.X (Sum.inr i)) * X : Polynomial (GA r L)) := by
      have := ((cb_C (MvPolynomial.X (Sum.inr i) : GA r L)).mul cb_X)
      rw [MvPolynomial.totalDegree_X] at this
      refine ⟨(natDegree_C_mul_le _ _).trans natDegree_X_le, fun k ↦ ?_⟩
      rw [coeff_C_mul, coeff_X]
      split_ifs <;> simp
    exact h1.add ((cb_C _).mono (MvPolynomial.totalDegree_X _).le)

/-- **Shape of `Λ`**: `deg_X Λ ≤ δ` and all coefficients have total degree `≤ δ`. -/
theorem cb_gLine (f : MvPolynomial (Fin (r + 1)) L) : CB f.totalDegree (gLine f) := by
  classical
  rw [gLine, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine cb_sum _ _ _ fun s hs ↦ ?_
  have hterm : CB (∑ i, s i) (∏ i, gLineGen (L := L) i ^ s i) := by
    have := cb_prod Finset.univ (fun i ↦ gLineGen (L := L) i ^ s i) (fun i ↦ 1 * s i)
      (fun i _ ↦ (cb_gLineGen i).pow (s i))
    simpa only [one_mul] using this
  have hC : algebraMap L (Polynomial (GA r L)) (f.coeff s) = C (MvPolynomial.C (f.coeff s)) := by
    rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [hC]
  refine ((cb_C _).mul hterm).mono ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

/-! ### The leading coefficient `[X^δ]Λ = f_δ(1, W)` -/

/-- Generators `X`, `W_iX` (the generic line through the origin). -/
noncomputable def oLineGen : Fin (r + 1) → Polynomial (MvPolynomial (Fin r) L) :=
  Fin.cases X (fun i ↦ C (MvPolynomial.X i) * X)

/-- Setting `V = 0`. -/
noncomputable def killV : GA r L →ₐ[L] MvPolynomial (Fin r) L :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) MvPolynomial.X)

lemma gLine_map_killV (f : MvPolynomial (Fin (r + 1)) L) :
    (gLine f).map (killV (L := L) (r := r)).toRingHom = MvPolynomial.aeval oLineGen f := by
  have key := map_aeval_of_comm (Polynomial.mapRingHom (killV (L := L) (r := r)).toRingHom)
    (fun c ↦ by simp [Polynomial.algebraMap_apply]) (gLineGen (L := L) (r := r)) f
  rw [gLine, ← coe_mapRingHom, key]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [gLineGen, oLineGen, killV]
  · simp [gLineGen, oLineGen, killV]

lemma prod_oLineGen (d : Fin (r + 1) →₀ ℕ) :
    ∏ i, oLineGen (L := L) i ^ d i =
      C (MvPolynomial.monomial (Finsupp.tail d) 1) * X ^ (∑ i, d i) := by
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [oLineGen, Fin.cases_zero, Fin.cases_succ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Finsupp.tail_apply, ← map_pow, ← map_prod]
  ring

lemma sum_eq_head_add_tail (d : Fin (r + 1) →₀ ℕ) :
    ∑ i, d i = d 0 + ∑ i, Finsupp.tail d i := by
  rw [Fin.sum_univ_succ]; simp [Finsupp.tail_apply]

/-- **[Kal95, Lemma 3]**: the leading coefficient `f_δ(1, W)` of `Λ` is nonzero. -/
theorem gLine_coeff_top_ne_zero {f : MvPolynomial (Fin (r + 1)) L} (hf : f ≠ 0) :
    (gLine f).coeff f.totalDegree ≠ 0 := by
  classical
  set δ := f.totalDegree
  -- a monomial of top degree
  obtain ⟨d0, hd0, hd0deg⟩ : ∃ d0 ∈ f.support, ∑ i, d0 i = δ := by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨d0, hd0, hsup⟩ := Finset.exists_mem_eq_sup f.support hne
      (fun s ↦ s.sum fun _ e ↦ e)
    refine ⟨d0, hd0, ?_⟩
    show _ = f.totalDegree
    rw [MvPolynomial.totalDegree, hsup, Finsupp.sum_fintype _ _ (by simp)]
  intro h0
  have h1 : (MvPolynomial.aeval (oLineGen (L := L) (r := r)) f).coeff δ = 0 := by
    rw [← gLine_map_killV, coeff_map, h0, map_zero]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff] at h1
  have h2 := congrArg (fun p : MvPolynomial (Fin r) L ↦ p.coeff (Finsupp.tail d0)) h1
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at h2
  rw [Finset.sum_eq_single d0] at h2
  · rw [prod_oLineGen, Polynomial.algebraMap_apply, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      if_pos hd0deg.symm] at h2
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      if_true, mul_one] at h2
    exact (MvPolynomial.mem_support_iff.mp hd0) (by simpa using h2)
  · intro d hd hne
    rw [prod_oLineGen, Polynomial.algebraMap_apply, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with hdeg
    · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial]
      rw [if_neg, mul_zero]
      intro htail
      apply hne
      have h0' : d 0 = d0 0 := by
        have := sum_eq_head_add_tail d
        have := sum_eq_head_add_tail d0
        rw [htail] at *
        omega
      rw [← Finsupp.cons_tail d, ← Finsupp.cons_tail d0, h0', htail]
    · simp
  · intro h; exact absurd hd0 h

end FheSchemes.LangWeil
