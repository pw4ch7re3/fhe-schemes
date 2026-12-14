import FheSchemes.Common.LangWeil.GenericLineIrr

/-!
# The polynomial `Υ` of [Kal95, Lemmas 3–4] / [CM06, §3, condition (9)]

`Υ := [X^δ]Λ · Res_X(Λ, Λ', δ, δ − 1) ∈ L[V, W]` for the generic line restriction
`Λ = f(X + V₁, W₂X + V₂, …, W_nX + V_n)`.

* `upsilon_ne_zero`: `Υ ≠ 0` for an irreducible `f` over an algebraically closed field
  (`Λ` is irreducible, `Λ' ≠ 0` and `deg Λ' < deg Λ`, so `Λ, Λ'` are relatively prime).
* `totalDegree_upsilon_le`: `deg Υ ≤ 2δ²` ([CM06, §3]: "of degree at most `2δ²`").
* `upsilon_spec`: if `Υ(ν, ω) ≠ 0` then `λ = linePoly f ν ω` has degree `δ` (nonzero leading
  coefficient) and is separable (nonzero discriminant). These are the first two conditions of
  (9); the third (irreducibility of `χ`) follows from the first by `irreducible_chi`.
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- **Resultant degree, uniform form**: if all coefficients have total degree `≤ B`, then
`deg Res(f, g, m, n) ≤ (m + n) B` (the Sylvester matrix has order `m + n`). -/
theorem totalDegree_resultant_le_uniform {σ R : Type*} [CommRing R]
    (f g : (MvPolynomial σ R)[X]) (m n B : ℕ)
    (hf : ∀ k, (f.coeff k).totalDegree ≤ B) (hg : ∀ k, (g.coeff k).totalDegree ≤ B) :
    (resultant f g m n).totalDegree ≤ (m + n) * B := by
  rw [resultant]
  have h := totalDegree_det_le (sylvester f g m n) (fun _ ↦ 0) (fun _ ↦ B) ?_
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  intro i j hij
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hij ⊢
    split_ifs at hij ⊢ with hI
    · simpa using hg _
    · exact absurd rfl hij
  | right j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hij ⊢
    split_ifs at hij ⊢ with hI
    · simpa using hf _
    · exact absurd rfl hij

/-- **`Υ` of [Kal95, Lemmas 3–4]**: leading coefficient times the resultant of `Λ` and `Λ'`. -/
noncomputable def upsilon (f : MvPolynomial (Fin (r + 1)) L) : GA r L :=
  (gLine f).coeff f.totalDegree *
    resultant (gLine f) (derivative (gLine f)) f.totalDegree (f.totalDegree - 1)

lemma natDegree_gLine {f : MvPolynomial (Fin (r + 1)) L} (hf : f ≠ 0) :
    (gLine f).natDegree = f.totalDegree :=
  le_antisymm (cb_gLine f).1 (le_natDegree_of_ne_zero (gLine_coeff_top_ne_zero hf))

/-- `Λ` and `Λ'` are relatively prime. -/
lemma isRelPrime_gLine [IsAlgClosed L] {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f) :
    IsRelPrime (gLine f) (derivative (gLine f)) := by
  have hnat := natDegree_gLine hf.ne_zero
  have hδ := totalDegree_pos_of_irreducible' hf
  have hder := derivative_gLine_ne_zero hf
  intro d hd1 hd2
  obtain ⟨e, he⟩ := hd1
  rcases (irreducible_gLine hf).isUnit_or_isUnit he with h | h
  · exact h
  · exfalso
    have hdvd : gLine f ∣ derivative (gLine f) :=
      (Associated.symm ⟨h.unit, he.symm⟩ : Associated (gLine f) d).dvd.trans hd2
    have h1 := natDegree_le_of_dvd hdvd hder
    have h2 := natDegree_derivative_lt (p := gLine f) (by omega)
    omega

/-- **[Kal95, Lemma 4]**: `Υ ≠ 0`. -/
theorem upsilon_ne_zero [IsAlgClosed L] {f : MvPolynomial (Fin (r + 1)) L}
    (hf : Irreducible f) : upsilon f ≠ 0 := by
  have hnat := natDegree_gLine hf.ne_zero
  have hlead := gLine_coeff_top_ne_zero hf.ne_zero
  have hderdeg : (derivative (gLine f)).natDegree ≤ f.totalDegree - 1 :=
    (natDegree_derivative_le _).trans (by rw [hnat])
  let _ : StrongNormalizationMonoid (GA r L) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (GA r L) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  exact mul_ne_zero hlead
    (resultant_ne_zero_of_isRelPrime hnat hlead hderdeg (isRelPrime_gLine hf))

/-- **[CM06, §3]**: `deg Υ ≤ 2δ²`. -/
theorem totalDegree_upsilon_le (f : MvPolynomial (Fin (r + 1)) L) :
    (upsilon f).totalDegree ≤ 2 * f.totalDegree ^ 2 := by
  have hcb := cb_gLine f
  have hder : ∀ k, ((derivative (gLine f)).coeff k).totalDegree ≤ f.totalDegree := fun k ↦ by
    rw [coeff_derivative]
    have hC : ((k : GA r L) + 1) = MvPolynomial.C ((k : L) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hC]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact hcb.2 _
  have hres := totalDegree_resultant_le_uniform (gLine f) (derivative (gLine f)) f.totalDegree
    (f.totalDegree - 1) f.totalDegree hcb.2 hder
  have h1 := hcb.2 f.totalDegree
  have hmul := MvPolynomial.totalDegree_mul ((gLine f).coeff f.totalDegree)
    (resultant (gLine f) (derivative (gLine f)) f.totalDegree (f.totalDegree - 1))
  rw [upsilon]
  refine hmul.trans ?_
  have key : ∀ d : ℕ, (d + (d - 1)) * d + d ≤ 2 * d ^ 2 := fun d ↦ by
    rcases d with _ | e
    · simp
    · simp only [Nat.add_sub_cancel]; apply le_of_eq; ring
  have := key f.totalDegree
  omega

/-- **Condition (9) of [CM06, §3]** (first two items): at a point with `Υ(ν, ω) ≠ 0`, the line
restriction `λ` has degree `δ` and is separable. -/
theorem upsilon_spec {f : MvPolynomial (Fin (r + 1)) L} (ν : Fin (r + 1) → L) (ω : Fin r → L)
    (hΥ : MvPolynomial.eval (Sum.elim ν ω) (upsilon f) ≠ 0) :
    (linePoly f ν ω).coeff f.totalDegree ≠ 0 ∧ (linePoly f ν ω).Separable := by
  set δ := f.totalDegree
  set φ := MvPolynomial.eval (Sum.elim ν ω)
  rw [upsilon, map_mul] at hΥ
  have hl : (linePoly f ν ω).coeff δ ≠ 0 := by
    rw [← gLine_map_eval, coeff_map]; exact left_ne_zero_of_mul hΥ
  refine ⟨hl, ?_⟩
  have hres : resultant (linePoly f ν ω) (derivative (linePoly f ν ω)) δ (δ - 1) ≠ 0 := by
    rw [← gLine_map_eval, derivative_map, resultant_map_map]; exact right_ne_zero_of_mul hΥ
  have hnat : (linePoly f ν ω).natDegree = δ := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hl)
    rw [← gLine_map_eval]; exact (natDegree_map_le).trans (cb_gLine f).1
  have hrel := isRelPrime_of_resultant_ne_zero hnat (isUnit_iff_ne_zero.mpr hl)
    ((natDegree_derivative_le _).trans (by rw [hnat])) hres
  exact isRelPrime_iff_isCoprime.mp hrel

end FheSchemes.LangWeil
