/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.PlaneBezout
import FheSchemes.Common.LangWeil.MonicCoords
import FheSchemes.Common.LangWeil.Slice

/-!
# Common zeros of two relatively prime polynomials over `𝔽_q` ([CM06, Lemma 2.2], pairs)

**Theorem** (`card_common_zeros_pair_le`). Let `f, g ∈ 𝔽_q[X₀,…,X_{m+1}]`, `f ≠ 0`, be
relatively prime over `𝔽̄_q`, of degrees `a, b` with `a·b < q`. Then `f` and `g` have at
most `a·b·q^m` common zeros in `𝔽_q^{m+2}`.

[CM06, Lemma 2.2] deduces this from the Bézout inequality `deg V(f, g) ≤ a·b` and
[CM06, Lemma 2.1]. We give an elementary proof:
1. an `𝔽_q`-rational change of coordinates makes `f` monic in `X₀` (`exists_monic_coords`,
   uses `a < q`);
2. the resultant `R = Res_{X₀}(f, g) ∈ 𝔽_q[X₁,…]` is nonzero (Gauss's lemma over `𝔽̄_q`) of
   degree `≤ a·b` (`totalDegree_resultant_le`);
3. a second `𝔽_q`-rational change of `X₁,…` makes `R` monic in `X₁` (uses `a·b < q`);
4. then for every `c ∈ 𝔽_qᵐ` the slices `f(Y, X, c)`, `g(Y, X, c)` have nonzero resultant,
   hence are relatively prime, and the plane Bézout bound (`card_common_zeros_le`) gives at
   most `a·b` common zeros on each of the `q^m` planes.

The restriction `a·b < q` is harmless for [CM06, Theorem 5.2], which is trivial unless
`q > 5δ^{10/3} > δ²`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

section Block

variable {K : Type*} [Field K] {n : ℕ}

lemma det_blockOne (B : Matrix (Fin n) (Fin n) K) : (blockOne B).det = B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : (blockOne B).submatrix Fin.succ Fin.succ = B := by
    ext i j; simp [blockOne]
  rw [Finset.sum_eq_zero (fun j _ ↦ by simp [blockOne])]
  simp only [Fin.succAbove_zero, h0]
  simp [blockOne]

end Block

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The common zero set `V(f, g) ∩ 𝔽_qⁿ`. -/
def commonZeros {n : ℕ} (f g : MvPolynomial (Fin n) F) : Finset (Fin n → F) :=
  {x | eval x f = 0 ∧ eval x g = 0}

/-- An invertible `𝔽_q`-linear change of coordinates preserves the number of common zeros. -/
lemma card_commonZeros_linSubst {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det)
    (f g : MvPolynomial (Fin n) F) :
    #(commonZeros (linSubst A f) (linSubst A g)) = #(commonZeros f g) := by
  refine card_bij (fun x _ ↦ A.mulVec x) ?_ ?_ ?_
  · intro x hx
    simp only [commonZeros, mem_filter, mem_univ, true_and, eval_linSubst] at hx ⊢
    exact hx
  · intro x _ y _ h
    have := congrArg (A⁻¹.mulVec) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using this
  · intro y hy
    refine ⟨A⁻¹.mulVec y, ?_, by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA]⟩
    simp only [commonZeros, mem_filter, mem_univ, true_and, eval_linSubst,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec] at hy ⊢
    exact hy

omit [Fintype F] [DecidableEq F] in
lemma eval_map_algebraMap {n : ℕ} {L : Type*} [Field L] [Algebra F L] (x : Fin n → F)
    (f : MvPolynomial (Fin n) F) :
    eval (algebraMap F L ∘ x) (map (algebraMap F L) f) = algebraMap F L (eval x f) := by
  have : (eval (algebraMap F L ∘ x)).comp (map (algebraMap F L)) =
      (algebraMap F L).comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact congrArg (· f) this

omit [Fintype F] [DecidableEq F] in
/-- If `IsRelPrime (f̄) 0`, `f` has no zeros at all. -/
lemma eval_ne_zero_of_isRelPrime_zero {n : ℕ} {L : Type*} [Field L] [Algebra F L]
    {f : MvPolynomial (Fin n) F} (h : IsRelPrime (map (algebraMap F L) f) 0) (x : Fin n → F) :
    eval x f ≠ 0 := by
  intro hx
  have hu := h dvd_rfl (dvd_zero _)
  have := (hu.map (eval (algebraMap F L ∘ x)))
  rw [eval_map_algebraMap, hx, map_zero] at this
  exact not_isUnit_zero this

/-- Fibering `𝔽_q^{m+2}` over the last `m` coordinates. -/
def ptEquiv : (F × F) × (Fin m → F) ≃ (Fin (m + 2) → F) where
  toFun p := pt p.1.1 p.1.2 p.2
  invFun v := ((v 0, v 1), fun i ↦ v i.succ.succ)
  left_inv p := by simp [pt]
  right_inv v := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [pt]
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [pt]
      · simp [pt]

/-- **[CM06, Lemma 2.2] for two polynomials**, over `𝔽_q` with `a·b < q`. -/
theorem card_common_zeros_pair_le {f g : MvPolynomial (Fin (m + 2)) F} (hf0 : f ≠ 0)
    (hrel : IsRelPrime (map (algebraMap F (AlgebraicClosure F)) f)
      (map (algebraMap F (AlgebraicClosure F)) g))
    (hq : f.totalDegree * g.totalDegree < Fintype.card F) :
    #(commonZeros f g) ≤ f.totalDegree * g.totalDegree * Fintype.card F ^ m := by
  classical
  set L := AlgebraicClosure F
  set ι := algebraMap F L
  set a := f.totalDegree
  set b := g.totalDegree
  -- degenerate cases: `f` or `g` constant
  by_cases hab : a = 0 ∨ b = 0
  · suffices commonZeros f g = ∅ by simp [this]
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    simp only [commonZeros, mem_filter, mem_univ, true_and] at hx
    rcases hab with ha | hb
    · have hc := totalDegree_eq_zero_iff_eq_C.mp ha
      rw [hc, eval_C] at hx
      exact hf0 (by rw [hc, hx.1, map_zero])
    · have hc := totalDegree_eq_zero_iff_eq_C.mp hb
      rw [hc, eval_C] at hx
      have hg0 : g = 0 := by rw [hc, hx.2, map_zero]
      rw [hg0, map_zero] at hrel
      exact eval_ne_zero_of_isRelPrime_zero hrel x hx.1
  push Not at hab
  obtain ⟨ha0, hb0⟩ := hab
  have haq : a < Fintype.card F := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hq
  -- Step 1: make `f` monic in `X₀`
  obtain ⟨A, hA, hcA⟩ := exists_monic_coords hf0 haq
  set f1 := linSubst A f
  set g1 := linSubst A g
  have ha1 : f1.totalDegree = a := totalDegree_linSubst hA f
  have hb1 : g1.totalDegree = b := totalDegree_linSubst hA g
  set ca := f1.coeff (Finsupp.single 0 a)
  have hca : ca ≠ 0 := hcA
  have hAL : IsUnit (A.map ι).det := by
    have : (A.map ι).det = ι A.det := by rw [RingHom.map_det]; rfl
    rw [this]; exact hA.map ι
  have hrel1 : IsRelPrime (map ι f1) (map ι g1) := by
    rw [map_linSubst, map_linSubst]
    exact IsRelPrime.map_mulEquiv (linSubstEquiv hAL).toMulEquiv hrel
  -- Step 2: the resultant w.r.t. `X₀`
  set P1 := finSuccEquiv F (m + 1) f1
  set Q1 := finSuccEquiv F (m + 1) g1
  have hP1 : ∀ k, P1.coeff k ≠ 0 → (P1.coeff k).totalDegree + k ≤ a := fun k hk ↦
    ha1 ▸ totalDegree_coeff_finSuccEquiv_add_le f1 k hk
  have hQ1 : ∀ k, Q1.coeff k ≠ 0 → (Q1.coeff k).totalDegree + k ≤ b := fun k hk ↦
    hb1 ▸ totalDegree_coeff_finSuccEquiv_add_le g1 k hk
  have hP1a : P1.coeff a = C ca := by
    have := coeff_finSuccEquiv_totalDegree f1
    rw [ha1] at this; exact this
  have hP1nat : P1.natDegree = a := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hP1a]; exact C_ne_zero.mpr hca))
    by_contra h; have := hP1 k h; omega
  have hQ1nat : Q1.natDegree ≤ b :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      by_contra h; have := hQ1 k h; omega
  set R1 := Polynomial.resultant P1 Q1 a b
  have hR1deg : R1.totalDegree ≤ a * b := totalDegree_resultant_le P1 Q1 a b hP1 hQ1
  have hR1 : R1 ≠ 0 := by
    let _ : StrongNormalizationMonoid (MvPolynomial (Fin (m + 1)) L) :=
      UniqueFactorizationMonoid.strongNormalizationMonoid
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin (m + 1)) L) :=
      UniqueFactorizationMonoid.toNormalizedGCDMonoid _
    have hinj : Function.Injective (map ι : MvPolynomial (Fin (m + 1)) F → _) :=
      map_injective _ (FaithfulSMul.algebraMap_injective F L)
    have hrelL : IsRelPrime (finSuccEquiv L (m + 1) (map ι f1))
        (finSuccEquiv L (m + 1) (map ι g1)) :=
      IsRelPrime.map_mulEquiv (finSuccEquiv L (m + 1)).toMulEquiv hrel1
    rw [finSuccEquiv_map, finSuccEquiv_map] at hrelL
    have hne := resultant_ne_zero_of_isRelPrime (a := a) (b := b)
      (by rw [Polynomial.natDegree_map_eq_of_injective hinj, hP1nat])
      (by rw [Polynomial.coeff_map, hP1a, map_C]; exact C_ne_zero.mpr (by simpa [ι] using hca))
      (Polynomial.natDegree_map_le.trans hQ1nat) hrelL
    rw [Polynomial.resultant_map_map] at hne
    intro h0; exact hne (by rw [show Polynomial.resultant P1 Q1 a b = R1 from rfl, h0, map_zero])
  -- Step 3: make `R` monic in `X₁`
  set d := R1.totalDegree
  obtain ⟨B, hB, hcB⟩ := exists_monic_coords hR1 (lt_of_le_of_lt hR1deg hq)
  have hblk : IsUnit (blockOne B).det := by rw [det_blockOne]; exact hB
  set f2 := linSubst (blockOne B) f1
  set g2 := linSubst (blockOne B) g1
  have ha2 : f2.totalDegree = a := (totalDegree_linSubst hblk f1).trans ha1
  have hb2 : g2.totalDegree = b := (totalDegree_linSubst hblk g1).trans hb1
  set P2 := finSuccEquiv F (m + 1) f2
  set Q2 := finSuccEquiv F (m + 1) g2
  have hP2 : P2 = P1.map (linSubst B : MvPolynomial (Fin (m + 1)) F →+* _) :=
    finSuccEquiv_linSubst_blockOne B f1
  have hQ2 : Q2 = Q1.map (linSubst B : MvPolynomial (Fin (m + 1)) F →+* _) :=
    finSuccEquiv_linSubst_blockOne B g1
  set R2 := Polynomial.resultant P2 Q2 a b
  have hR2 : R2 = linSubst B R1 := by
    rw [show R2 = Polynomial.resultant P2 Q2 a b from rfl, hP2, hQ2,
      Polynomial.resultant_map_map]; rfl
  have hR2top : R2.coeff (Finsupp.single 0 R2.totalDegree) ≠ 0 := by
    rw [hR2, totalDegree_linSubst hB]; exact hcB
  have hP2a : P2.coeff a = C ca := by
    rw [hP2, Polynomial.coeff_map, hP1a]; simp [linSubst]
  have hP2nat : P2.natDegree ≤ a := hP2 ▸ Polynomial.natDegree_map_le.trans hP1nat.le
  have hQ2nat : Q2.natDegree ≤ b := hQ2 ▸ Polynomial.natDegree_map_le.trans hQ1nat
  have hcard : #(commonZeros f g) = #(commonZeros f2 g2) := by
    rw [card_commonZeros_linSubst hblk, card_commonZeros_linSubst hA]
  -- Step 4: slices
  have hslice : ∀ c : Fin m → F,
      #{yx : F × F | eval (pt yx.1 yx.2 c) f2 = 0 ∧ eval (pt yx.1 yx.2 c) g2 = 0} ≤ a * b := by
    intro c
    set sf := sliceHom (L := L) c f2
    set sg := sliceHom (L := L) c g2
    have hsf : toBiv sf = P2.map (thetaHom c) := toBiv_sliceHom c f2
    have hsg : toBiv sg = Q2.map (thetaHom c) := toBiv_sliceHom c g2
    have hsfa : (toBiv sf).coeff a = Polynomial.C (ι ca) := by
      rw [hsf, Polynomial.coeff_map, hP2a]; simp [thetaHom, ι]
    have hιca : ι ca ≠ 0 := by simpa [ι] using hca
    have hsfnat : (toBiv sf).natDegree = a :=
      le_antisymm (hsf ▸ Polynomial.natDegree_map_le.trans hP2nat)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hsfa]; exact Polynomial.C_ne_zero.mpr hιca))
    have hsgnat : (toBiv sg).natDegree ≤ b := hsg ▸ Polynomial.natDegree_map_le.trans hQ2nat
    have hres : Polynomial.resultant (toBiv sf) (toBiv sg) a b ≠ 0 := by
      rw [hsf, hsg, Polynomial.resultant_map_map]
      exact thetaHom_ne_zero c hR2top
    have hunit : IsUnit ((toBiv sf).coeff a) := by
      rw [hsfa]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hιca)
    have hrelS : IsRelPrime (toBiv sf) (toBiv sg) :=
      isRelPrime_of_resultant_ne_zero hsfnat hunit hsgnat hres
    have hrel2 : IsRelPrime sf sg := by
      have := IsRelPrime.map_mulEquiv (toBiv (K := L)).symm.toMulEquiv hrelS
      simpa using this
    have hsf0 : sf ≠ 0 := by
      intro h0
      have : (toBiv sf).coeff a = 0 := by rw [h0, map_zero, Polynomial.coeff_zero]
      rw [hsfa] at this; exact hιca (Polynomial.C_eq_zero.mp this)
    set S := ({yx : F × F | eval (pt yx.1 yx.2 c) f2 = 0 ∧ eval (pt yx.1 yx.2 c) g2 = 0} :
      Finset (F × F))
    set P := S.image fun yx ↦ (![ι yx.1, ι yx.2] : Fin 2 → L)
    have hinjι : Function.Injective ι := FaithfulSMul.algebraMap_injective F L
    have hPcard : #P = #S := by
      refine Finset.card_image_of_injective _ fun p q h ↦ ?_
      have h0 := congrFun h 0; have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext (hinjι h0) (hinjι h1)
    have hPz : ∀ p ∈ P, eval p sf = 0 ∧ eval p sg = 0 := by
      intro p hp
      obtain ⟨yx, hyx, rfl⟩ := Finset.mem_image.mp hp
      simp only [S, mem_filter, mem_univ, true_and] at hyx
      refine ⟨?_, ?_⟩
      · rw [eval_sliceHom, hyx.1, map_zero]
      · rw [eval_sliceHom, hyx.2, map_zero]
    have := card_common_zeros_le hrel2 hsf0 P hPz
    rw [hPcard] at this
    refine this.trans (Nat.mul_le_mul ?_ ?_)
    · exact (totalDegree_sliceHom_le c f2).trans ha2.le
    · exact (totalDegree_sliceHom_le c g2).trans hb2.le
  -- sum over the `q^m` slices
  rw [hcard]
  have hsplit : #(commonZeros f2 g2) = ∑ c : Fin m → F,
      #{yx : F × F | eval (pt yx.1 yx.2 c) f2 = 0 ∧ eval (pt yx.1 yx.2 c) g2 = 0} := by
    rw [show commonZeros f2 g2 = (({p : (F × F) × (Fin m → F) |
        eval (pt p.1.1 p.1.2 p.2) f2 = 0 ∧ eval (pt p.1.1 p.1.2 p.2) g2 = 0} :
          Finset _).map ptEquiv.toEmbedding) by
      ext v
      simp only [commonZeros, mem_filter, mem_univ, true_and, mem_map_equiv]
      have : ptEquiv (ptEquiv.symm v) = v := ptEquiv.apply_symm_apply v
      simp only [ptEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at this ⊢
      rw [this]]
    rw [card_map, card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [card_filter]
  rw [hsplit]
  calc ∑ c : Fin m → F, _ ≤ ∑ _c : Fin m → F, a * b := Finset.sum_le_sum fun c _ ↦ hslice c
    _ = a * b * Fintype.card F ^ m := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]; ring

end FheSchemes.LangWeil
