/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Biv
import FheSchemes.Common.LangWeil.TopForm
import FheSchemes.Common.LangWeil.WeightedDet
import FheSchemes.Common.LangWeil.GaussCoprime

/-!
# Plane Bézout bound

**Theorem** (`card_common_zeros_le`). Let `K` be an infinite field and `f, g ∈ K[X₀, X₁]`
relatively prime with `f ≠ 0`. Then `f` and `g` have at most `deg f · deg g` common zeros
in `K²`.

This is the case `n = 2` of the Bézout inequality that [CM06, Lemma 2.2] takes from
[Hei83]. We prove it by the classical elimination argument: after a generic shear
`(x₀, x₁) ↦ (x₀, x₁ + t·x₀)` the polynomial `f` is monic in `X₀` (up to a constant) and the
projection to the `X₁`-axis is injective on the given common zeros; their `X₁`-coordinates
are then distinct roots of the resultant `Res_{X₀}(f, g)`, which is nonzero (Gauss's lemma)
of degree `≤ deg f · deg g` (`natDegree_resultant_le`).
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {K : Type*} [Field K]

lemma IsRelPrime.map_mulEquiv {R S : Type*} [CommMonoid R] [CommMonoid S] (e : R ≃* S)
    {a b : R} (h : IsRelPrime a b) : IsRelPrime (e a) (e b) := by
  intro d hda hdb
  have h1 : e.symm d ∣ a := by simpa using map_dvd e.symm hda
  have h2 : e.symm d ∣ b := by simpa using map_dvd e.symm hdb
  simpa using (h h1 h2).map e

/-- `linSubst A` for invertible `A`, as an algebra automorphism. -/
noncomputable def linSubstEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (linSubst A) (linSubst A⁻¹)
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [linSubst_linSubst, Matrix.nonsing_inv_mul _ hA, linSubst_one])
    (AlgHom.ext fun f ↦ linSubst_inv_linSubst hA f)

lemma homogeneousComponent_totalDegree_ne_zero {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨s, hs, hsD⟩ := Finset.exists_mem_eq_sup f.support
    (support_nonempty.mpr hf) fun s ↦ s.sum fun _ e ↦ e
  intro h0
  have := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff s) h0
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
  have hdeg : Finsupp.degree s = f.totalDegree := by
    rw [totalDegree, hsD, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rw [ite_eq_left hdeg] at this
  exact (mem_support_iff.mp hs) this

/-- The ring hom `p ↦ p(x, y)` on `K[X][Y]` (`ev2`). -/
noncomputable def ev2Hom (x y : K) : Polynomial (Polynomial K) →+* K :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

lemma ev2Hom_apply (x y : K) (p : Polynomial (Polynomial K)) : ev2Hom x y p = ev2 p x y := rfl

/-- **Plane Bézout bound.** -/
theorem card_common_zeros_le [Infinite K] {f g : MvPolynomial (Fin 2) K}
    (hrel : IsRelPrime f g) (hf0 : f ≠ 0) (P : Finset (Fin 2 → K))
    (hP : ∀ p ∈ P, eval p f = 0 ∧ eval p g = 0) :
    #P ≤ f.totalDegree * g.totalDegree := by
  classical
  set a := f.totalDegree
  set b := g.totalDegree
  -- degenerate case `deg f = 0`: `f` is a nonzero constant, no zeros
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hc := totalDegree_eq_zero_iff_eq_C.mp ha
    set c := f.coeff 0
    have hc0 : c ≠ 0 := by intro h; exact hf0 (by rw [hc, h]; simp)
    have : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ by
      have := (hP p hp).1; rw [hc, eval_C] at this; exact hc0 this
    simp [this]
  -- choose a good shear parameter `t`
  set Ftop := homogeneousComponent a f
  have hFtop : Ftop ≠ 0 := homogeneousComponent_totalDegree_ne_zero hf0
  have hbad1 := finite_bad_shear (homogeneousComponent_isHomogeneous a f) hFtop
  set bad2 : Finset K :=
    (P ×ˢ P).image fun pq ↦ (pq.2 1 - pq.1 1) / (pq.1 0 - pq.2 0)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (hbad1.toFinset ∪ bad2)
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at ht
  obtain ⟨ht1, ht2⟩ := ht
  simp only [Set.mem_ofPred_eq] at ht1
  -- the sheared polynomials
  have hdet : IsUnit (shear t).det := by rw [det_shear]; exact isUnit_one
  set f' := linSubst (shear t) f
  set g' := linSubst (shear t) g
  have ha' : f'.totalDegree = a := totalDegree_linSubst hdet f
  have hb' : g'.totalDegree = b := totalDegree_linSubst hdet g
  have hrel' : IsRelPrime f' g' :=
    IsRelPrime.map_mulEquiv (linSubstEquiv hdet).toMulEquiv hrel
  have hc : f'.coeff (Finsupp.single 0 a) = eval ![1, -t] Ftop := by
    rw [show f'.coeff (Finsupp.single 0 a) = f'.coeff (Finsupp.single 0 f.totalDegree) from rfl,
      coeff_single_linSubst, shear_mulVec_e0]
  set c := eval ![1, -t] Ftop
  -- as polynomials in `X₀` over `K[X₁]`
  set F := toBiv f'
  set G := toBiv g'
  have hFc : F.coeff a = Polynomial.C c := by
    have := coeff_toBiv_totalDegree f'
    rw [ha'] at this; rw [this, hc]
  have hFdeg : ∀ k, F.coeff k ≠ 0 → (F.coeff k).natDegree + k ≤ a := fun k hk ↦
    ha' ▸ natDegree_coeff_toBiv_add_le f' k hk
  have hGdeg : ∀ k, G.coeff k ≠ 0 → (G.coeff k).natDegree + k ≤ b := fun k hk ↦
    hb' ▸ natDegree_coeff_toBiv_add_le g' k hk
  have hFnat : F.natDegree = a := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · by_contra h; have := hFdeg k h; omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hFc]; exact Polynomial.C_ne_zero.mpr ht1
  have hGnat : G.natDegree ≤ b :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      by_contra h; have := hGdeg k h; omega
  -- the resultant
  set R := Polynomial.resultant F G a b
  have hRdeg : R.natDegree ≤ a * b := natDegree_resultant_le F G a b hFdeg hGdeg
  have hR0 : R ≠ 0 := by
    have hF0 : F ≠ 0 := by
      intro h; rw [h] at hFnat; simp at hFnat; omega
    have hrelFG : IsRelPrime F G := IsRelPrime.map_mulEquiv toBiv.toMulEquiv hrel'
    have hcop := isCoprime_map_of_isRelPrime (K := FractionRing (Polynomial K)) hrelFG
      (Or.inl hF0)
    have hinj : Function.Injective (algebraMap (Polynomial K) (FractionRing (Polynomial K))) :=
      IsFractionRing.injective _ _
    have hres := (Polynomial.resultant_eq_zero_iff (f := F.map (algebraMap _ _))
      (g := G.map (algebraMap _ (FractionRing (Polynomial K))))).not.mpr
      (fun h ↦ h.2 hcop)
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hres
    have hres' : Polynomial.resultant F G a G.natDegree ≠ 0 := by
      rw [← hFnat]; intro h; exact hres (by rw [h, map_zero])
    obtain ⟨k, hk⟩ : ∃ k, b = G.natDegree + k := ⟨b - G.natDegree, by omega⟩
    rw [show R = Polynomial.resultant F G a b from rfl, hk,
      Polynomial.resultant_add_right_deg _ _ _ _ k le_rfl, hFc]
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.mpr ht1)) hres'
  -- every common zero gives a root `p₁ + t·p₀` of `R`
  obtain ⟨u, v, -, -, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G
    (m := a) (n := b) hFnat.le hGnat (Or.inl ha.ne')
  have hroot : ∀ p ∈ P, R.eval (p 1 + t * p 0) = 0 := by
    intro p hp
    have hpt : (shear t).mulVec ![p 0, p 1 + t * p 0] = p := by
      ext i; fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct]
    have hF : ev2Hom (p 1 + t * p 0) (p 0) F = 0 := by
      rw [ev2Hom_apply, ev2_toBiv, eval_linSubst, hpt]; exact (hP p hp).1
    have hG : ev2Hom (p 1 + t * p 0) (p 0) G = 0 := by
      rw [ev2Hom_apply, ev2_toBiv, eval_linSubst, hpt]; exact (hP p hp).2
    have := congrArg (ev2Hom (p 1 + t * p 0) (p 0)) huv
    rw [map_add, map_mul, map_mul, hF, hG] at this
    simpa [ev2Hom] using this.symm
  -- injectivity of `p ↦ p₁ + t·p₀` on `P`
  have hinjP : Set.InjOn (fun p : Fin 2 → K ↦ p 1 + t * p 0) P := by
    intro p hp q hq hpq
    simp only at hpq
    by_contra hne
    by_cases h0 : p 0 = q 0
    · apply hne; ext i; fin_cases i
      · exact h0
      · simp only [Fin.mk_one]; rw [h0] at hpq; exact add_right_cancel hpq
    · apply ht2
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have hd : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h0
      simp only
      rw [div_eq_iff hd]
      linear_combination (-1 : K) * hpq
  calc #P ≤ #R.roots.toFinset := by
        refine Finset.card_le_card_of_injOn _ (fun p hp ↦ ?_) hinjP
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hR0).mpr (hroot p hp)
    _ ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ a * b := hRdeg

end FheSchemes.LangWeil
