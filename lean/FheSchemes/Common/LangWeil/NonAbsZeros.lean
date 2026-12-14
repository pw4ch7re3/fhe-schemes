/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Frobenius
import FheSchemes.Common.LangWeil.FamilyBezout

/-!
# Rational points of a plane curve that is not absolutely irreducible ([Sch74, Lemma 5])

In the proof of [Sch74, Lemma 5] the factors `f_i` of `f` over `𝔽̄_q` which are not defined
over `𝔽_q` contribute at most `d_i²` rational zeros (by the Corollary to [Sch74, Lemma 3]).
We prove the corresponding statement for an `𝔽_q`-irreducible `p` that is not absolutely
irreducible (`zeroCount_le_of_not_absIrreducible`): `#{x ∈ 𝔽_q² : p(x) = 0} ≤ (deg p)²`.

Proof. Let `π` be an irreducible factor of `p` over `𝔽̄_q` and `π^φ` its Frobenius conjugate,
also an irreducible factor. If `π^φ` were associated to `π`, a scalar multiple of `π` would be
fixed by the Frobenius, hence defined over `𝔽_q` (`exists_eq_map_of_frobMap`), and it would
divide `p` over `𝔽_q` (`dvd_of_map_dvd_map`): then `p` would be associated to it, i.e.
absolutely irreducible. So `π`, `π^φ` are relatively prime. A rational zero `x` of `p` is a zero
of some factor `π`, and then of `π^φ` (`π^φ(x) = π(x)^q`); by the plane Bézout bound
(`card_common_zeros_le`) each `π` accounts for at most `(deg π)²` zeros, and
`Σ (deg π)² ≤ (Σ deg π)² = (deg p)²`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "K" => AlgebraicClosure F

omit [DecidableEq F] in
/-- The Frobenius conjugate of an irreducible factor of a non-absolutely irreducible
`𝔽_q`-irreducible `p` is not associated to it. -/
theorem not_associated_frobMap {n : ℕ} {p : MvPolynomial (Fin n) F} (hp : Irreducible p)
    (hna : ¬ AbsIrreducible p) {π : MvPolynomial (Fin n) K} (hπ : Irreducible π)
    (hπp : π ∣ map (algebraMap F K) p) : ¬ Associated (frobMap (Fin n) π) π := by
  rintro ⟨v, hv⟩
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hψ0 : frobMap (Fin n) π ≠ 0 := by
    intro h; exact hπ0 ((frobMap (Fin n)).injective (h.trans (map_zero _).symm))
  -- the unit `v` is a constant `C c`
  obtain ⟨c, hc⟩ : ∃ c, (v : MvPolynomial (Fin n) K) = C c := by
    have hdeg := congrArg totalDegree hv
    rw [totalDegree_mul_of_isDomain hψ0 v.ne_zero, totalDegree_frobMap] at hdeg
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  rw [hc] at hv
  -- a coefficient of `π`
  obtain ⟨m, hm⟩ : ∃ m, π.coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hπ0 (MvPolynomial.ext _ _ h)
  set a := π.coeff m
  have ha : c * frobK F a = a := by
    have := congrArg (fun r ↦ r.coeff m) hv
    rwa [mul_comm, coeff_C_mul, frobMap_apply, coeff_map] at this
  have hfa : frobK F a ≠ 0 := by
    intro h; exact hm (by simpa [h] using ha.symm)
  -- `π' = a⁻¹ π` is fixed by the Frobenius
  set π' := C a⁻¹ * π with hπ'def
  have hinv : (frobK F a)⁻¹ = a⁻¹ * c := by
    field_simp
    rw [mul_comm]; exact ha.symm
  have hfix : frobMap (Fin n) π' = π' := by
    calc frobMap (Fin n) π' = C (frobK F a)⁻¹ * frobMap (Fin n) π := by
          simp only [π', map_mul, frobMap_apply, map_C, map_inv₀]; rfl
      _ = C a⁻¹ * (frobMap (Fin n) π * C c) := by rw [hinv, C_mul]; ring
      _ = π' := by rw [hv]
  obtain ⟨π0, hπ0'⟩ := exists_eq_map_of_frobMap hfix
  have hCa : (C a⁻¹ : MvPolynomial (Fin n) K) ≠ 0 := C_ne_zero.mpr (inv_ne_zero hm)
  have hπ'0 : π' ≠ 0 := mul_ne_zero hCa hπ0
  have hCu : IsUnit (C a⁻¹ : MvPolynomial (Fin n) K) := (isUnit_iff_ne_zero.mpr (inv_ne_zero hm)).map C
  have hassoc : Associated π π' := by
    obtain ⟨u, hu⟩ := hCu
    refine ⟨u, ?_⟩
    rw [hu, hπ'def, mul_comm]
  have hπ'irr : Irreducible π' := hassoc.irreducible hπ
  have hπ0ne : π0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ0'
    exact hπ'0 hπ0'.symm
  have hdvd : π0 ∣ p := dvd_of_map_dvd_map hπ0ne (by rw [hπ0']; exact hassoc.symm.dvd.trans hπp)
  obtain ⟨k, hk⟩ := hdvd
  rcases hp.isUnit_or_isUnit hk with hu | hu
  · exact hπ'irr.not_isUnit (hπ0' ▸ hu.map (map (algebraMap F K)))
  · apply hna
    have : map (algebraMap F K) p = π' * map (algebraMap F K) k := by rw [hk, map_mul, hπ0']
    unfold AbsIrreducible
    rw [this]
    exact (irreducible_mul_isUnit (hu.map _)).mpr hπ'irr

omit [DecidableEq F] in
lemma sum_sq_le_sq_sum {ι : Type*} (T : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ T, a i ^ 2 ≤ (∑ i ∈ T, a i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- **[Sch74, Lemma 5], the non-absolutely irreducible factors**: an `𝔽_q`-irreducible
`p ∈ 𝔽_q[X, Y]` which is not absolutely irreducible has at most `(deg p)²` zeros in `𝔽_q²`. -/
theorem zeroCount_le_of_not_absIrreducible {p : MvPolynomial (Fin 2) F} (hp : Irreducible p)
    (hna : ¬ AbsIrreducible p) : zeroCount p ≤ p.totalDegree ^ 2 := by
  classical
  set P := map (algebraMap F K) p with hPdef
  have hP0 : P ≠ 0 := by
    intro h
    exact hp.ne_zero (map_injective _ (algebraMap F K).injective (h.trans (map_zero _).symm))
  set s := UniqueFactorizationMonoid.factors P
  set T := s.toFinset
  have hirr : ∀ π ∈ T, Irreducible π := fun π hπ ↦
    UniqueFactorizationMonoid.irreducible_of_factor π (Multiset.mem_toFinset.mp hπ)
  have hdvd : ∀ π ∈ T, π ∣ P := fun π hπ ↦
    UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hπ)
  set emb : (Fin 2 → F) → (Fin 2 → K) := fun x i ↦ algebraMap F K (x i)
  have hemb : Function.Injective emb := fun x y h ↦ funext fun i ↦
    (algebraMap F K).injective (congrFun h i)
  set S : MvPolynomial (Fin 2) K → Finset (Fin 2 → F) := fun π ↦
    {x | eval (emb x) π = 0 ∧ eval (emb x) (frobMap (Fin 2) π) = 0}
  -- every zero lies on some factor and on its conjugate
  have hcover : zeroSet p ⊆ T.biUnion S := by
    intro x hx
    simp only [zeroSet, mem_filter, mem_univ, true_and] at hx
    have hPx : eval (emb x) P = 0 := by
      have := eval_map_algebraMap (L := K) x p
      rw [hx, map_zero] at this
      exact this
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP0
    have hprod : eval (emb x) s.prod = 0 := by
      rw [← hu, map_mul] at hPx
      rcases mul_eq_zero.mp hPx with h | h
      · exact h
      · exact absurd h ((u.isUnit.map (eval (emb x))).ne_zero)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨π, hπs, hπx⟩ := hprod
    refine mem_biUnion.mpr ⟨π, Multiset.mem_toFinset.mpr hπs, ?_⟩
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨hπx, ?_⟩
    rw [eval_frobMap, hπx, map_zero]
  -- each factor accounts for at most `(deg π)²` zeros
  have hcard : ∀ π ∈ T, #(S π) ≤ π.totalDegree ^ 2 := by
    intro π hπ
    have hπirr := hirr π hπ
    have hψirr : Irreducible (frobMap (Fin 2) π) :=
      (MulEquiv.irreducible_iff (frobMap (Fin 2) (F := F))).mpr hπirr
    have hrel : IsRelPrime π (frobMap (Fin 2) π) := by
      rw [hπirr.isRelPrime_iff_not_dvd]
      intro h
      exact not_associated_frobMap hp hna hπirr (hdvd π hπ)
        (hπirr.associated_of_dvd hψirr h).symm
    have h := card_common_zeros_le hrel hπirr.ne_zero ((S π).image emb) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      simpa [S] using hx)
    rw [card_image_of_injective _ hemb, totalDegree_frobMap] at h
    rwa [sq]
  -- sum over the factors
  have hsumdeg : ∑ π ∈ T, π.totalDegree ≤ p.totalDegree := by
    have h1 : ∑ π ∈ T, π.totalDegree ≤ (s.map totalDegree).sum := by
      rw [Finset.sum_multiset_map_count]
      refine Finset.sum_le_sum fun π hπ ↦ ?_
      have : 1 ≤ s.count π := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hπ)
      rw [smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ this
    have h0 : ∀ π ∈ s, π ≠ 0 := fun π hπ ↦
      (UniqueFactorizationMonoid.irreducible_of_factor π hπ).ne_zero
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP0
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h ↦ h0 0 h rfl)
    have h2 : (s.map totalDegree).sum ≤ P.totalDegree := by
      rw [← totalDegree_multiset_prod s h0, ← hu, totalDegree_mul_of_isDomain hprod u.ne_zero]
      exact Nat.le_add_right _ _
    rw [hPdef, totalDegree_map_algebraMap] at h2
    exact h1.trans h2
  calc zeroCount p ≤ #(T.biUnion S) := card_le_card hcover
    _ ≤ ∑ π ∈ T, #(S π) := card_biUnion_le
    _ ≤ ∑ π ∈ T, π.totalDegree ^ 2 := Finset.sum_le_sum hcard
    _ ≤ (∑ π ∈ T, π.totalDegree) ^ 2 := sum_sq_le_sq_sum T _
    _ ≤ p.totalDegree ^ 2 := Nat.pow_le_pow_left hsumdeg 2

end FheSchemes.LangWeil
