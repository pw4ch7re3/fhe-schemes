import FheSchemes.Common.LangWeil.FamilyBezout

/-!
# The number `ν` of absolutely irreducible `𝔽_q`-factors ([Sch74, Lemma 5], [CM06, §4])

For `g ∈ 𝔽_q[X, Y]`, `ν(g)` is the number of distinct (up to `𝔽_q^×`) factors of `g` that are
irreducible over `𝔽_q` and absolutely irreducible. [CM06, §4] calls `ν(L)` this number for the
restriction `f_L`.

* `nuAbs_eq_one`: an absolutely irreducible `g` has `ν(g) = 1`.
* `exists_factor_of_le_nuAbs`: if `ν(g) ≥ k ≥ 1` then `g` has an irreducible factor `p` with
  `1 ≤ deg p` and `k · deg p ≤ deg g` ([CM06, §4]: "`f_L` has an absolutely irreducible factor
  of degree at most `D_j := ⌊δ/(j+1)⌋`").
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `ν(g)`: the number of association classes of factors of `g` that are irreducible over
`𝔽_q` and absolutely irreducible ([Sch74, Lemma 5]). -/
noncomputable def nuAbs (g : MvPolynomial (Fin 2) F) : ℕ :=
  Set.ncard {a : Associates (MvPolynomial (Fin 2) F) |
    ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ g}

/-- Absolute irreducibility implies irreducibility over `𝔽_q`. -/
lemma AbsIrreducible.irreducible {n : ℕ} {g : MvPolynomial (Fin n) F} (hg : AbsIrreducible g) :
    Irreducible g := by
  have hunit : ∀ a : MvPolynomial (Fin n) F,
      IsUnit (map (algebraMap F (AlgebraicClosure F)) a) → IsUnit a := by
    intro a ha
    have h0 : (map (algebraMap F (AlgebraicClosure F)) a).totalDegree = 0 := by
      rcases Nat.eq_zero_or_pos (map (algebraMap F (AlgebraicClosure F)) a).totalDegree with
        h | h
      · exact h
      · exfalso
        obtain ⟨u, hu⟩ := ha
        have hdeg := totalDegree_mul_of_isDomain (u.ne_zero) (Units.ne_zero u⁻¹)
        rw [Units.mul_inv, totalDegree_one] at hdeg
        rw [← hu] at h
        omega
    rw [totalDegree_map_algebraMap] at h0
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [map_zero] at ha; exact not_isUnit_zero ha
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0]
    have : a.coeff 0 ≠ 0 := by intro hc; rw [hc, C_0] at h0; exact ha0 h0
    exact (isUnit_iff_ne_zero.mpr this).map C
  refine ⟨fun hu ↦ hg.not_isUnit (hu.map _), fun a b hab ↦ ?_⟩
  have := hg.isUnit_or_isUnit (by rw [hab, map_mul])
  rcases this with h | h
  · exact Or.inl (hunit a h)
  · exact Or.inr (hunit b h)

/-- **`ν = 1` for an absolutely irreducible polynomial.** -/
theorem nuAbs_eq_one {g : MvPolynomial (Fin 2) F} (hg : AbsIrreducible g) : nuAbs g = 1 := by
  have hirr := hg.irreducible
  have : {a : Associates (MvPolynomial (Fin 2) F) |
      ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ g} =
      {Associates.mk g} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl, hp, -, hpg⟩
      exact Associates.mk_eq_mk_iff_associated.mpr (hp.associated_of_dvd hirr hpg)
    · rintro rfl
      exact ⟨g, rfl, hirr, hg, dvd_rfl⟩
  rw [nuAbs, this, Set.ncard_singleton]

lemma totalDegree_finset_prod_eq {ι σ K : Type*} [Field K] (T : Finset ι)
    (q : ι → MvPolynomial σ K) (h : ∀ a ∈ T, q a ≠ 0) :
    (∏ a ∈ T, q a).totalDegree = ∑ a ∈ T, (q a).totalDegree := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, totalDegree_mul_of_isDomain
      (h b (Finset.mem_insert_self b s)) (Finset.prod_ne_zero_iff.mpr fun a ha ↦
        h a (Finset.mem_insert_of_mem ha)),
      ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha))]

/-- **A factor of small degree** ([CM06, §4]): if `ν(g) ≥ k ≥ 1` and `g ≠ 0`, some factor `p`
counted by `ν` has `1 ≤ deg p` and `k · deg p ≤ deg g`. -/
theorem exists_factor_of_le_nuAbs {g : MvPolynomial (Fin 2) F} (hg : g ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hν : k ≤ nuAbs g) :
    ∃ p, Irreducible p ∧ AbsIrreducible p ∧ p ∣ g ∧ 1 ≤ p.totalDegree ∧
      k * p.totalDegree ≤ g.totalDegree := by
  classical
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 2) F) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin 2) F) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  set S := {a : Associates (MvPolynomial (Fin 2) F) |
    ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ g}
  have hfin : S.Finite := Set.finite_of_ncard_pos (lt_of_lt_of_le Nat.one_pos (hk.trans hν))
  obtain ⟨t, htS, htk⟩ := Set.exists_subset_card_eq hν
  have htfin : t.Finite := hfin.subset htS
  set T := htfin.toFinset
  have hTk : T.card = k := by rw [← htk, Set.ncard_eq_toFinset_card t htfin]
  -- representatives
  have hrep : ∀ a ∈ T, ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ g :=
    fun a ha ↦ htS (htfin.mem_toFinset.mp ha)
  choose! rep hrepmk hrepirr hrepabs hrepdvd using hrep
  -- the representatives are pairwise relatively prime
  have hpair : (T : Set _).Pairwise (fun a b ↦ IsRelPrime (rep a) (rep b)) := by
    intro a ha b hb hab
    rw [(hrepirr a ha).isRelPrime_iff_not_dvd]
    intro hdvd
    apply hab
    rw [← hrepmk a ha, ← hrepmk b hb]
    exact Associates.mk_eq_mk_iff_associated.mpr
      ((hrepirr a ha).associated_of_dvd (hrepirr b hb) hdvd)
  have hprod : (∏ a ∈ T, rep a) ∣ g := Finset.prod_dvd_of_isRelPrime hpair hrepdvd
  -- degrees
  have hne : ∀ a ∈ T, rep a ≠ 0 := fun a ha ↦ (hrepirr a ha).ne_zero
  have hdegprod := totalDegree_finset_prod_eq T rep hne
  have hdegle : ∑ a ∈ T, (rep a).totalDegree ≤ g.totalDegree := by
    obtain ⟨c, hc⟩ := hprod
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hg hc
    rw [← hdegprod, hc, totalDegree_mul_of_isDomain
      (Finset.prod_ne_zero_iff.mpr hne) hc0]
    omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image T (fun a ↦ (rep a).totalDegree) hTne
  refine ⟨rep a0, hrepirr a0 ha0, hrepabs a0 ha0, hrepdvd a0 ha0,
    totalDegree_pos_of_irreducible (hrepirr a0 ha0), ?_⟩
  calc k * (rep a0).totalDegree = ∑ _a ∈ T, (rep a0).totalDegree := by
        rw [Finset.sum_const, hTk, smul_eq_mul]
    _ ≤ ∑ a ∈ T, (rep a).totalDegree := Finset.sum_le_sum hmin
    _ ≤ g.totalDegree := hdegle

end FheSchemes.LangWeil
