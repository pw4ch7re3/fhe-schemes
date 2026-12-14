/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Thm52
import FheSchemes.Common.LangWeil.NonAbsZeros

/-!
# [Sch74, Lemma 5] = [CM06, Lemma 5.1] from the Weil bound

**[Sch74, Lemma 5]**: for `g ∈ 𝔽_q[X, Y]` of degree `d > 0` with `ν` distinct absolutely
irreducible `𝔽_q`-factors, `|N − νq| ≤ ω(q, d) + d²`.

Schmidt's proof, which we follow: write the distinct irreducible `𝔽_q`-factors of `g` as
`p₁, …, p_k`, the first `ν` absolutely irreducible. Then
* `|N(pᵢ) − q| ≤ ω(q, dᵢ)` for `i ≤ ν` by the Weil bound for absolutely irreducible plane
  curves ([Sch74, (15)]; here the hypothesis `WeilPlane`, proved in a later file);
* `N(pᵢ) ≤ dᵢ²` for `i > ν` (`zeroCount_le_of_not_absIrreducible`; Schmidt uses the
  Corollary to his Lemma 3, we use the Frobenius, see `NonAbsZeros`);
* `#(Z(pᵢ) ∩ Z(pⱼ)) ≤ dᵢdⱼ` for `i ≠ j ≤ ν` ([Sch74, Lemma 3]; `card_common_zeros_le`);
* `Σ (dᵢ − 1)(dᵢ − 2) ≤ (d − 1)(d − 2)` and `Σ dᵢ ≤ d`;
and inclusion–exclusion (`sum_card_le_card_biUnion_add`) gives both inequalities.

The Weil bound is taken in the affine form `|N − q| ≤ ω(q, e) = (e−1)(e−2)√q + e + 1` of
[CM06, Lemma 5.1] (Schmidt's `α(q, e) = (e−1)(e−2)√q + e` would also do).
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "K" => AlgebraicClosure F

variable (F) in
/-- **The Weil bound for absolutely irreducible plane curves** ([Sch74, (15)], [Wei48]) in the
form used by [CM06, Lemma 5.1]: `|N(h) − q| ≤ ω(q, deg h)` for absolutely irreducible
`h ∈ 𝔽_q[X, Y]`. -/
def WeilPlane : Prop :=
  ∀ h : MvPolynomial (Fin 2) F, AbsIrreducible h →
    |(zeroCount h : ℝ) - Fintype.card F| ≤ omegaW (Fintype.card F) h.totalDegree

lemma planeZeros_eq_zeroCount (g : MvPolynomial (Fin 2) F) : planeZeros g = zeroCount g := by
  classical
  unfold planeZeros zeroCount zeroSet
  refine card_bij (fun st _ ↦ ![st.1, st.2]) ?_ ?_ ?_
  · intro st hst; simpa using hst
  · intro a _ b _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  · intro x hx
    refine ⟨(x 0, x 1), ?_, ?_⟩
    · have : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      simpa [this] using hx
    · funext i; fin_cases i <;> rfl

/-- **Inclusion–exclusion (Bonferroni)**: `Σ #Zᵢ ≤ #⋃ Zᵢ + Σ_{i ≠ j} #(Zᵢ ∩ Zⱼ)`. -/
lemma sum_card_le_card_biUnion_add {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (Z : ι → Finset α) :
    ∑ i ∈ s, #(Z i) ≤ #(s.biUnion Z) + ∑ i ∈ s, ∑ j ∈ s.erase i, #(Z i ∩ Z j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, biUnion_insert, sum_insert ha, erase_insert ha]
    have hun := card_union_add_card_inter (Z a) (s.biUnion Z)
    have hint : #(Z a ∩ s.biUnion Z) ≤ ∑ j ∈ s, #(Z a ∩ Z j) := by
      rw [inter_biUnion]; exact card_biUnion_le
    have hmono : ∑ i ∈ s, ∑ j ∈ s.erase i, #(Z i ∩ Z j) ≤
        ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, #(Z i ∩ Z j) :=
      sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg
        (erase_subset_erase _ (subset_insert _ _)) (fun _ _ _ ↦ Nat.zero_le _)
    omega

omit [Fintype F] [DecidableEq F] in
lemma AbsIrreducible.of_associated {p p' : MvPolynomial (Fin 2) F} (h : Associated p p')
    (hp : AbsIrreducible p) : AbsIrreducible p' := by
  obtain ⟨u, hu⟩ := h
  unfold AbsIrreducible at hp ⊢
  rw [← hu, map_mul]
  exact (irreducible_mul_isUnit (u.isUnit.map _)).mpr hp

/-- **[Sch74, Lemma 3]** for two non-associated absolutely irreducible factors. -/
lemma card_zeroSet_inter_le {p p' : MvPolynomial (Fin 2) F} (hp : AbsIrreducible p)
    (hp' : AbsIrreducible p') (hn : ¬ Associated p p') :
    #(zeroSet p ∩ zeroSet p') ≤ p.totalDegree * p'.totalDegree := by
  classical
  have hrel : IsRelPrime (map (algebraMap F K) p) (map (algebraMap F K) p') := by
    rw [Irreducible.isRelPrime_iff_not_dvd hp]
    intro h
    have hd := dvd_of_map_dvd_map hp.irreducible.ne_zero h
    exact hn (hp.irreducible.associated_of_dvd hp'.irreducible hd)
  set emb : (Fin 2 → F) → (Fin 2 → K) := fun x i ↦ algebraMap F K (x i)
  have hemb : Function.Injective emb := fun x y h ↦ funext fun i ↦
    (algebraMap F K).injective (congrFun h i)
  have h := card_common_zeros_le hrel hp.ne_zero ((zeroSet p ∩ zeroSet p').image emb) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    simp only [zeroSet, mem_inter, mem_filter, mem_univ, true_and] at hx
    have e1 := eval_map_algebraMap (L := K) x p
    have e2 := eval_map_algebraMap (L := K) x p'
    rw [hx.1, map_zero] at e1
    rw [hx.2, map_zero] at e2
    exact ⟨e1, e2⟩)
  rwa [card_image_of_injective _ hemb, totalDegree_map_algebraMap,
    totalDegree_map_algebraMap] at h

/-- `(e − 1)(e − 2)` is superadditive and monotone on positive integers:
`Σ (eᵢ − 1)(eᵢ − 2) ≤ (D − 1)(D − 2)` when `eᵢ ≥ 1`, `Σ eᵢ ≤ D`, `D ≥ 1`. -/
lemma sum_h_le {ι : Type*} (s : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ s, 1 ≤ e i) {D : ℕ}
    (hD1 : 1 ≤ D) (hD : ∑ i ∈ s, e i ≤ D) :
    ∑ i ∈ s, ((e i : ℝ) - 1) * ((e i : ℝ) - 2) ≤ ((D : ℝ) - 1) * ((D : ℝ) - 2) := by
  classical
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ((a : ℝ) - 1) * ((a : ℝ) - 2) ≤ ((b : ℝ) - 1) * ((b : ℝ) - 2) := by
    intro a b ha hab
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    rcases Nat.lt_or_ge (a + b) 3 with h | h
    · have : a = b := by omega
      rw [this]
    · have h3 : (3 : ℝ) ≤ a + b := by exact_mod_cast h
      nlinarith
  -- superadditivity
  have hsup : ∀ t ⊆ s, t.Nonempty →
      ∑ i ∈ t, ((e i : ℝ) - 1) * ((e i : ℝ) - 2) ≤
        ((∑ i ∈ t, e i : ℕ) - 1 : ℝ) * ((∑ i ∈ t, e i : ℕ) - 2 : ℝ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ h; exact absurd h (by simp)
    | insert a t ha ih =>
      intro hts _
      rw [sum_insert ha, sum_insert ha]
      rcases t.eq_empty_or_nonempty with ht | ht
      · subst ht; simp
      · have hih := ih ((subset_insert _ _).trans hts) ht
        have hea : (1 : ℝ) ≤ e a := by exact_mod_cast he a (hts (mem_insert_self a t))
        have hT : (1 : ℝ) ≤ ((∑ i ∈ t, e i : ℕ) : ℝ) := by
          obtain ⟨b, hb⟩ := ht
          have := he b (hts (mem_insert_of_mem hb))
          exact_mod_cast le_trans this (single_le_sum (fun _ _ ↦ Nat.zero_le _) hb)
        push_cast at hih hT ⊢
        nlinarith
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [sum_empty]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    rcases Nat.lt_or_ge D 2 with h | h
    · have : D = 1 := by omega
      subst this; norm_num
    · have : (2 : ℝ) ≤ D := by exact_mod_cast h
      nlinarith
  · refine (hsup s subset_rfl hs).trans ?_
    have h1 : 1 ≤ ∑ i ∈ s, e i := by
      obtain ⟨b, hb⟩ := hs
      exact le_trans (he b hb) (single_le_sum (fun _ _ ↦ Nat.zero_le _) hb)
    exact hmono _ _ h1 hD

/-- **[Sch74, Lemma 5] = [CM06, Lemma 5.1]**, from the Weil bound for absolutely irreducible
plane curves. -/
theorem sch74_lemma_5 (hW : WeilPlane F) : Sch74Lemma5 F := by
  classical
  intro g hd
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin 2) F) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  rw [planeZeros_eq_zeroCount]
  set d := g.totalDegree with hddef
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hg0 : g ≠ 0 := by rintro rfl; simp [d] at hd
  set s := UniqueFactorizationMonoid.normalizedFactors g
  set T := s.toFinset
  have hirr : ∀ π ∈ T, Irreducible π := fun π hπ ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have hdvd : ∀ π ∈ T, π ∣ g := fun π hπ ↦
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hπ)
  have hdist : ∀ π ∈ T, ∀ π' ∈ T, Associated π π' → π = π' := by
    intro π hπ π' hπ' h
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ),
      ← UniqueFactorizationMonoid.normalize_normalized_factor π' (Multiset.mem_toFinset.mp hπ')]
    exact normalize_eq_normalize_iff.mpr ⟨h.dvd, h.symm.dvd⟩
  have hpos : ∀ π ∈ T, 1 ≤ π.totalDegree := fun π hπ ↦
    totalDegree_pos_of_irreducible (hirr π hπ)
  set Ta := T.filter AbsIrreducible with hTa
  set Tn := T.filter (fun π ↦ ¬ AbsIrreducible π) with hTn
  -- `ν` counts `Ta`
  have hν : nuAbs g = #Ta := by
    unfold nuAbs
    have : {a : Associates (MvPolynomial (Fin 2) F) |
        ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ g} =
        ((Ta.image Associates.mk : Finset _) : Set _) := by
      ext a
      simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, Ta, mem_filter]
      constructor
      · rintro ⟨p, rfl, hp, hpa, hpg⟩
        obtain ⟨π, hπ, hpπ⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hg0 hp hpg
        exact ⟨π, ⟨Multiset.mem_toFinset.mpr hπ, hpa.of_associated hpπ⟩,
          Associates.mk_eq_mk_iff_associated.mpr hpπ.symm⟩
      · rintro ⟨π, ⟨hπ, hπa⟩, rfl⟩
        exact ⟨π, rfl, hirr π hπ, hπa, hdvd π hπ⟩
    rw [this, Set.ncard_coe_finset, card_image_of_injOn]
    intro π hπ π' hπ' h
    exact hdist π (mem_filter.mp hπ).1 π' (mem_filter.mp hπ').1
      (Associates.mk_eq_mk_iff_associated.mp h)
  rw [hν]
  -- the zeros of `g` are the zeros of its factors
  have hcover : zeroSet g = T.biUnion zeroSet := by
    ext x
    simp only [zeroSet, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hg0
      have h0 : eval x s.prod = 0 := by
        rw [← hu, map_mul] at hx
        rcases mul_eq_zero.mp hx with h | h
        · exact h
        · exact absurd h (u.isUnit.map (eval x)).ne_zero
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨π, hπ, hπx⟩ := h0
      exact ⟨π, Multiset.mem_toFinset.mpr hπ, hπx⟩
    · rintro ⟨π, hπ, hπx⟩
      obtain ⟨k, hk⟩ := hdvd π hπ
      rw [hk, map_mul, hπx, zero_mul]
  -- degrees
  have hsumdeg : ∑ π ∈ T, π.totalDegree ≤ d := by
    have h1 : ∑ π ∈ T, π.totalDegree ≤ (s.map totalDegree).sum := by
      rw [Finset.sum_multiset_map_count]
      refine Finset.sum_le_sum fun π hπ ↦ ?_
      have : 1 ≤ s.count π := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hπ)
      rw [smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ this
    have h0 : ∀ π ∈ s, π ≠ 0 := fun π hπ ↦
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor π hπ).ne_zero
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hg0
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h ↦ h0 0 h rfl)
    have h2 : (s.map totalDegree).sum ≤ d := by
      rw [← totalDegree_multiset_prod s h0, hddef, ← hu,
        totalDegree_mul_of_isDomain hprod u.ne_zero]
      exact Nat.le_add_right _ _
    exact h1.trans h2
  set A : ℕ := ∑ π ∈ Ta, π.totalDegree with hAdef
  set B : ℕ := ∑ π ∈ Tn, π.totalDegree with hBdef
  have hAB : A + B ≤ d := by
    rw [hAdef, hBdef, sum_filter_add_sum_filter_not]; exact hsumdeg
  have hνA : #Ta ≤ A := by
    have := Finset.card_nsmul_le_sum Ta (fun π ↦ π.totalDegree) 1
      (fun π hπ ↦ hpos π (mem_filter.mp hπ).1)
    simpa using this
  have hνsq : #Ta ≤ ∑ π ∈ Ta, π.totalDegree ^ 2 := by
    have := Finset.card_nsmul_le_sum Ta (fun π ↦ π.totalDegree ^ 2) 1
      (fun π hπ ↦ Nat.one_le_pow _ _ (hpos π (mem_filter.mp hπ).1))
    simpa using this
  -- non-absolutely irreducible factors
  have hTn : ∑ π ∈ Tn, zeroCount π ≤ B ^ 2 :=
    (Finset.sum_le_sum fun π hπ ↦ zeroCount_le_of_not_absIrreducible
      (hirr π (mem_filter.mp hπ).1) (mem_filter.mp hπ).2).trans (sum_sq_le_sq_sum Tn _)
  -- upper estimate for `N`
  have hup : zeroCount g ≤ ∑ π ∈ Ta, zeroCount π + B ^ 2 := by
    calc zeroCount g = #(T.biUnion zeroSet) := by rw [zeroCount, hcover]
      _ ≤ ∑ π ∈ T, zeroCount π := card_biUnion_le
      _ = ∑ π ∈ Ta, zeroCount π + ∑ π ∈ Tn, zeroCount π :=
        (sum_filter_add_sum_filter_not T _ _).symm
      _ ≤ _ := by omega
  -- lower estimate (inclusion–exclusion and [Sch74, Lemma 3])
  have hlow : ∑ π ∈ Ta, zeroCount π ≤
      zeroCount g + ∑ π ∈ Ta, ∑ π' ∈ Ta.erase π, π.totalDegree * π'.totalDegree := by
    refine (sum_card_le_card_biUnion_add Ta zeroSet).trans (add_le_add ?_ ?_)
    · rw [zeroCount, hcover]
      exact card_le_card (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
    · refine sum_le_sum fun π hπ ↦ sum_le_sum fun π' hπ' ↦ ?_
      have hπT := (mem_filter.mp hπ)
      have hπ'T := (mem_filter.mp (mem_of_mem_erase hπ'))
      refine card_zeroSet_inter_le hπT.2 hπ'T.2 fun h ↦ ?_
      exact (ne_of_mem_erase hπ') (hdist π hπT.1 π' hπ'T.1 h).symm
  -- the pair sum is `A² − Σ dᵢ²`
  have hpair : ((∑ π ∈ Ta, ∑ π' ∈ Ta.erase π, π.totalDegree * π'.totalDegree : ℕ) : ℝ) =
      (A : ℝ) ^ 2 - ∑ π ∈ Ta, (π.totalDegree : ℝ) ^ 2 := by
    push_cast
    have : ∀ π ∈ Ta, ∑ π' ∈ Ta.erase π, (π.totalDegree : ℝ) * π'.totalDegree =
        π.totalDegree * ((A : ℝ) - π.totalDegree) := by
      intro π hπ
      rw [← mul_sum, sum_erase_eq_sub hπ, hAdef]
      push_cast; ring
    rw [sum_congr rfl this, hAdef]
    push_cast
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq]
  -- Weil for the absolutely irreducible factors
  have hWa : ∀ π ∈ Ta, |(zeroCount π : ℝ) - q| ≤ omegaW q π.totalDegree := fun π hπ ↦
    hW π (mem_filter.mp hπ).2
  set sq := Real.sqrt q
  have hω : ∑ π ∈ Ta, omegaW q π.totalDegree =
      sq * ∑ π ∈ Ta, ((π.totalDegree : ℝ) - 1) * ((π.totalDegree : ℝ) - 2) + A + #Ta := by
    simp only [omegaW, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one, hAdef]
    push_cast; ring
  have hH := sum_h_le Ta (fun π ↦ π.totalDegree) (fun π hπ ↦ hpos π (mem_filter.mp hπ).1) hd
    ((show A ≤ d by omega))
  have hupR : ∑ π ∈ Ta, (zeroCount π : ℝ) ≤ #Ta * q + ∑ π ∈ Ta, omegaW q π.totalDegree := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun π hπ ↦ by linarith [(abs_le.mp (hWa π hπ)).2]
  have hlowR : (#Ta : ℝ) * q - ∑ π ∈ Ta, omegaW q π.totalDegree ≤ ∑ π ∈ Ta, (zeroCount π : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_le_sum fun π hπ ↦ by linarith [(abs_le.mp (hWa π hπ)).1]
  have hup' : (zeroCount g : ℝ) ≤ ∑ π ∈ Ta, (zeroCount π : ℝ) + (B : ℝ) ^ 2 := by
    exact_mod_cast hup
  have hlow' : ∑ π ∈ Ta, (zeroCount π : ℝ) ≤ zeroCount g +
      ((∑ π ∈ Ta, ∑ π' ∈ Ta.erase π, π.totalDegree * π'.totalDegree : ℕ) : ℝ) := by
    exact_mod_cast hlow
  rw [hpair] at hlow'
  have hνsq' : (#Ta : ℝ) ≤ ∑ π ∈ Ta, (π.totalDegree : ℝ) ^ 2 := by exact_mod_cast hνsq
  have hνA' : (#Ta : ℝ) ≤ A := by exact_mod_cast hνA
  have hAB' : (A : ℝ) + B ≤ d := by exact_mod_cast hAB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg q
  have hHs := mul_le_mul_of_nonneg_left hH hsq0
  have hωd : omegaW q d + (d : ℝ) ^ 2 =
      sq * (((d : ℝ) - 1) * ((d : ℝ) - 2)) + d + 1 + (d : ℝ) ^ 2 := by
    simp only [omegaW]; ring
  rw [hωd, abs_le]
  constructor
  · -- `νq − N ≤ …`
    have hA2 : (A : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  · -- `N − νq ≤ …`
    have hkey : (A : ℝ) + #Ta + (B : ℝ) ^ 2 ≤ d + 1 + (d : ℝ) ^ 2 := by
      have hBd : (B : ℝ) ≤ d - A := by linarith
      have hB2 : (B : ℝ) ^ 2 ≤ B * (d - A) := by nlinarith
      rcases le_or_gt (2 : ℝ) d with h2 | h2
      · nlinarith
      · nlinarith
    nlinarith

/-- **[CM06, Theorem 5.2] from the Weil bound for plane curves** (`WeilPlane`): for an
absolutely irreducible `f ∈ 𝔽_q[X₁, …, X_n]` (`n ≥ 2`) of degree `δ`,
`|N − q^{n−1}| ≤ (δ − 1)(δ − 2) q^{n−3/2} + 5 δ^{13/3} q^{n−2}`. -/
theorem cm06_theorem_5_2_of_weil (hW : WeilPlane F) {n : ℕ} (hn : 2 ≤ n)
    {f : MvPolynomial (Fin n) F} (hf : AbsIrreducible f) :
    |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ (n - 1)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) - 3 / 2) +
        5 * (f.totalDegree : ℝ) ^ (13 / 3 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) - 2) :=
  cm06_theorem_5_2_of_lemma_5_1 (sch74_lemma_5 hW) hn hf

end FheSchemes.LangWeil
