/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.PairBezout
import FheSchemes.Common.LangWeil.Basic

/-!
# [CM06, Lemma 2.2]: common zeros of a family without a common factor

**Lemma 2.2** [CM06, §2.1]. Let `f₁,…,f_s ∈ 𝔽_q[X₁,…,X_n]` be polynomials of degree at most
`δ` without a common factor in `𝔽̄_q[X₁,…,X_n]`. Then they have at most `δ²·q^{n-2}` common
zeros in `𝔽_qⁿ`.

**A gap in the paper's proof.** [CM06] argues: "since `f₁, f₂` have no common factors,
`V(f₁, f₂)` has dimension `n − 2`", but the hypothesis only says that the *whole family* has
no common factor; e.g. `xy, yz, zx` have no common factor while any two of them share one.
We repair this by replacing `f₂` with a generic `𝔽_q`-linear combination
`g = Σ λᵢ fᵢ`: for each of the `k ≤ δ` irreducible factors `p` of `f_{i₀}` over `𝔽̄_q`, the
`λ` with `p ∣ g` form a proper `𝔽_q`-subspace of `𝔽_q^s`, and `k < q` such subspaces cannot
cover `𝔽_q^s`. Then `f_{i₀}` and `g` are relatively prime over `𝔽̄_q` and the pair version
(`card_common_zeros_pair_le`, which replaces the Bézout inequality by an elementary
resultant argument) applies.

**Range of `q`.** We prove the paper's bound `δ²·q^{n-2}` for `δ² < q`
(`card_common_zeros_family_le`), which is the only range used in [CM06, Theorem 5.2]
(trivial unless `q > 5δ^{10/3}`). For every `q` we prove `δ³·q^{n-2}`
(`card_common_zeros_family_le_cube`), the bound of [Sch76, Lemma IV.3D] quoted after
[CM06, Lemma 2.2]. The paper's `δ²` bound in the range `δ < q ≤ δ²` rests on the Bézout
inequality for the degree of `V(f₁, f₂)` ([CM06, (7)], [Hei83]), which is not formalized here.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

section Factors

variable {K : Type*} [Field K] {σ : Type*}

lemma totalDegree_pos_of_irreducible {p : MvPolynomial σ K} (hp : Irreducible p) :
    0 < p.totalDegree := by
  rcases Nat.eq_zero_or_pos p.totalDegree with h | h
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    apply hp.not_isUnit
    have hc : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, C_0] at h
      exact hp.ne_zero h
    rw [h]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  · exact h

lemma totalDegree_multiset_prod (s : Multiset (MvPolynomial σ K)) (h0 : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := h0 a (Multiset.mem_cons_self a s)
    have hs : ∀ p ∈ s, p ≠ 0 := fun p hp ↦ h0 p (Multiset.mem_cons_of_mem hp)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h ↦ hs 0 h rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain ha hprod, ih hs]

/-- A nonzero polynomial has at most `deg P` irreducible factors (with multiplicity). -/
lemma card_factors_le [UniqueFactorizationMonoid (MvPolynomial σ K)]
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    (UniqueFactorizationMonoid.factors P).card ≤ P.totalDegree := by
  classical
  set s := UniqueFactorizationMonoid.factors P
  have h0 : ∀ p ∈ s, p ≠ 0 := fun p hp ↦
    (UniqueFactorizationMonoid.irreducible_of_factor p hp).ne_zero
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h ↦ h0 0 h rfl)
  have hdeg : P.totalDegree = s.prod.totalDegree + (u : MvPolynomial σ K).totalDegree := by
    rw [← hu, totalDegree_mul_of_isDomain hprod u.ne_zero]
  have hsum : s.card • 1 ≤ (s.map totalDegree).sum := by
    rw [← Multiset.card_map totalDegree s]
    exact Multiset.card_nsmul_le_sum (fun d hd ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
      exact totalDegree_pos_of_irreducible (UniqueFactorizationMonoid.irreducible_of_factor p hp))
  rw [smul_eq_mul, mul_one] at hsum
  rw [hdeg, totalDegree_multiset_prod s h0]
  omega

end Factors

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma totalDegree_map_algebraMap {n : ℕ} {L : Type*} [Field L] [Algebra F L]
    (f : MvPolynomial (Fin n) F) :
    (map (algebraMap F L) f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap F L).injective]

/-- The `λ ∈ 𝔽_q^ι` for which a fixed polynomial `p` over `𝔽̄_q` divides `Σ λᵢ fᵢ`: an
`𝔽_q`-subspace (proof of [CM06, Lemma 2.2], repaired). -/
def badSub {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → MvPolynomial (Fin n) F)
    (p : MvPolynomial (Fin n) (AlgebraicClosure F)) : Submodule F (ι → F) where
  carrier := {l | p ∣ map (algebraMap F (AlgebraicClosure F)) (∑ i, l i • f i)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      map_add] at ha hb ⊢
    exact dvd_add ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c l hl
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_smul] at hl ⊢
    rw [← Finset.smul_sum, smul_eq_C_mul, map_mul]
    exact dvd_mul_of_dvd_right hl _

omit [DecidableEq F] in
lemma card_submodule_mul_le {ι : Type*} [Fintype ι] (B : Submodule F (ι → F)) [Fintype B]
    (hB : B ≠ ⊤) :
    Fintype.card B * Fintype.card F ≤ Fintype.card F ^ Fintype.card ι := by
  classical
  have h1 := Module.card_eq_pow_finrank (K := F) (V := B)
  have hlt := Submodule.finrank_lt hB
  rw [Module.finrank_fintype_fun_eq_card] at hlt
  rw [h1, ← pow_succ]
  exact Nat.pow_le_pow_right Fintype.card_pos hlt

/-- **Generic combination** (repair of [CM06, Lemma 2.2]'s proof). If the family `f` has no
common factor over `𝔽̄_q` and `P` is a nonzero polynomial over `𝔽̄_q` with fewer than `q`
irreducible factors, some `𝔽_q`-combination `g = Σ λᵢ fᵢ` is relatively prime to `P`. -/
lemma exists_isRelPrime_combination {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → MvPolynomial (Fin n) F)
    (hcop : ∀ h : MvPolynomial (Fin n) (AlgebraicClosure F),
      (∀ i, h ∣ map (algebraMap F (AlgebraicClosure F)) (f i)) → IsUnit h)
    {P : MvPolynomial (Fin n) (AlgebraicClosure F)} (hP : P ≠ 0)
    (hk : (UniqueFactorizationMonoid.factors P).card < Fintype.card F) :
    ∃ l : ι → F, IsRelPrime P (map (algebraMap F (AlgebraicClosure F)) (∑ i, l i • f i)) := by
  classical
  set S := (UniqueFactorizationMonoid.factors P).toFinset
  have hS : #S < Fintype.card F := (Multiset.toFinset_card_le _).trans_lt hk
  -- each bad subspace is proper
  have hprop : ∀ p ∈ S, badSub f p ≠ ⊤ := by
    intro p hp htop
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
    apply hirr.not_isUnit
    apply hcop
    intro i
    have hi : (Pi.single i 1 : ι → F) ∈ badSub f p := htop ▸ Submodule.mem_top
    have hsum : ∑ x, (Pi.single i (1 : F) : ι → F) x • f x = f i := by
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (mem_univ i) h)]
      simp
    have hi' : p ∣ map (algebraMap F (AlgebraicClosure F))
        (∑ x, (Pi.single i (1 : F) : ι → F) x • f x) := hi
    rwa [hsum] at hi'
  -- the union of the bad subspaces is not everything
  have hcover : ∃ l : ι → F, ∀ p ∈ S, l ∉ badSub f p := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (ι → F)) ⊆ S.biUnion (fun p ↦ (badSub f p : Set (ι → F)).toFinset) := by
      intro l _
      obtain ⟨p, hp, hl⟩ := hcon l
      exact mem_biUnion.mpr ⟨p, hp, by simpa using hl⟩
    have hcard := card_le_card hsub
    rw [card_univ, Fintype.card_fun] at hcard
    have hb := hcard.trans card_biUnion_le
    have hq : 0 < Fintype.card F := Fintype.card_pos
    have hsum : (∑ p ∈ S, #((badSub f p : Set (ι → F)).toFinset)) * Fintype.card F ≤
        #S * Fintype.card F ^ Fintype.card ι := by
      rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun p hp ↦ ?_)
      rw [Set.toFinset_card]
      exact card_submodule_mul_le _ (hprop p hp)
    have : Fintype.card F ^ Fintype.card ι * Fintype.card F ≤
        #S * Fintype.card F ^ Fintype.card ι :=
      (Nat.mul_le_mul_right _ hb).trans hsum
    rw [mul_comm] at this
    have hpos : 0 < Fintype.card F ^ Fintype.card ι := pow_pos hq _
    exact absurd (Nat.le_of_mul_le_mul_right this hpos) (not_le.mpr hS)
  obtain ⟨l, hl⟩ := hcover
  refine ⟨l, ?_⟩
  intro d hdP hdg
  by_contra hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hP (zero_dvd_iff.mp hdP)
  obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  obtain ⟨p, hp, hrp⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hr (hrd.trans hdP)
  exact hl p (Multiset.mem_toFinset.mpr hp) (hrp.symm.dvd.trans (hrd.trans hdg))

/-- The common zeros in `𝔽_qⁿ` of a family of polynomials. -/
def familyZeros {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → MvPolynomial (Fin n) F) :
    Finset (Fin n → F) :=
  {x | ∀ i, eval x (f i) = 0}

/-- **[CM06, Lemma 2.2]** for `δ² < q`. Polynomials `fᵢ ∈ 𝔽_q[X₁,…,X_{m+2}]` of degree at
most `δ` without a common factor in `𝔽̄_q[X]` have at most `δ²·q^m` common zeros in
`𝔽_q^{m+2}`. (The paper's further hypotheses `s ≥ 2`, `fᵢ ≠ 0` are not needed: the
no-common-factor hypothesis already forces some `fᵢ ≠ 0`.) -/
theorem card_common_zeros_family_le {ι : Type*} [Fintype ι] {m δ : ℕ}
    (f : ι → MvPolynomial (Fin (m + 2)) F) (hdeg : ∀ i, (f i).totalDegree ≤ δ)
    (hcop : ∀ h : MvPolynomial (Fin (m + 2)) (AlgebraicClosure F),
      (∀ i, h ∣ map (algebraMap F (AlgebraicClosure F)) (f i)) → IsUnit h)
    (hq : δ ^ 2 < Fintype.card F) :
    #(familyZeros f) ≤ δ ^ 2 * Fintype.card F ^ m := by
  classical
  -- some member is nonzero
  obtain ⟨i0, hi0⟩ : ∃ i, f i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact not_isUnit_zero (hcop 0 (fun i ↦ by simp [hall i]))
  set P := map (algebraMap F (AlgebraicClosure F)) (f i0)
  have hP : P ≠ 0 := by
    intro h
    exact hi0 (map_injective _ (algebraMap F (AlgebraicClosure F)).injective
      (h.trans (map_zero _).symm))
  have hδq : δ < Fintype.card F := by
    have : δ ≤ δ ^ 2 := by
      rcases Nat.eq_zero_or_pos δ with h | h
      · simp [h]
      · exact Nat.le_self_pow two_ne_zero δ
    omega
  have hk : (UniqueFactorizationMonoid.factors P).card < Fintype.card F := by
    refine ((card_factors_le hP).trans ?_).trans_lt hδq
    rw [totalDegree_map_algebraMap]
    exact hdeg i0
  obtain ⟨l, hrel⟩ := exists_isRelPrime_combination f hcop hP hk
  set g := ∑ i, l i • f i
  have hg : g.totalDegree ≤ δ :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le _ _).trans (hdeg i)
  have hab : (f i0).totalDegree * g.totalDegree ≤ δ ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (hdeg i0) hg
  have hpair := card_common_zeros_pair_le hi0 hrel (hab.trans_lt hq)
  have hsub : familyZeros f ⊆ commonZeros (f i0) g := by
    intro x hx
    simp only [familyZeros, commonZeros, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨hx i0, ?_⟩
    simp [g, map_sum, smul_eval, hx]
  exact (card_le_card hsub).trans (hpair.trans (Nat.mul_le_mul_right _ hab))

/-- **[CM06, Lemma 2.2] with exponent 3, for every `q`** (the bound of [Sch76, Lemma IV.3D]
quoted after [CM06, Lemma 2.2]): at most `δ³·q^m` common zeros in `𝔽_q^{m+2}`. -/
theorem card_common_zeros_family_le_cube {ι : Type*} [Fintype ι] {m δ : ℕ}
    (f : ι → MvPolynomial (Fin (m + 2)) F) (hdeg : ∀ i, (f i).totalDegree ≤ δ)
    (hcop : ∀ h : MvPolynomial (Fin (m + 2)) (AlgebraicClosure F),
      (∀ i, h ∣ map (algebraMap F (AlgebraicClosure F)) (f i)) → IsUnit h) :
    #(familyZeros f) ≤ δ ^ 3 * Fintype.card F ^ m := by
  classical
  rcases lt_or_ge (δ ^ 2) (Fintype.card F) with hq | hq
  · refine (card_common_zeros_family_le f hdeg hcop hq).trans (Nat.mul_le_mul_right _ ?_)
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by norm_num)
  · obtain ⟨i0, hi0⟩ : ∃ i, f i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact not_isUnit_zero (hcop 0 (fun i ↦ by simp [hall i]))
    have hsub : familyZeros f ⊆ zeroSet (f i0) := by
      intro x hx
      simp only [familyZeros, zeroSet, mem_filter, mem_univ, true_and] at hx ⊢
      exact hx i0
    have hz := zeroCount_le hi0 (by omega : 1 ≤ m + 2)
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ] at hz
    calc #(familyZeros f) ≤ zeroCount (f i0) := card_le_card hsub
      _ ≤ (f i0).totalDegree * (Fintype.card F ^ m * Fintype.card F) := hz
      _ ≤ δ * (Fintype.card F ^ m * δ ^ 2) :=
          Nat.mul_le_mul (hdeg i0) (Nat.mul_le_mul_left _ hq)
      _ = δ ^ 3 * Fintype.card F ^ m := by ring

end FheSchemes.LangWeil
