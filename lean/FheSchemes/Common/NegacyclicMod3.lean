/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRingUnits
import FheSchemes.Common.NegacyclicHensel
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Field

/-!
# Invertibility of random matrices over `R_{3^e}`  ([DM15, §2, Fact 2, Lemma 4])

[DM15, Fact 2]: "For any `k ≥ 3` and `N = 2^k` we have
`X^N + 1 = (X^{N/2} + X^{N/4} − 1)·(X^{N/2} − X^{N/4} − 1) mod 3` and both factors are
irreducible in `F_3[X]`." [DM15, Lemma 4]: "For `Q` a power of `3`, and any dimension `k`, if `D`
is a distribution over `R_Q` such that `D mod 3` is (statistically close to) uniform over `R_3`,
then, with overwhelming probability `D ← D^{k×k}` is invertible", namely except with probability
`2/(3^{N/2} − 1)`.

* `three_pow_two_pow`, `orderOf_three` : `3` has order `2^{k−1} = N/2` modulo `2N = 2^{k+1}`
  (`k ≥ 2`).
* `natDegree_of_irreducible_dvd` : every irreducible factor of `X^N + 1` over `F_3` has degree
  `N/2` (via the degree of the factors of cyclotomic polynomials over finite fields); hence
  `card_factors_le_two`: at most two factors ([DM15, Fact 2]; the explicit factors
  `factor_mul_factor` are also checked).
* `card_det_eq_zero_mul_le` : over a field with `q` elements at most `q^{k²}/(q − 1)` matrices
  are singular ([DM15, proof of Lemma 4]: `#GL(k, q) ≥ q^{k²}(1 − 1/(q − 1))`).
* `card_not_isUnit_mul_le` : [DM15, Lemma 4] over `R_3` for uniform coefficients:
  `Pr[D ∉ GL_k(R_3)] ≤ 2/(3^{N/2} − 1)`;
* `isUnit_of_isUnit_map_reduce` (`NegacyclicHensel`) lifts invertibility to `R_{3^e}`
  ("by Hensel lifting (Lemma 3), also modulo `Q`").
-/

namespace FheSchemes.NegacyclicRing

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-! ### The order of `3` modulo `2^{k+1}` -/

theorem three_pow_two_pow : ∀ j, 1 ≤ j → ∃ u : ℕ, Odd u ∧ 3 ^ 2 ^ j = 1 + 2 ^ (j + 2) * u := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨1, odd_one, by norm_num⟩
  | succ j _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 ^ (j + 1) * u ^ 2, ?_, ?_⟩
    · exact hu.add_even ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _)
    · rw [pow_succ 2 j, pow_mul, h]; ring

theorem three_pow_eq_one_iff {k m : ℕ} (hc : Nat.Coprime (3 ^ 1) (2 ^ (k + 1))) :
    (ZMod.unitOfCoprime (3 ^ 1) hc) ^ m = 1 ↔ ((3 ^ m : ℕ) : ZMod (2 ^ (k + 1))) = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
  push_cast; rfl

/-- **Theorem.** For `k ≥ 2`, the order of `3` in `(ℤ/2^{k+1})^×` is `2^{k−1}`. -/
theorem orderOf_three {k : ℕ} (hk : 2 ≤ k) (hc : Nat.Coprime (3 ^ 1) (2 ^ (k + 1))) :
    orderOf (ZMod.unitOfCoprime (3 ^ 1) hc) = 2 ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  refine orderOf_eq_prime_pow ?_ ?_
  · rw [three_pow_eq_one_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    obtain ⟨u, hu, h⟩ := three_pow_two_pow n hn
    rw [h]; push_cast
    intro h1
    have h2 : ((2 ^ (n + 2) * u : ℕ) : ZMod (2 ^ (n + 2 + 1))) = 0 := by
      push_cast; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    rw [show n + 2 + 1 = (n + 2) + 1 by rfl, pow_succ] at h2
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
    exact (Nat.not_even_iff_odd.2 hu) (even_iff_two_dvd.2 this)
  · rw [three_pow_eq_one_iff]
    obtain ⟨u, -, h⟩ := three_pow_two_pow (n + 1) (by omega)
    rw [h]; push_cast
    have : ((2 : ZMod (2 ^ (n + 2 + 1)))) ^ (n + 1 + 2) = 0 := by
      rw [show n + 1 + 2 = n + 2 + 1 by omega]; exact_mod_cast ZMod.natCast_self _
    rw [this, zero_mul, add_zero]

/-! ### Factors of `X^N + 1` over `F_3` ([DM15, Fact 2]) -/

theorem negacyclicPoly_eq_cyclotomic (R : Type*) [CommRing R] (k : ℕ) :
    negacyclicPoly R (2 ^ k) = cyclotomic (2 ^ (k + 1)) R := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [negacyclicPoly, Finset.sum_range_succ, add_comm]

/-- **Theorem** ([DM15, Fact 2], degrees). For `N = 2^k`, `k ≥ 2`, every irreducible factor of
`X^N + 1` over `F_3` has degree `N/2`. -/
theorem natDegree_of_irreducible_dvd {k : ℕ} (hk : 2 ≤ k) {P : (ZMod 3)[X]} (hP : Irreducible P)
    (hdvd : P ∣ negacyclicPoly (ZMod 3) (2 ^ k)) : P.natDegree = 2 ^ (k - 1) := by
  have hn : Nat.Coprime 3 (2 ^ (k + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  rw [negacyclicPoly_eq_cyclotomic] at hdvd
  rw [natDegree_of_dvd_cyclotomic_of_irreducible (p := 3) (f := 1) (by simp) hn hdvd hP]
  exact orderOf_three hk _

/-- **Theorem** ([DM15, Fact 2], explicit factors). `X^N + 1 =
(X^{N/2} + X^{N/4} − 1)(X^{N/2} − X^{N/4} − 1)` over `F_3`, for `N = 4M`. -/
theorem factor_mul_factor (M : ℕ) :
    ((X ^ (2 * M) + X ^ M - 1) * (X ^ (2 * M) - X ^ M - 1) : (ZMod 3)[X]) =
      negacyclicPoly (ZMod 3) (4 * M) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  have e : ((X ^ (2 * M) + X ^ M - 1) * (X ^ (2 * M) - X ^ M - 1) : (ZMod 3)[X]) =
      X ^ (4 * M) + 1 - 3 * X ^ (2 * M) := by ring
  rw [e, h3, zero_mul, sub_zero]
  simp [negacyclicPoly]

/-- **Theorem** ([DM15, Fact 2], number of factors). -/
theorem card_factors_le_two {k : ℕ} (hk : 2 ≤ k) :
    (normalizedFactors (negacyclicPoly (ZMod 3) (2 ^ k))).toFinset.card ≤ 2 := by
  set f := negacyclicPoly (ZMod 3) (2 ^ k)
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hf0 : f ≠ 0 := negacyclicPoly_ne_zero
  have hdeg : f.natDegree = 2 ^ k := by simp [f, negacyclicPoly]
  refine (Multiset.toFinset_card_le _).trans ?_
  obtain ⟨u, hu⟩ := prod_normalizedFactors hf0
  have h0 : (0 : (ZMod 3)[X]) ∉ normalizedFactors f := zero_notMem_normalizedFactors f
  have hprod0 : (normalizedFactors f).prod ≠ 0 := Multiset.prod_ne_zero h0
  have hd : f.natDegree = ((normalizedFactors f).map natDegree).sum := by
    have := congrArg natDegree hu
    rw [natDegree_mul hprod0 u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit, add_zero,
      natDegree_multiset_prod _ h0] at this
    exact this.symm
  have hmap : (normalizedFactors f).map natDegree =
      (normalizedFactors f).map fun _ => 2 ^ (k - 1) :=
    Multiset.map_congr rfl fun g hg => natDegree_of_irreducible_dvd hk
      (irreducible_of_normalized_factor g hg) (dvd_of_mem_normalizedFactors hg)
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, hdeg] at hd
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2] at hd
  have := Nat.eq_of_mul_eq_mul_right (by positivity) hd
  omega

/-! ### Singular matrices over a finite field -/

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc 1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by nlinarith
      _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := mul_le_mul_of_nonneg_left ih' (by linarith)

/-- [DM15, proof of Lemma 4]: `#GL(k, q) = ∏_{i<k} (q^k − q^i) ≥ q^{k²}(1 − 1/(q − 1))`. -/
theorem card_GL_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (n : ℕ) :
    (Fintype.card 𝔽 : ℝ) ^ (n * n) * (1 - 1 / ((Fintype.card 𝔽 : ℝ) - 1)) ≤
      Nat.card (GL (Fin n) 𝔽) := by
  have hq1 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  set q := Fintype.card 𝔽 with hqdef
  have hq : (1 : ℝ) < q := by exact_mod_cast hq1
  rw [Matrix.card_GL_field, Nat.cast_prod]
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hterm : ∀ i : Fin n, (((q ^ n - q ^ (i : ℕ) : ℕ)) : ℝ) =
      (q : ℝ) ^ n * (1 - (q : ℝ) ^ (i : ℕ) / (q : ℝ) ^ n) := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) i.2.le), Nat.cast_pow, Nat.cast_pow]
    field_simp
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (one_sub_sum_le_prod _ _ (fun i _ => by positivity) (fun i _ => ?_))
  · have hsum : ∑ i : Fin n, (q : ℝ) ^ (i : ℕ) / (q : ℝ) ^ n ≤ 1 / ((q : ℝ) - 1) := by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (q : ℝ) ^ i) n,
        geom_sum_eq hq.ne', div_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    linarith
  · rw [div_le_one hqn]; exact pow_le_pow_right₀ hq.le i.2.le

/-- **Theorem** ([DM15, proof of Lemma 4], finite field). At most `q^{k²}/(q − 1)` of the
`k × k` matrices over a field with `q` elements are singular. -/
theorem card_not_isUnit_mul_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (n : ℕ) :
    ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) 𝔽 => ¬ IsUnit M).card : ℝ) *
      ((Fintype.card 𝔽 : ℝ) - 1) ≤ (Fintype.card 𝔽 : ℝ) ^ (n * n) := by
  have hq : (1 : ℝ) < Fintype.card 𝔽 := by exact_mod_cast Fintype.one_lt_card
  have hU : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) 𝔽 => IsUnit M).card =
      Nat.card (GL (Fin n) 𝔽) := by
    rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ => IsUnit.mem_submonoid_iff _)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hT := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun M : Matrix (Fin n) (Fin n) 𝔽 => IsUnit M)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin,
    Nat.card_eq_fintype_card, hU] at hT
  have hT' : (Nat.card (GL (Fin n) 𝔽) : ℝ) +
      ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) 𝔽 => ¬ IsUnit M).card : ℝ) =
      (Fintype.card 𝔽 : ℝ) ^ (n * n) := by exact_mod_cast hT
  have hG := card_GL_ge (𝔽 := 𝔽) n
  set S := ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) 𝔽 => ¬ IsUnit M).card : ℝ)
  set Q := (Fintype.card 𝔽 : ℝ) ^ (n * n)
  have hS : S ≤ Q / ((Fintype.card 𝔽 : ℝ) - 1) := by
    have : Q * (1 - 1 / ((Fintype.card 𝔽 : ℝ) - 1)) = Q - Q / ((Fintype.card 𝔽 : ℝ) - 1) := by
      ring
    linarith
  exact (le_div_iff₀ (by linarith)).1 hS

/-- Preimages under a surjective additive hom: `#ψ⁻¹(T) · |H| = |T| · |G|`. -/
theorem card_filter_mem_mul {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (ψ : G →+ H) (hψ : Function.Surjective ψ) (T : Finset H) :
    (Finset.univ.filter fun g => ψ g ∈ T).card * Fintype.card H = T.card * Fintype.card G := by
  have hfib : ∀ h : H, (Finset.univ.filter fun g => ψ g = h).card =
      (Finset.univ.filter fun g => ψ g = 0).card :=
    fun h => AddMonoidHom.card_fiber_eq_of_mem_range ψ (hψ h) (hψ 0)
  have hG : Fintype.card G = Fintype.card H * (Finset.univ.filter fun g => ψ g = 0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ψ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl fun h _ => hfib h, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hS : (Finset.univ.filter fun g => ψ g ∈ T).card =
      T.card * (Finset.univ.filter fun g => ψ g = 0).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (s := Finset.univ.filter fun g => ψ g ∈ T)
      (t := T) (fun g hg => (Finset.mem_filter.1 hg).2)]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← hfib h, Finset.filter_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · rintro rfl; exact ⟨hh, rfl⟩
  rw [hS, hG]; ring

/-! ### [DM15, Lemma 4] over `R_3` -/

section R3

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

/-- The additive map `v ↦ (∑ v_i X^i mod g)`; for `g ∣ X^N + 1` it is `ofCoeffs` followed by
the projection `K[X]/(X^N + 1) → K[X]/(g)`. -/
noncomputable def reprMk (g : K[X]) : (Fin N → K) →+ AdjoinRoot g where
  toFun v := AdjoinRoot.mk g (repr v)
  map_zero' := by simp [repr]
  map_add' a b := by simp [repr, Finset.sum_add_distrib]

theorem reprMk_surjective {g : K[X]} (hg : g ∣ negacyclicPoly K N) :
    Function.Surjective (reprMk (N := N) g) := by
  intro z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨coeff (AdjoinRoot.mk (negacyclicPoly K N) p : NegacyclicRing K N), ?_⟩
  have h := ofCoeffs_coeff (AdjoinRoot.mk (negacyclicPoly K N) p : NegacyclicRing K N)
  change AdjoinRoot.mk g (repr _) = _
  change AdjoinRoot.mk _ (repr _) = _ at h
  rw [AdjoinRoot.mk_eq_mk] at h ⊢
  exact hg.trans h

theorem algHomOfDvd_mk {f g : K[X]} (hg : g ∣ f) (p : K[X]) :
    AdjoinRoot.algHomOfDvd K f g hg (AdjoinRoot.mk f p) = AdjoinRoot.mk g p := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq]
    exact AlgHom.commutes _ a
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul (AdjoinRoot.mk f), map_mul, h, AdjoinRoot.mk_X,
      AdjoinRoot.algHomOfDvd_root, ← AdjoinRoot.mk_X (f := g), ← map_mul]

omit [NeZero N] in
theorem algHomOfDvd_ofCoeffs {g : K[X]} (hg : g ∣ negacyclicPoly K N) (v : Fin N → K) :
    AdjoinRoot.algHomOfDvd K _ g hg (ofCoeffs v : NegacyclicRing K N) = reprMk g v := by
  exact algHomOfDvd_mk hg (repr v)

/-- [DM15, proof of Lemma 4]: if `D` is not invertible over `K[X]/(X^N + 1)`, its image is
singular modulo some irreducible factor `g` of `X^N + 1`. -/
theorem exists_factor_det_eq_zero {k : ℕ} (D : Matrix (Fin k) (Fin k) (Fin N → K))
    (hD : ¬ IsUnit (D.map ofCoeffs : Matrix (Fin k) (Fin k) (NegacyclicRing K N))) :
    ∃ g ∈ (normalizedFactors (negacyclicPoly K N)).toFinset,
      (D.map (reprMk g)).det = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det] at hD
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (D.map ofCoeffs : Matrix (Fin k) (Fin k) (NegacyclicRing K N)).det
  rw [← hp] at hD
  obtain ⟨g, hg, hgp⟩ := exists_factor_dvd_of_not_isUnit p hD
  have hgf : g ∣ negacyclicPoly K N :=
    dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hg)
  refine ⟨g, hg, ?_⟩
  set φ := (AdjoinRoot.algHomOfDvd K _ g hgf : NegacyclicRing K N →+* AdjoinRoot g)
  have hmap : D.map (reprMk g) = (D.map ofCoeffs).map φ := by
    ext i j; simp [φ, algHomOfDvd_ofCoeffs hgf]
  have h := RingHom.map_det φ (D.map ofCoeffs)
  rw [RingHom.mapMatrix_apply] at h
  rw [hmap, ← h, ← hp]
  change AdjoinRoot.algHomOfDvd K _ g hgf (AdjoinRoot.mk _ p) = 0
  rw [algHomOfDvd_mk]
  exact AdjoinRoot.mk_eq_zero.2 hgp

end R3

/-- **Theorem** ([DM15, Lemma 4], `Q = 3`). For `N = 2^K`, `K ≥ 2`, and uniformly random
`D ∈ R_3^{k×k}` (coefficients uniform in `F_3`),
`Pr[D ∉ GL_k(R_3)] ≤ 2/(3^{N/2} − 1)`, i.e.
`#{D singular} · (3^{N/2} − 1) ≤ 2 · 3^{N k²}`. -/
theorem card_not_isUnit_R3_mul_le {K : ℕ} (hK : 2 ≤ K) (k : ℕ) :
    ((Finset.univ.filter fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) =>
        ¬ IsUnit (D.map ofCoeffs :
          Matrix (Fin k) (Fin k) (NegacyclicRing (ZMod 3) (2 ^ K)))).card : ℝ) *
      ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤ 2 * (3 : ℝ) ^ (2 ^ K * (k * k)) := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  set f := negacyclicPoly (ZMod 3) (2 ^ K)
  set Fs := (normalizedFactors f).toFinset
  set B := fun g : (ZMod 3)[X] => Finset.univ.filter
    fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) => (D.map (reprMk g)).det = 0
  have hsub : (Finset.univ.filter fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) =>
      ¬ IsUnit (D.map ofCoeffs : Matrix (Fin k) (Fin k) (NegacyclicRing (ZMod 3) (2 ^ K)))) ⊆
      Fs.biUnion B := by
    intro D hD
    obtain ⟨g, hg, hdet⟩ := exists_factor_det_eq_zero D (Finset.mem_filter.1 hD).2
    exact Finset.mem_biUnion.2 ⟨g, by convert hg, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdet⟩⟩
  have hq : (1 : ℝ) < (3 : ℝ) ^ 2 ^ (K - 1) := one_lt_pow₀ (by norm_num) (by positivity)
  -- each factor contributes at most `3^{N k²}/(3^{N/2} − 1)`
  have hB : ∀ g ∈ Fs, ((B g).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤
      (3 : ℝ) ^ (2 ^ K * (k * k)) := by
    intro g hg
    have hgf : g ∣ f := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hg)
    have hirr : Irreducible g := irreducible_of_normalized_factor g (Multiset.mem_toFinset.1 hg)
    have hdeg : g.natDegree = 2 ^ (K - 1) := natDegree_of_irreducible_dvd hK hirr hgf
    have : Fact (Irreducible g) := ⟨hirr⟩
    have hg0 : g ≠ 0 := hirr.ne_zero
    have : Module.Finite (ZMod 3) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
    have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 3)
    let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite _
    have hcard : Fintype.card (AdjoinRoot g) = 3 ^ 2 ^ (K - 1) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, (AdjoinRoot.powerBasis hg0).finrank,
        AdjoinRoot.powerBasis_dim, hdeg]
    let ψ : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) →+ Matrix (Fin k) (Fin k) (AdjoinRoot g) :=
      (reprMk g).mapMatrix
    have hψ : Function.Surjective ψ := by
      intro M
      choose v hv using fun i j => reprMk_surjective hgf (M i j)
      exact ⟨Matrix.of v, by ext i j; exact hv i j⟩
    set T := Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (AdjoinRoot g) => ¬ IsUnit M
    have hBT : B g = Finset.univ.filter fun D => ψ D ∈ T := by
      ext D
      simp only [B, T, Finset.mem_filter, Finset.mem_univ, true_and, ψ,
        AddMonoidHom.mapMatrix_apply, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have h1 : (B g).card * Fintype.card (Matrix (Fin k) (Fin k) (AdjoinRoot g)) =
        T.card * Fintype.card (Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3)) := by
      rw [hBT]; convert card_filter_mem_mul ψ hψ T
    have h2 := card_not_isUnit_mul_le (𝔽 := AdjoinRoot g) k
    have c1 : Fintype.card (Matrix (Fin k) (Fin k) (AdjoinRoot g)) = (3 ^ 2 ^ (K - 1)) ^ (k * k) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, Nat.card_eq_fintype_card,
        hcard]
    have c2 : Fintype.card (Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3)) =
        (3 ^ 2 ^ K) ^ (k * k) := by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, Nat.card_fun, Nat.card_fin,
        Nat.card_zmod]
    rw [c1, c2] at h1
    rw [hcard] at h2
    have h1' : ((B g).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k) =
        (T.card : ℝ) * (3 : ℝ) ^ (2 ^ K * (k * k)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h1
      push_cast at this
      rw [pow_mul (3 : ℝ) (2 ^ K)]; exact this
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k) := by positivity
    push_cast at h2
    have hT2 : (T.card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤ ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k) := by
      convert h2
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 ^ K * (k * k)) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc ((B g).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) * ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k)
        = (T.card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) * (3 : ℝ) ^ (2 ^ K * (k * k)) := by
          rw [mul_right_comm, h1']; ring
      _ ≤ ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k) * (3 : ℝ) ^ (2 ^ K * (k * k)) :=
          mul_le_mul_of_nonneg_right hT2 h3
      _ = (3 : ℝ) ^ (2 ^ K * (k * k)) * ((3 : ℝ) ^ 2 ^ (K - 1)) ^ (k * k) := mul_comm _ _
  calc ((Finset.univ.filter _).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1)
      ≤ ((Fs.biUnion B).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (∑ g ∈ Fs, ((B g).card : ℝ)) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ g ∈ Fs, ((B g).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _g ∈ Fs, (3 : ℝ) ^ (2 ^ K * (k * k)) := Finset.sum_le_sum hB
    _ = Fs.card * (3 : ℝ) ^ (2 ^ K * (k * k)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (3 : ℝ) ^ (2 ^ K * (k * k)) := by
        gcongr
        exact_mod_cast card_factors_le_two hK

/-- **Theorem** ([DM15, Lemma 4], `Q = 3^e`). For `N = 2^K`, `K ≥ 2`, `e ≥ 1` and uniformly
random `D ∈ R_Q^{k×k}`, `Pr[D ∉ GL_k(R_Q)] ≤ 2/(3^{N/2} − 1)`: the reduction `D mod 3` is
uniform over `R_3^{k×k}` (`card_filter_mem_mul`), and `D` is invertible as soon as `D mod 3` is
(Hensel lifting, `Rq.isUnit_of_isUnit_map_reduce`). -/
theorem card_not_isUnit_mul_le_of_pow {K e : ℕ} (hK : 2 ≤ K) (he : 1 ≤ e) (k : ℕ) :
    ((Finset.univ.filter fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod (3 ^ e)) =>
        ¬ IsUnit (D.map ofCoeffs : Matrix (Fin k) (Fin k) (Rq (3 ^ e) (2 ^ K)))).card : ℝ) *
      ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤ 2 * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have : Fact (1 < 3 ^ e) := ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
  let ρ : (Fin (2 ^ K) → ZMod (3 ^ e)) →+ (Fin (2 ^ K) → ZMod 3) :=
    { toFun := fun v i => ZMod.castHom hdvd (ZMod 3) (v i)
      map_zero' := by ext; simp
      map_add' := by
        intro a b; ext i; exact map_add (ZMod.castHom hdvd (ZMod 3)) (a i) (b i) }
  let ψ : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod (3 ^ e)) →+
      Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) := ρ.mapMatrix
  have hψ : Function.Surjective ψ := by
    intro M
    refine ⟨Matrix.of fun i j l => ((M i j l).val : ZMod (3 ^ e)), ?_⟩
    ext i j l
    show ZMod.castHom hdvd (ZMod 3) ((M i j l).val : ZMod (3 ^ e)) = M i j l
    rw [map_natCast, ZMod.natCast_zmod_val]
  set T := Finset.univ.filter fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) =>
    ¬ IsUnit (D.map ofCoeffs : Matrix (Fin k) (Fin k) (NegacyclicRing (ZMod 3) (2 ^ K)))
  have hsub : (Finset.univ.filter fun D : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod (3 ^ e)) =>
        ¬ IsUnit (D.map ofCoeffs : Matrix (Fin k) (Fin k) (Rq (3 ^ e) (2 ^ K)))) ⊆
      Finset.univ.filter fun D => ψ D ∈ T := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hD ⊢
    intro hU
    apply hD
    refine Rq.isUnit_of_isUnit_map_reduce (p := 3) he ?_
    convert hU using 1
    ext i j
    simp only [Matrix.map_apply, ψ, ρ, AddMonoidHom.mapMatrix_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Rq.reduce, NegacyclicRing.map_ofCoeffs]
  have h1 := card_filter_mem_mul ψ hψ T
  have c1 : Fintype.card (Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3)) = (3 ^ 2 ^ K) ^ (k * k) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
  have c2 : Fintype.card (Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod (3 ^ e))) =
      ((3 ^ e) ^ 2 ^ K) ^ (k * k) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
  rw [c1, c2] at h1
  have h1' : ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * (3 : ℝ) ^ (2 ^ K * (k * k)) =
      (T.card : ℝ) * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    push_cast at this
    rw [← pow_mul, ← pow_mul, ← pow_mul] at this
    convert this
  have h2 := card_not_isUnit_R3_mul_le hK k
  have hq : (1 : ℝ) < (3 : ℝ) ^ 2 ^ (K - 1) := one_lt_pow₀ (by norm_num) (by positivity)
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 ^ K * (k * k)) := by positivity
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (e * (2 ^ K * (k * k))) := by positivity
  have hF : ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤
      2 * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) *
          (3 : ℝ) ^ (2 ^ K * (k * k))
        = ((T.card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1)) * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) := by
          rw [mul_right_comm, h1']; ring
      _ ≤ (2 * (3 : ℝ) ^ (2 ^ K * (k * k))) * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 * (3 : ℝ) ^ (e * (2 ^ K * (k * k))) * (3 : ℝ) ^ (2 ^ K * (k * k)) := by ring
  refine le_trans ?_ hF
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact_mod_cast Finset.card_le_card hsub

end FheSchemes.NegacyclicRing
