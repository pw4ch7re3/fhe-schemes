/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Real.Basic

/-!
# Most elements of `ℤ_q[X]/(X^N + 1)` are units  ([LM21, §4.1])

[LM21, §4.1] (key recovery from one decryption, `s = c₁⁻¹ (m′ − c₀)`) needs `c₁` to be
invertible, and notes that for prime `q` a uniformly random `c₁ ∈ R_q` is a unit with probability
close to `1`. We prove the bound `Pr[c₁ ∉ R_q^×] ≤ N/q`:

* a non-unit `mk p` (`deg p < N`) is not coprime to `X^N + 1`, so some normalized irreducible
  factor `g` of `X^N + 1` divides `p` (`exists_factor_dvd_of_not_isUnit`);
* for each such `g` (degree `≥ 1`) at most `q^{N−1}` polynomials of degree `< N` are multiples
  of `g` (`card_dvd_le`), and `X^N + 1` has at most `N` normalized irreducible factors;
* `card_nonunit_le` : `|{v ∈ ℤ_q^N : ofCoeffs v ∉ R_q^×}| ≤ N · q^{N−1}`, and
  `card_nonunit_div_le` : the probability for uniform coefficients is `≤ N/q`.
-/

namespace FheSchemes.NegacyclicRing

open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

/-- The representative `∑ v_i X^i` of `ofCoeffs v`. -/
noncomputable def repr (v : Fin N → K) : K[X] := ∑ i : Fin N, monomial i (v i)

omit [NeZero N] in
theorem natDegree_repr_lt (v : Fin N → K) (hN : 0 < N) : (repr v).natDegree < N := by
  by_cases h0 : repr v = 0
  · simp [h0, hN]
  · refine (natDegree_lt_iff_degree_lt h0).2 ?_
    have h := degree_sum_fin_lt (R := K) v
    simpa [repr, C_mul_X_pow_eq_monomial] using h

theorem repr_injective : Function.Injective (repr : (Fin N → K) → K[X]) := by
  intro v w h
  have hv := coeff_ofCoeffs (R := K) (N := N) v
  have hw := coeff_ofCoeffs (R := K) (N := N) w
  rw [← hv, ← hw]
  unfold ofCoeffs
  rw [show (∑ i : Fin N, monomial i (v i)) = repr v from rfl,
    show (∑ i : Fin N, monomial i (w i)) = repr w from rfl, h]

theorem negacyclicPoly_ne_zero : negacyclicPoly K N ≠ 0 := (negacyclicPoly_monic K N).ne_zero

/-- **Theorem.** If `mk p` is not a unit, a normalized irreducible factor of `X^N + 1`
divides `p`. -/
theorem exists_factor_dvd_of_not_isUnit (p : K[X])
    (hp : ¬ IsUnit (AdjoinRoot.mk (negacyclicPoly K N) p)) :
    ∃ g ∈ (normalizedFactors (negacyclicPoly K N)).toFinset, g ∣ p := by
  set f := negacyclicPoly K N
  have hf0 : f ≠ 0 := negacyclicPoly_ne_zero
  by_contra hno
  push_neg at hno
  have hcop : IsCoprime p f := by
    refine isCoprime_of_dvd p f (fun h => hf0 h.2) fun z hz hz0 hzp hzf => ?_
    obtain ⟨i, hi, hiz⟩ := WfDvdMonoid.exists_irreducible_factor hz hz0
    obtain ⟨g, hg, hig⟩ := exists_mem_normalizedFactors_of_dvd hf0 hi (hiz.trans hzf)
    exact hno g (Multiset.mem_toFinset.2 hg) (hig.symm.dvd.trans (hiz.trans hzp))
  obtain ⟨a, b, hab⟩ := hcop
  apply hp
  have := congrArg (AdjoinRoot.mk f) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at this
  exact isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk f a, by rw [mul_comm]; exact this⟩

/-- **Theorem.** At most `|K|^{N−1}` polynomials of degree `< N` are multiples of a polynomial
`g` of positive degree. -/
theorem card_dvd_le [Fintype K] {g : K[X]} (hg : 0 < g.natDegree) :
    (Finset.univ.filter fun v : Fin N → K => g ∣ repr v).card ≤ Fintype.card K ^ (N - 1) := by
  have hg0 : g ≠ 0 := fun h => by simp [h] at hg
  have hN : 0 < N := NeZero.pos N
  have hQ : ∀ v : Fin N → K, g ∣ repr v → ∀ n, N - 1 ≤ n → (repr v / g).coeff n = 0 := by
    intro v hv n hn
    by_cases hp : repr v = 0
    · rw [hp, EuclideanDomain.zero_div, coeff_zero]
    have hmul := EuclideanDomain.mul_div_cancel' hg0 hv
    have hQ0 : repr v / g ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact hp hmul.symm
    have hdeg := natDegree_mul hg0 hQ0
    rw [hmul] at hdeg
    have := natDegree_repr_lt v hN
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hle := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun v : Fin N → K => g ∣ repr v)
    (t := (Finset.univ : Finset (Fin (N - 1) → K)))
    (fun v i => (repr v / g).coeff i) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using hle
  intro v hv w hw hvw
  replace hv : g ∣ repr v := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
  replace hw : g ∣ repr w := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
  have hq : repr v / g = repr w / g := by
    ext n
    by_cases hn : n < N - 1
    · exact congrFun hvw ⟨n, hn⟩
    · rw [hQ v hv n (by omega), hQ w hw n (by omega)]
  apply repr_injective
  rw [← EuclideanDomain.mul_div_cancel' hg0 hv, ← EuclideanDomain.mul_div_cancel' hg0 hw, hq]

/-- `X^N + 1` has at most `N` normalized irreducible factors. -/
theorem card_normalizedFactors_le :
    (normalizedFactors (negacyclicPoly K N)).toFinset.card ≤ N := by
  set f := negacyclicPoly K N
  have hf0 : f ≠ 0 := negacyclicPoly_ne_zero
  have hdeg : f.natDegree = N := by
    simp [f, negacyclicPoly, natDegree_X_pow_add_C]
  refine (Multiset.toFinset_card_le _).trans ?_
  obtain ⟨u, hu⟩ := prod_normalizedFactors hf0
  have h0 : (0 : K[X]) ∉ normalizedFactors f := zero_notMem_normalizedFactors f
  have hprod0 : (normalizedFactors f).prod ≠ 0 := Multiset.prod_ne_zero h0
  have hd : f.natDegree = ((normalizedFactors f).map natDegree).sum := by
    have := congrArg natDegree hu
    rw [natDegree_mul hprod0 u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit, add_zero,
      natDegree_multiset_prod _ h0] at this
    exact this.symm
  rw [← hdeg, hd]
  calc Multiset.card (normalizedFactors f) = ((normalizedFactors f).map fun _ => 1).sum := by
        simp
    _ ≤ ((normalizedFactors f).map natDegree).sum :=
        Multiset.sum_map_le_sum_map _ _ fun g hg =>
          (irreducible_of_normalized_factor g hg).natDegree_pos

/-- **Theorem** ([LM21, §4.1], quantified). At most `N · |K|^{N−1}` coefficient vectors give a
non-unit of `K[X]/(X^N + 1)`. -/
theorem card_nonunit_le [Fintype K] :
    (Finset.univ.filter fun v : Fin N → K => ¬ IsUnit (ofCoeffs v : NegacyclicRing K N)).card ≤
      N * Fintype.card K ^ (N - 1) := by
  classical
  set F := (normalizedFactors (negacyclicPoly K N)).toFinset
  have hsub : (Finset.univ.filter fun v : Fin N → K => ¬ IsUnit (ofCoeffs v : NegacyclicRing K N))
      ⊆ F.biUnion fun g => Finset.univ.filter fun v : Fin N → K => g ∣ repr v := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨g, hg, hgd⟩ := exists_factor_dvd_of_not_isUnit (repr v) hv
    exact Finset.mem_biUnion.2 ⟨g, hg, by simpa using hgd⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ g ∈ F, (Finset.univ.filter fun v : Fin N → K => g ∣ repr v).card
      ≤ ∑ _g ∈ F, Fintype.card K ^ (N - 1) := Finset.sum_le_sum fun g hg =>
        card_dvd_le (irreducible_of_normalized_factor g (Multiset.mem_toFinset.1 hg)).natDegree_pos
    _ = F.card * Fintype.card K ^ (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * Fintype.card K ^ (N - 1) := Nat.mul_le_mul_right _ card_normalizedFactors_le

/-- **Theorem** ([LM21, §4.1]: "a random `a` is a unit with probability close to `1`"). For
uniformly random coefficients, `Pr[ofCoeffs v ∉ (K[X]/(X^N+1))^×] ≤ N / |K|`; for `K = ℤ_q`
(`q` prime) this is `N/q`. -/
theorem card_nonunit_div_le [Fintype K] :
    ((Finset.univ.filter fun v : Fin N → K =>
        ¬ IsUnit (ofCoeffs v : NegacyclicRing K N)).card : ℝ) / (Fintype.card K : ℝ) ^ N ≤
      N / Fintype.card K := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hN : 0 < N := NeZero.pos N
  rw [div_le_div_iff₀ (by positivity) hK]
  have h := card_nonunit_le (K := K) (N := N)
  have h' : ((Finset.univ.filter fun v : Fin N → K =>
      ¬ IsUnit (ofCoeffs v : NegacyclicRing K N)).card : ℝ) ≤ N * (Fintype.card K : ℝ) ^ (N - 1) := by
    exact_mod_cast h
  calc _ ≤ (N * (Fintype.card K : ℝ) ^ (N - 1)) * Fintype.card K := by gcongr
    _ = N * (Fintype.card K : ℝ) ^ N := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]

end FheSchemes.NegacyclicRing
