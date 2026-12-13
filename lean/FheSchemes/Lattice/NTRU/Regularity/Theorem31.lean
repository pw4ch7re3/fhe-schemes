/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma34

/-!
# [SS11, Theorem 3.1]: regularity of `Σ t_i a_i` over `R_q`

**[SS11, Theorem 3.1].** "Let `n ≥ 8` be a power of 2 such that `Φ = x^n + 1` splits into `k_q`
irreducible factors modulo prime `q ≥ 5`. Let `m ≥ 2`, `ε > 0`, `δ ∈ (0, 1/2)` and
`t ← D_{ℤ^{mn},σ}`, with `σ ≥ √(ln(2mn(1 + 1/δ))/π) · min(√n·q^{1/m+ε}, q^{1/m+k_q ε})`. Then for
all except a fraction `≤ 2^{4mn} q^{−εmn}` of `a ∈ (R_q^×)^m`, we have
`η_δ(a^⊥) ≤ √(ln(2mn(1 + 1/δ))/π) · min(√n·q^{1/m+ε}, q^{1/m+k_q ε})`, and the distance to
uniformity of `Σ_{i≤m} t_i a_i` is `≤ 2δ`. As a consequence:

  `Δ[(a_1, …, a_m, Σ_{i≤m} t_i a_i); U((R_q^×)^m × R_q)] ≤ 2δ + 2^{4mn} q^{−εmn}`."

* `theorem3_1_smoothing`: the smoothing statement, `σ ≥ η_δ(a^⊥)` (`dualTail σ (perpS F a ∅) ≤ δ`)
  outside a set of `a` of density `≤ 2^{4mn} q^{−εmn}`.
* `sumEquiv`: [SS11]'s "the mapping `t ↦ Σ_i t_i a_i` induces an isomorphism from the quotient
  group `ℤ^{mn}/a^⊥` to its range. The latter is `R_q`, thanks to the invertibility of the
  `a_i`'s." (`a^⊥ = a^⊥(I_∅)`, as `I_∅ = R_q`.)
* `tv_sumMap_eq`: hence `Δ_a = Δ[t mod a^⊥; U(ℤ^{mn}/a^⊥)]`.
* `theorem3_1`: the joint statement, "the above statistical distance is exactly
  `|R_q^×|^{−m}·Σ_a Δ_a`" (`tv_bind_pair`).
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

omit [NeZero n] in
lemma idealS_empty [NeZero n] : idealS F ∅ = ⊤ := by
  simp [idealS, ΦS]

/-! ### `ℤ^{mn}/a^⊥ ≅ R_q` -/

/-- **Definition.** `x ↦ Σ_i x_i a_i` on `(ℤ/qℤ)^{mn} ≅ R_q^m`. -/
noncomputable def sumHom {m : ℕ} (a : Fin m → Rq q n) : (Fin (m * n) → ZMod q) →+ Rq q n where
  toFun x := ∑ i, (flatEquiv q n m).symm x i * a i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

lemma sumHom_surjective {m : ℕ} (hm : 1 ≤ m) (a : Fin m → (Rq q n)ˣ) :
    Function.Surjective (sumHom fun i => (a i : Rq q n)) := by
  classical
  intro r
  set i0 : Fin m := ⟨0, hm⟩
  refine ⟨flatEquiv q n m (Pi.single i0 (r * ↑(a i0)⁻¹)), ?_⟩
  simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_assoc, Units.inv_mul, mul_one]

lemma ker_sumHom {m : ℕ} (a : Fin m → (Rq q n)ˣ) :
    perpS F a ∅ = (sumHom fun i => (a i : Rq q n)).ker := by
  ext x
  rw [mem_toFlat, AddMonoidHom.mem_ker, idealS_empty]
  simp [aPerp, sumHom]

/-- **Definition** ([SS11, proof of Theorem 3.1]). `ℤ^{mn}/a^⊥ ≅ R_q`, `t ↦ Σ_i t_i a_i`. -/
noncomputable def sumEquiv {m : ℕ} (hm : 1 ≤ m) (a : Fin m → (Rq q n)ˣ) :
    ((Fin (m * n) → ZMod q) ⧸ perpS F a ∅) ≃+ Rq q n :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_sumHom F a)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (sumHom_surjective hm a))

/-- **Definition** ([SS11, Theorem 3.1]). `Σ_{i≤m} t_i a_i ∈ R_q` for `t ∈ ℤ^{mn} = R^m`
(block `i` of `t` is `t_i ∈ R = ℤ[x]/(x^n + 1)`). -/
noncomputable def sumMap {m : ℕ} (a : Fin m → (Rq q n)ˣ) (t : Fin (m * n) → ℤ) : Rq q n :=
  ∑ i, redHom q n (fun j => t (finProdFinEquiv (i, j))) * a i

lemma sumMap_eq {m : ℕ} (hm : 1 ≤ m) (a : Fin m → (Rq q n)ˣ) :
    sumMap a = sumEquiv F hm a ∘ modLat (perpS F a ∅) := by
  funext t
  simp only [Function.comp_apply, modLat, sumEquiv, AddEquiv.trans_apply]
  rw [QuotientAddGroup.quotientAddEquivOfEq_mk]
  change _ = sumHom (fun i => (a i : Rq q n)) (modq t)
  simp only [sumMap, sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, flatEquiv_symm_modq]

open Classical in
/-- **Lemma** ([SS11, proof of Theorem 3.1]). "The statistical distance `Δ_a` is equal to the
distance to uniformity of `t mod a^⊥`." -/
theorem tv_sumMap_eq {m : ℕ} (hm : 1 ≤ m) (a : Fin m → (Rq q n)ˣ) {σ : ℝ} (hσ : 0 < σ)
    (c : Fin (m * n) → ℝ) :
    tv ((dgauss hσ c).map (sumMap a)) (uniform (Rq q n))
      = tv ((dgauss hσ c).map (modLat (perpS F a ∅)))
          (uniform ((Fin (m * n) → ZMod q) ⧸ perpS F a ∅)) := by
  rw [sumMap_eq F hm a, ← PMF.map_comp,
    ← uniform_map_equiv (sumEquiv F hm a).toEquiv]
  exact tv_map_equiv _ _ _

/-! ### Theorem 3.1 -/

/-- Either bound of `min(√n·q^{1/m+ε}, q^{1/m+kε})` gives `0 < B ≤ q` with
`√(L/π)·q/B ≤ σ` and a Lemma 3.2 count `≤ 2^{4mn}q^{−εmn}` for `S̄ = {1, …, k}`. -/
lemma exists_B (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m) {ε L σ : ℝ}
    (hε : 0 < ε)
    (hσB : Real.sqrt (L / Real.pi) * min (Real.sqrt n * (q : ℝ) ^ (1 / (m : ℝ) + ε))
      ((q : ℝ) ^ (1 / (m : ℝ) + F.k * ε)) ≤ σ) :
    ∃ B : ℝ, 0 < B ∧ B ≤ q ∧ Real.sqrt (L / Real.pi) * q / B ≤ σ ∧
      ((badSet F m (∅ : Finset (Fin F.k))ᶜ B).card : ℝ)
        ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), min_le_iff] at hσB
  rcases hσB with h | h
  · have h' : Real.sqrt (n * L / Real.pi) *
        (q : ℝ) ^ (1 - (1 - 1 / (m : ℝ)) * (1 - (∅ : Finset (Fin F.k)).card / F.k) + ε) ≤ σ := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rw [show (n : ℝ) * L / Real.pi = n * (L / Real.pi) by ring, Real.sqrt_mul hn,
        Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, mul_one,
        show (1 : ℝ) - (1 - 1 / (m : ℝ)) + ε = 1 / m + ε by ring]
      linarith
    obtain ⟨hB, hBq, hσB'⟩ := first_arith F hm ∅ hε h'
    exact ⟨_, hB, hBq, hσB', lemma3_2_first F hirr hm _ ε⟩
  · obtain ⟨hB, hBq, hσB'⟩ := second_arith F hm hε h
    refine ⟨_, hB, hBq, hσB', ?_⟩
    rw [Finset.compl_empty]
    exact lemma3_2_second F hm ε

open Classical in
/-- **Theorem 3.1, smoothing part** ([SS11]). For
`σ ≥ √(ln(2mn(1 + 1/δ))/π)·min(√n·q^{1/m+ε}, q^{1/m+k_q ε})`, all but a fraction
`≤ 2^{4mn} q^{−εmn}` of `a ∈ (R_q^×)^m` have `σ ≥ η_δ(a^⊥)`. -/
theorem theorem3_1_smoothing (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m)
    {ε δ σ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) *
      min (Real.sqrt n * (q : ℝ) ^ (1 / (m : ℝ) + ε)) ((q : ℝ) ^ (1 / (m : ℝ) + F.k * ε)) ≤ σ) :
    ((Finset.univ.filter fun a : Fin m → (Rq q n)ˣ => δ < dualTail σ (perpS F a ∅)).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  obtain ⟨B, hB, hBq, hσB', hcard⟩ := exists_B F hirr hm hε hσB
  exact (Nat.cast_le.mpr (card_dualTail_le F ∅ hB hBq hσ hδ hσB')).trans hcard

open Classical in
/-- **Theorem 3.1** ([SS11]). For `t ← D_{ℤ^{mn},σ}` with
`σ ≥ √(ln(2mn(1 + 1/δ))/π)·min(√n·q^{1/m+ε}, q^{1/m+k_q ε})` and `a ← U((R_q^×)^m)`,
`Δ[(a, Σ_{i≤m} t_i a_i); U((R_q^×)^m × R_q)] ≤ 2δ + 2^{4mn} q^{−εmn}`. -/
theorem theorem3_1 (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m)
    {ε δ σ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hσ : 0 < σ)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) *
      min (Real.sqrt n * (q : ℝ) ^ (1 / (m : ℝ) + ε)) ((q : ℝ) ^ (1 / (m : ℝ) + F.k * ε)) ≤ σ) :
    tv ((uniform (Fin m → (Rq q n)ˣ)).bind fun a =>
          ((dgauss hσ (0 : Fin (m * n) → ℝ)).map (sumMap a)).map (Prod.mk a))
        (uniform ((Fin m → (Rq q n)ˣ) × Rq q n))
      ≤ ENNReal.ofReal (2 * δ + 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n))) := by
  obtain ⟨B, hB, hBq, hσB', hcard⟩ := exists_B F hirr hm hε hσB
  set A := Fin m → (Rq q n)ˣ
  set Bad := Finset.univ.filter fun a : A =>
    ENNReal.ofReal (2 * δ) < tv ((dgauss hσ (0 : Fin (m * n) → ℝ)).map (modLat (perpS F a ∅)))
      (uniform ((Fin (m * n) → ZMod q) ⧸ perpS F a ∅))
  have hBad : (Bad.card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card A :=
    (Nat.cast_le.mpr (card_tv_le F ∅ hB hBq hσ hδ hδ2 hσB' 0)).trans hcard
  have hpt : ∀ a : A, tv ((dgauss hσ (0 : Fin (m * n) → ℝ)).map (sumMap a)) (uniform (Rq q n))
      ≤ ENNReal.ofReal (2 * δ) + if a ∈ Bad then 1 else 0 := by
    intro a
    rw [tv_sumMap_eq F hm a hσ]
    by_cases ha : a ∈ Bad
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      exact (tv_le_one _ _).trans le_add_self
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), add_zero]
      simpa [Bad] using ha
  have hA0 : (Fintype.card A : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [uniform_prod]
  refine (le_of_eq (tv_bind_pair _ _ _)).trans ?_
  rw [tsum_fintype]
  calc ∑ a : A, uniform A a *
        tv ((dgauss hσ (0 : Fin (m * n) → ℝ)).map (sumMap a)) (uniform (Rq q n))
      ≤ ∑ a : A, (Fintype.card A : ENNReal)⁻¹ *
          (ENNReal.ofReal (2 * δ) + if a ∈ Bad then 1 else 0) :=
        Finset.sum_le_sum fun a _ => by rw [uniform_apply]; gcongr; exact hpt a
    _ = ENNReal.ofReal (2 * δ) + (Fintype.card A : ENNReal)⁻¹ * Bad.card := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hA0 (ENNReal.natCast_ne_top _),
          one_mul]
    _ ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n))) := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Bad.card),
          ← ENNReal.ofReal_inv_of_pos hApos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hApos]
        linarith
    _ = ENNReal.ofReal (2 * δ + 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end FheSchemes.NTRU.Regularity
