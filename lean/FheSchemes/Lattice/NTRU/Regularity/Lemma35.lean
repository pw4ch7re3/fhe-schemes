/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma34

/-!
# [SS11, Lemma 3.5]: the rejection probability of the revised NTRU key generation

**[SS11, Lemma 3.5].** "Let `n ≥ 8` be a power of 2 such that `Φ = x^n + 1` splits into `k_q`
irreducible factors modulo prime `q ≥ 5`. Let `σ ≥ √(n ln(2n(1 + 1/δ))/π) · q^{1/k_q}`, for an
arbitrary `δ ∈ (0, 1/2)`. Let `a ∈ R` and `p ∈ R_q^×`. Then
`Pr_{f′ ← D_{ℤ^n,σ}}[(p·f′ + a mod q) ∉ R_q^×] ≤ k_q(q^{−n/k_q} + 2δ) ≤ n(q^{−1} + 2δ)`."

**Proof route.** [SS11] bounds `η_δ(I_S + qℤ^n)` by Minkowski's theorem on `λ_1(I)` together
with the `λ_n` half of Lemma 2.1 (and, in the proof of Theorem 3.2, by the dual `1/λ_1^∞` half).
Minkowski's theorem is not used here: we take the dual route. If `w ∈ (I_S + qℤ^n)^ ·q` then
`w⋆ mod q ∈ I_{S̄}` (`autNeg_mem_of_perp`, from `const(x·y⋆) = ⟨x, y⟩`), and the Hadamard bound
`λ_1^∞(L_{S̄}) ≥ q^{|S̄|/k_q}/√n` (`lambda_latS`) gives `σ ≥ η_δ(I_S + qℤ^n)` for
`σ ≥ √(n ln(2n(1 + 1/δ))/π)·q^{|S|/k_q}` (`dualTail_idealLat_le`) — the bound [SS11] uses in both
places. Lemma 2.4 then gives `Pr[f′ ≡ −a/p mod I_{{j}}] ≤ q^{−d_q} + 2δ` for every factor, and the
union bound over the `k_q` factors (`isUnit_iff_crt`) concludes (`lemma3_5`).

`n ≥ 8`, `q ≥ 5` are not used, and the center of the Gaussian may be any `c ∈ ℝ^n`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-! ### The `q`-ary lattice `I_S + qℤ^n` -/

/-- **Definition.** `(v_j) ↦ Σ v_j x^j`, `(ℤ/qℤ)^n →+ R_q`. -/
noncomputable def ofCoeffsHom (q n : ℕ) [Fact q.Prime] [NeZero n] :
    (Fin n → ZMod q) →+ Rq q n where
  toFun := ofCoeffs
  map_zero' := by apply coeff_injective; simp
  map_add' := ofCoeffs_add

/-- **Definition.** Reduction `ℤ^n →+ (ℤ/qℤ)^n`. -/
def modqHom (q n : ℕ) [NeZero q] : (Fin n → ℤ) →+ (Fin n → ZMod q) where
  toFun := modq
  map_zero' := by funext i; simp [modq]
  map_add' x y := by funext i; simp [modq]

omit [Fact q.Prime] [NeZero n] in
lemma modqHom_surjective [NeZero q] : Function.Surjective (modqHom q n) := fun g =>
  ⟨liftZ g, modq_liftZ g⟩

/-- **Definition** ([SS11, proof of Lemma 3.5]). `I_S + qℤ^n`, as the `q`-ary subgroup
`{v ∈ (ℤ/qℤ)^n : Σ v_j x^j ∈ I_S}`. -/
noncomputable def idealLat (S : Finset (Fin F.k)) : AddSubgroup (Fin n → ZMod q) :=
  (idealS F S).toAddSubgroup.comap (ofCoeffsHom q n)

lemma latS_eq_comap (S : Finset (Fin F.k)) : latS F S = (idealLat F S).comap (modqHom q n) := rfl

/-- `|ℤ^n/(I_S + qℤ^n)| = q^{deg Φ_S}`. -/
theorem card_quot_idealLat (S : Finset (Fin F.k)) [Fintype ((Fin n → ZMod q) ⧸ idealLat F S)] :
    Fintype.card ((Fin n → ZMod q) ⧸ idealLat F S) = q ^ (ΦS F S).natDegree := by
  rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index,
    ← AddSubgroup.index_comap_of_surjective _ modqHom_surjective, ← latS_eq_comap, index_latS]

/-- If `w ∈ (I_S + qℤ^n)^⊥` (mod `q`), then `w⋆ mod q ∈ I_{S̄}`. -/
theorem autNeg_mem_of_perp {S : Finset (Fin F.k)} {w : Fin n → ℤ}
    (hw : modq w ∈ perp (idealLat F S)) : autNeg (redHom q n w) ∈ idealS F Sᶜ := by
  apply mem_idealS_of_ann
  intro y hy
  rw [compl_compl] at hy
  apply eq_zero_of_coeff_mul_autNeg
  intro u
  have hyu : y * autNeg u ∈ idealS F S := Ideal.mul_mem_right _ _ hy
  have hmem : coeff (y * autNeg u) ∈ idealLat F S := by
    show ofCoeffs (coeff (y * autNeg u)) ∈ idealS F S
    rw [ofCoeffs_coeff]; exact hyu
  have h := (mem_perp.mp hw) _ hmem
  rw [show autNeg (redHom q n w) * y * autNeg u = y * autNeg u * autNeg (redHom q n w) by
    ring, coeff_mul_autNeg_zero]
  rw [dot] at h
  convert h using 2 with j
  rw [show redHom q n w = ofCoeffs (modq w) from rfl, coeff_ofCoeffs]

/-- **Theorem** ([SS11, proofs of Lemma 3.5 and Theorem 3.2]). For
`σ ≥ √(n ln(2n(1 + 1/δ))/π)·q^{|S|/k_q}`, `σ ≥ η_δ(I_S + qℤ^n)`. -/
theorem dualTail_idealLat_le (hirr : Irreducible (negacyclicPoly ℚ n)) (S : Finset (Fin F.k))
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hσB : Real.sqrt (n * Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) *
      (q : ℝ) ^ ((S.card : ℝ) / F.k) ≤ σ) :
    dualTail σ (idealLat F S) ≤ δ := by
  classical
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsn : 0 < Real.sqrt n := by linarith
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hSk : (S.card : ℝ) ≤ F.k := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; exact_mod_cast this
  have hcard : ((Sᶜ.card : ℕ) : ℝ) = F.k - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by exact_mod_cast hSk)]
  set β := ((Sᶜ.card : ℕ) : ℝ) / F.k with hβ
  set B := (q : ℝ) ^ β / Real.sqrt n with hBdef
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos hq0 _) hsn
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hk, hcard]; linarith [S.card.cast_nonneg (α := ℝ)]
  have hBq : B ≤ q := by
    calc B ≤ (q : ℝ) ^ β := div_le_self (Real.rpow_pos_of_pos hq0 _).le hsn1
      _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le hβ1
      _ = q := Real.rpow_one _
  refine lemma2_1_dual hσ hδ (div_pos hB hq0) _ ?_ ?_
  · intro w hw hw0
    by_contra hcon
    push Not at hcon
    have hwB : ∀ k, |(w k : ℝ)| < B := fun k => by
      have := hcon k; rwa [mul_div_cancel₀ _ hq0.ne'] at this
    set v := redHom q n w
    have hv0 : v ≠ 0 := by
      intro h0
      apply hw0
      funext j
      have h := congrArg (fun u => coeff u j) h0
      simp only [v, coeff_redHom] at h
      have h' : ((w j : ℤ) : ZMod q) = 0 := by rw [h]; simp
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
      have hlt : |w j| < (q : ℤ) := by
        have := (hwB j).trans_le hBq
        exact_mod_cast this
      exact Int.eq_zero_of_abs_lt_dvd h' hlt
    set t := cLift (autNeg v)
    have htS : t ∈ latS F Sᶜ := by
      rw [mem_latS, redHom_cLift]; exact autNeg_mem_of_perp F hw
    have ht0 : t ≠ 0 := by
      intro h0
      apply hv0
      rw [← autNeg_autNeg v, cLift_eq_zero h0, map_zero]
    obtain ⟨j, hj⟩ := lambda_latS F hirr htS ht0
    have hsmall : |((t j : ℤ) : ℝ)| < B :=
      calc |((t j : ℤ) : ℝ)| ≤ (Rq.infNorm (autNeg v) : ℝ) := abs_cLift_le _ _
        _ ≤ (Rq.infNorm v : ℝ) := Nat.cast_le.mpr (infNorm_autNeg_le v)
        _ < B := infNorm_redHom_le hwB
    exact absurd hj (not_le.mpr hsmall)
  · have hexp : (S.card : ℝ) / F.k = 1 - β := by
      rw [hβ, hcard]; field_simp; ring
    have heq : Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) / (B / q)
        = Real.sqrt (n * Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) *
          (q : ℝ) ^ ((S.card : ℝ) / F.k) := by
      have : (0 : ℝ) < (q : ℝ) ^ β := Real.rpow_pos_of_pos hq0 _
      rw [hexp, Real.rpow_sub hq0, Real.rpow_one,
        show (n : ℝ) * Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi
          = n * (Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) by ring,
        Real.sqrt_mul (by linarith), hBdef]
      field_simp
    rw [heq]; exact hσB

/-! ### Lemma 3.5 -/

/-- `P(x) ≤ Q(x) + Δ(P, Q)`. -/
lemma apply_le_add_tv {α : Type*} (P Q : PMF α) (x : α) : P x ≤ Q x + tv P Q :=
  calc P x ≤ Q x + (P x - Q x) := le_add_tsub
    _ ≤ Q x + tv P Q := add_le_add le_rfl (le_tsum (fun y => P y - Q y) x)

open Classical in
/-- **Lemma 3.5** ([SS11]). For `σ ≥ √(n ln(2n(1 + 1/δ))/π)·q^{1/k_q}`, `δ ≤ 1/2`, `a ∈ R_q`
and `p ∈ R_q^×`: `Pr_{f′ ← D_{ℤ^n,σ,c}}[p·f′ + a ∉ R_q^×] ≤ k_q(q^{−n/k_q} + 2δ)`. -/
theorem lemma3_5 (hirr : Irreducible (negacyclicPoly ℚ n)) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hσB : Real.sqrt (n * Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) *
      (q : ℝ) ^ (1 / (F.k : ℝ)) ≤ σ)
    (c : Fin n → ℝ) (a p : Rq q n) (hp : IsUnit p) :
    (dgauss hσ c).toOuterMeasure {f | ¬ IsUnit (p * redHom q n f + a)}
      ≤ ENNReal.ofReal (F.k * ((q : ℝ) ^ (-((n : ℝ) / F.k)) + 2 * δ)) := by
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  set pinv : Rq q n := ((hp.unit⁻¹ : (Rq q n)ˣ) : Rq q n) with hpinvdef
  have hpinv : pinv * p = 1 := Units.inv_mul hp.unit
  set u : Rq q n := -(a * pinv)
  let C : (j : Fin F.k) → (Fin n → ZMod q) ⧸ idealLat F {j} := fun j =>
    QuotientAddGroup.mk (coeff u)
  have hsub : {f | ¬ IsUnit (p * redHom q n f + a)}
      ⊆ ⋃ j, modLat (idealLat F {j}) ⁻¹' {C j} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, isUnit_iff_crt F, not_forall, not_not] at hf
    obtain ⟨j, hj⟩ := hf
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, modLat, C,
      QuotientAddGroup.eq_iff_sub_mem]
    have hx : p * redHom q n f + a ∈ idealS F {j} :=
      (mem_idealS_iff F {j} _).mpr fun j' hj' => by
        rw [Finset.mem_singleton] at hj'; rw [hj']; exact hj
    show ofCoeffs (modq f - coeff u) ∈ idealS F {j}
    have : ofCoeffs (modq f - coeff u) = pinv * (p * redHom q n f + a) := by
      rw [show ofCoeffs (modq f - coeff u) = ofCoeffsHom q n (modq f - coeff u) from rfl,
        map_sub]
      simp only [ofCoeffsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofCoeffs_coeff, u]
      rw [show ofCoeffs (modq f) = redHom q n f from rfl]
      linear_combination (-(redHom q n f)) * hpinv
    rw [this]; exact Ideal.mul_mem_left _ _ hx
  have hpt : ∀ j, (dgauss hσ c).toOuterMeasure (modLat (idealLat F {j}) ⁻¹' {C j})
      ≤ ENNReal.ofReal ((q : ℝ) ^ (-((n : ℝ) / F.k))) + ENNReal.ofReal (2 * δ) := by
    intro j
    rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    refine (apply_le_add_tv _ (uniform _) _).trans (add_le_add ?_ ?_)
    · rw [uniform_apply, card_quot_idealLat, natDegree_ΦS_eq, Finset.card_singleton, one_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by push_cast; positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Real.rpow_neg hq0.le, ← d_real F, Real.rpow_natCast, Nat.cast_pow]
    · refine lemma2_4 hσ c _ (dualTail_idealLat_le F hirr {j} hσ hδ ?_) hδ2
      rwa [Finset.card_singleton, Nat.cast_one]
  calc (dgauss hσ c).toOuterMeasure {f | ¬ IsUnit (p * redHom q n f + a)}
      ≤ (dgauss hσ c).toOuterMeasure (⋃ j, modLat (idealLat F {j}) ⁻¹' {C j}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑' j, (dgauss hσ c).toOuterMeasure (modLat (idealLat F {j}) ⁻¹' {C j}) :=
        MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _j : Fin F.k,
          (ENNReal.ofReal ((q : ℝ) ^ (-((n : ℝ) / F.k))) + ENNReal.ofReal (2 * δ)) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal (F.k * ((q : ℝ) ^ (-((n : ℝ) / F.k)) + 2 * δ)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]

/-- The second inequality of [SS11, Lemma 3.5]: `k_q(q^{−n/k_q} + 2δ) ≤ n(q^{−1} + 2δ)`. -/
lemma lemma3_5_le_n {δ : ℝ} (hδ : 0 ≤ δ) :
    F.k * ((q : ℝ) ^ (-((n : ℝ) / F.k)) + 2 * δ) ≤ n * ((q : ℝ) ^ (-1 : ℝ) + 2 * δ) := by
  have hq1 := one_lt_q (q := q)
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hkn : (F.k : ℝ) ≤ n := by exact_mod_cast k_le_n F
  have h1 : (1 : ℝ) ≤ n / F.k := by rw [le_div_iff₀ hk, one_mul]; exact hkn
  have h2 : (q : ℝ) ^ (-((n : ℝ) / F.k)) ≤ (q : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have h3 : 0 ≤ (q : ℝ) ^ (-((n : ℝ) / F.k)) := by positivity
  exact mul_le_mul hkn (by linarith) (by positivity) (by positivity)

end FheSchemes.NTRU.Regularity
