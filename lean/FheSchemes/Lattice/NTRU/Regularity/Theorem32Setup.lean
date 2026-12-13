/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma36
import FheSchemes.Common.Gaussian.DiscreteGaussianProd
import FheSchemes.Common.Probability.InclusionExclusion

/-!
# Setup of [SS11, Theorem 3.2]: the ratio distribution and its events

[SS11, Theorem 3.2] studies `(y_1 + p·f_1)/(y_2 + p·f_2) mod q` for `f_i ← D^×_{σ,z_i}`, the
discrete Gaussian `D_{ℤ^n,σ}` restricted to `z_i + R_q^×` with `z_i = −y_i p⁻¹`
(`dgaussX`, `ratioDist`). Following the proof in the paper, with `u_i = f_i − z_i`
(so `y_i + p f_i = p u_i`, `add_mul_eq`), for `a ∈ R_q^×`:

* `ratioDist_apply`, `ratio_event_eq`: `Pr[ratio = a] = D_{ℤ^{2n},σ}(u_2 ∈ R_q^×, u_1 = a u_2)
  / (D(z_1 + R_q^×)·D(z_2 + R_q^×))`, where `(f_1, f_2) ← D_{ℤ^{2n},σ}` (`dgauss_pair`);
  `ratio_event_eq_empty`: `Pr[ratio = a] = 0` for `a ∉ R_q^×`.
* `num_event_eq`: `u_1 = a u_2 ∧ u_2 ∈ I_S` is the coset `(z_1, z_2) + (1, −a)^⊥(I_S)`;
  `den_event_eq`: `u ∈ I_S` is the coset `z + (I_S + qℤ^n)`.
* `card_quot_perpS`: `|ℤ^{2n}/(1,−a)^⊥(I_S)| = q^{n + |S|d}`;
  `card_quot_idealLat'`: `|ℤ^n/(I_S + qℤ^n)| = q^{|S|d}`.
-/

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian PMF

set_option linter.unusedSectionVars false

variable {q n : ℕ} [Fact q.Prime] [NeZero n]

/-- `{f ∈ ℤ^n : f mod q ∈ z + R_q^×}`. -/
def accZ (z : Rq q n) : Set (Fin n → ℤ) := {f | IsUnit (redHom q n f - z)}

lemma redHom_liftZ (z : Rq q n) : redHom q n (liftZ (coeff z)) = z := by
  show ofCoeffs (modq (liftZ (coeff z))) = z
  rw [modq_liftZ, ofCoeffs_coeff]

lemma accZ_nonempty {σ : ℝ} (hσ : 0 < σ) (z : Rq q n) :
    ∃ f ∈ accZ z, f ∈ (dgauss hσ (0 : Fin n → ℝ)).support :=
  ⟨liftZ (coeff (z + 1)), by
    show IsUnit (redHom q n (liftZ (coeff (z + 1))) - z)
    rw [redHom_liftZ, add_sub_cancel_left]; exact isUnit_one, mem_support_dgauss hσ 0 _⟩

/-- **Definition** ([SS11, §3.2]). `D^×_{σ,z}`: `D_{ℤ^n,σ}` restricted to `z + R_q^×`. -/
noncomputable def dgaussX {σ : ℝ} (hσ : 0 < σ) (z : Rq q n) : PMF (Fin n → ℤ) :=
  (dgauss hσ 0).filter (accZ z) (accZ_nonempty hσ z)

/-- `(y_1 + p f_1)/(y_2 + p f_2) mod q`. -/
noncomputable def ratio (p y1 y2 : Rq q n) (f1 f2 : Fin n → ℤ) : Rq q n :=
  (y1 + p * redHom q n f1) * Ring.inverse (y2 + p * redHom q n f2)

/-- `z = −y p⁻¹`. -/
noncomputable def zOf (p : (Rq q n)ˣ) (y : Rq q n) : Rq q n := -y * ↑p⁻¹

/-- **Definition** ([SS11, Theorem 3.2]). The law of
`(y_1 + p·f_1)/(y_2 + p·f_2) mod q` for `f_i ← D^×_{σ,z_i}`, `z_i = −y_i p⁻¹`. -/
noncomputable def ratioDist {σ : ℝ} (hσ : 0 < σ) (p : (Rq q n)ˣ) (y1 y2 : Rq q n) :
    PMF (Rq q n) :=
  (dgaussX hσ (zOf p y1)).bind fun f1 =>
    (dgaussX hσ (zOf p y2)).map fun f2 => ratio (p : Rq q n) y1 y2 f1 f2

/-- **Lemma.** `Pr[(y_1 + p f_1)/(y_2 + p f_2) = a]
= D_{ℤ^{2n},σ}(f_1 ∈ A_1, f_2 ∈ A_2, ratio = a) / (D(A_1)·D(A_2))`. -/
theorem ratioDist_apply {σ : ℝ} (hσ : 0 < σ) (p : (Rq q n)ˣ) (y1 y2 a : Rq q n) :
    ratioDist hσ p y1 y2 a
      = (dgauss hσ (0 : Fin (2 * n) → ℝ)).toOuterMeasure ((pairEquiv n) ⁻¹'
          {pr | pr.1 ∈ accZ (zOf p y1) ∧ pr.2 ∈ accZ (zOf p y2) ∧
            ratio (p : Rq q n) y1 y2 pr.1 pr.2 = a}) *
        ((dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure (accZ (zOf p y1)))⁻¹ *
        ((dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure (accZ (zOf p y2)))⁻¹ := by
  classical
  rw [ratioDist, bind_apply, toOuterMeasure_apply, ← (pairEquiv n).symm.tsum_eq,
    tsum_prod', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun f1 => ?_
  rw [map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun f2 => ?_
  simp only [dgaussX, filter_apply, toOuterMeasure_apply]
  rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_preimage, Equiv.apply_symm_apply, Set.mem_ofPred_eq]
  rw [dgauss_pair, Equiv.apply_symm_apply]
  by_cases h1 : f1 ∈ accZ (zOf p y1) <;> by_cases h2 : f2 ∈ accZ (zOf p y2) <;>
     by_cases h3 : a = ratio (p : Rq q n) y1 y2 f1 f2 <;>
    simp [h1, h2, h3] <;> first | ring1 | exact fun h => absurd h.symm h3

/-- `y + p·f = p·(f − z)` for `z = −y p⁻¹`. -/
lemma add_mul_eq (p : (Rq q n)ˣ) (y r : Rq q n) : y + (p : Rq q n) * r = p * (r - zOf p y) := by
  rw [zOf, mul_sub, mul_left_comm, Units.mul_inv, mul_one]; ring

/-- **Lemma** ([SS11, proof of Theorem 3.2]). For `a ∈ R_q^×`, with `u_i = f_i − z_i`:
`f_i ∈ z_i + R_q^× ∧ (y_1 + p f_1)/(y_2 + p f_2) = a ⇔ u_2 ∈ R_q^× ∧ u_1 = a·u_2`. -/
theorem ratio_event_eq (p : (Rq q n)ˣ) (y1 y2 : Rq q n) (a : (Rq q n)ˣ) :
    {pr : (Fin n → ℤ) × (Fin n → ℤ) | pr.1 ∈ accZ (zOf p y1) ∧ pr.2 ∈ accZ (zOf p y2) ∧
        ratio (p : Rq q n) y1 y2 pr.1 pr.2 = a}
      = {pr | redHom q n pr.1 - zOf p y1 = a * (redHom q n pr.2 - zOf p y2) ∧
          IsUnit (redHom q n pr.2 - zOf p y2)} := by
  ext ⟨f1, f2⟩
  simp only [Set.mem_ofPred_eq, accZ, ratio, add_mul_eq]
  set u1 := redHom q n f1 - zOf p y1
  set u2 := redHom q n f2 - zOf p y2
  have hp : IsUnit (p : Rq q n) := p.isUnit
  constructor
  · rintro ⟨_, h2, h⟩
    refine ⟨?_, h2⟩
    have h' := congrArg (· * ((p : Rq q n) * u2)) h
    rw [Ring.inverse_mul_cancel_right _ _ (hp.mul h2)] at h'
    have := congrArg ((↑p⁻¹ : Rq q n) * ·) h'
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_left_comm, ← mul_assoc,
      ← mul_assoc, Units.mul_inv, one_mul] at this
    exact this
  · rintro ⟨h, h2⟩
    refine ⟨?_, h2, ?_⟩
    · rw [h]; exact a.isUnit.mul h2
    · rw [h, mul_left_comm, mul_assoc, Ring.mul_inverse_cancel _ (hp.mul h2), mul_one]

/-- The ratio of two units is a unit: `Pr[ratio = a] = 0` for `a ∉ R_q^×`. -/
theorem ratio_event_eq_empty (p : (Rq q n)ˣ) (y1 y2 : Rq q n) {a : Rq q n} (ha : ¬ IsUnit a) :
    {pr : (Fin n → ℤ) × (Fin n → ℤ) | pr.1 ∈ accZ (zOf p y1) ∧ pr.2 ∈ accZ (zOf p y2) ∧
        ratio (p : Rq q n) y1 y2 pr.1 pr.2 = a} = ∅ := by
  ext ⟨f1, f2⟩
  simp only [Set.mem_ofPred_eq, accZ, ratio, add_mul_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h⟩
  apply ha
  rw [← h]
  exact (p.isUnit.mul h1).mul (p.isUnit.mul h2).ringInverse

variable (F : Factorization q n)

/-- **Lemma** ([SS11, proof of Theorem 3.2]). `u_1 = a u_2 ∧ u_2 ∈ I_S` iff
`(f_1, f_2) ∈ (z_1, z_2) + (1, −a)^⊥(I_S)`, i.e. `(f_1, f_2) mod (1,−a)^⊥(I_S)` is the coset
of `(z_1, z_2)`. -/
theorem num_event_eq (a : (Rq q n)ˣ) (z1 z2 : Rq q n) (S : Finset (Fin F.k)) :
    {x : Fin (2 * n) → ℤ |
        redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
        ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - z2) j = 0}
      = modLat (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S) ⁻¹'
          {QuotientAddGroup.mk (flatEquiv q n 2 ![z1, z2])} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, modLat,
    QuotientAddGroup.eq_iff_sub_mem, mem_toFlat]
  rw [← mem_idealS_iff, map_sub (flatEquiv q n 2).symm, AddEquiv.symm_apply_apply]
  have h0 := flatEquiv_symm_modq (q := q) (n := n) (m := 2) x 0
  have h1 := flatEquiv_symm_modq (q := q) (n := n) (m := 2) x 1
  change _ ↔ (∀ i, ((flatEquiv q n 2).symm (modq x) - ![z1, z2]) i ∈ idealS F S) ∧
    ∑ i, ((flatEquiv q n 2).symm (modq x) - ![z1, z2]) i *
      (((![1, -a] : Fin 2 → (Rq q n)ˣ) i : Rq q n)) = 0
  rw [Fin.forall_fin_two, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, h0, h1, pairEquiv_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg]
  set u1 := redHom q n (fun j => x (finProdFinEquiv (0, j))) - z1
  set u2 := redHom q n (fun j => x (finProdFinEquiv (1, j))) - z2
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨⟨?_, h2⟩, ?_⟩
    · rw [h]; exact Ideal.mul_mem_left _ _ h2
    · rw [h]; ring
  · rintro ⟨⟨_, h2⟩, h⟩
    refine ⟨?_, h2⟩
    linear_combination h

/-- **Lemma** ([SS11, proof of Theorem 3.2]). `f − z ∈ I_S` iff `f mod (I_S + qℤ^n)` is the coset
of `z`. -/
theorem den_event_eq (z : Rq q n) (S : Finset (Fin F.k)) :
    {f : Fin n → ℤ | ∀ j ∈ S, crt F (redHom q n f - z) j = 0}
      = modLat (idealLat F S) ⁻¹' {QuotientAddGroup.mk (coeff z)} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, modLat,
    QuotientAddGroup.eq_iff_sub_mem, ← mem_idealS_iff]
  show _ ↔ ofCoeffsHom q n (modq f - coeff z) ∈ idealS F S
  rw [map_sub]
  show _ ↔ ofCoeffs (modq f) - ofCoeffs (coeff z) ∈ idealS F S
  rw [ofCoeffs_coeff]
  rfl

/-! ### Indices -/

/-- `|ℤ^n/(I_S + qℤ^n)| = q^{|S|d}`. -/
theorem card_quot_idealLat' (S : Finset (Fin F.k)) :
    Nat.card ((Fin n → ZMod q) ⧸ idealLat F S) = q ^ (S.card * F.d) := by
  classical
  rw [Nat.card_eq_fintype_card, card_quot_idealLat, natDegree_ΦS_eq]

/-- `|I_S|·q^{|S|d} = q^n`. -/
theorem card_idealS_mul (S : Finset (Fin F.k)) :
    Nat.card (idealS F S) * q ^ (S.card * F.d) = q ^ n := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (idealLat F S)
  rw [card_quot_idealLat'] at h
  have hG : Nat.card (Fin n → ZMod q) = q ^ n := by simp
  have hc : Nat.card (idealLat F S) = Nat.card (idealS F S) := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      { toFun := ofCoeffs, invFun := coeff, left_inv := coeff_ofCoeffs,
        right_inv := ofCoeffs_coeff } fun v => Iff.rfl)
  rw [hG, hc] at h
  rw [h, mul_comm]

/-- `|(1, −a)^⊥(I_S)| = |I_S|`, by `t ↦ t_2`. -/
theorem card_aPerp_pair (a : (Rq q n)ˣ) (S : Finset (Fin F.k)) :
    Nat.card (aPerp (fun i => (((![1, -a] : Fin 2 → (Rq q n)ˣ) i : Rq q n))) (idealS F S))
      = Nat.card (idealS F S) := by
  refine Nat.card_congr
    { toFun := fun t => ⟨t.1 1, t.2.1 1⟩
      invFun := fun s => ⟨![a * s.1, s.1], ⟨?_, ?_⟩⟩
      left_inv := ?_
      right_inv := fun s => rfl }
  · intro i; fin_cases i
    · exact Ideal.mul_mem_left _ _ s.2
    · exact s.2
  · simp [Fin.sum_univ_two]; ring
  · rintro ⟨t, ht1, ht2⟩
    ext i; fin_cases i
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
        Units.val_neg] at ht2
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination -ht2
    · rfl

/-- `|ℤ^{2n}/(1, −a)^⊥(I_S)| = q^{n + |S|d}`. -/
theorem card_quot_perpS (a : (Rq q n)ˣ) (S : Finset (Fin F.k)) :
    Nat.card ((Fin (2 * n) → ZMod q) ⧸ perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S)
      = q ^ (n + S.card * F.d) := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S)
  have hG : Nat.card (Fin (2 * n) → ZMod q) = q ^ (2 * n) := by simp
  have hc : Nat.card (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S)
      = Nat.card (idealS F S) := by
    rw [← card_aPerp_pair F a S]
    exact (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
      (flatEquiv q n 2).injective).toEquiv).symm
  rw [hG, hc] at h
  have hI := card_idealS_mul F S
  have hpos : 0 < Nat.card (idealS F S) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h, pow_add, mul_assoc, mul_comm (q ^ (S.card * F.d)), hI, ← pow_add, two_mul]

end FheSchemes.NTRU.Regularity
