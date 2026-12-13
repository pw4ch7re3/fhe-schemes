/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma32
import FheSchemes.Common.Gaussian.SmoothingBound

/-!
# [SS11, Lemma 3.4]: `t mod a^⊥(I_S)` is close to uniform

**[SS11, Lemma 3.4].** "Let `n ≥ 8` be a power of 2 such that `Φ = x^n + 1` splits into `k_q`
irreducible factors modulo prime `q ≥ 5`. Let `S ⊆ {1, …, k_q}`, `m ≥ 2`, `ε > 0`,
`δ ∈ (0, 1/2)`, `c ∈ ℝ^{mn}` and `t ← D_{ℤ^{mn},σ,c}`, with

  `σ ≥ √(n ln(2mn(1 + 1/δ))/π) · q^{1 − (1 − 1/m)(1 − |S|/k_q) + ε}` for any `0 ≤ |S| ≤ k_q`,
  `σ ≥ √(ln(2mn(1 + 1/δ))/π) · q^{1/m + k_q ε}` for `|S| = 0`.

Then for all except a fraction `≤ 2^{4mn} q^{−εmn}` of `a ∈ (R_q^×)^m`, we have
`Δ[t mod a^⊥(I_S); U(ℤ^{mn}/a^⊥(I_S))] ≤ 2δ`."

The proof is the paper's: "a direct consequence of Lemmata 2.1, 2.4, 3.1 and 3.2". By
Lemma 3.1 (`lemma3_1`) the dual of `a^⊥(I_S)` is `(1/q)·L(a⋆, I⋆_{S̄})`; a short nonzero vector
`v` of `L(a⋆, I⋆_{S̄})` gives the short nonzero vector `v⋆` of `L(a, I_{S̄})`
(`mem_latA_autNeg`, `infNorm_autNeg_le`), so outside `badSet F m S̄ B` (Lemma 3.2 with `S̄` in
place of `S`) the smoothing bound of Lemma 2.1 (`lemma2_1_dual`) applies, and Lemma 2.4
(`lemma2_4`) gives the distance `≤ 2δ` (`dualTail_le_of_not_mem_badSet`, `card_tv_le`).

The `S = ∅` bound and `c = 0` give [SS11, Theorem 3.1]; see `Theorem31`.

As in Lemma 3.2, `n ≥ 8` and `q ≥ 5` are not used, `m ≥ 1` suffices, and "power of 2" enters only
through the irreducibility of `x^n + 1` over `ℚ` (`hirr`), for the first bound.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-! ### Short vectors of the dual lattice -/

omit [NeZero n] in
/-- `‖x⋆‖_∞ ≤ ‖x‖_∞`: `x ↦ x(X⁻¹)` permutes the coefficients up to sign. -/
lemma infNorm_autNeg_le [NeZero n] (x : Rq q n) : Rq.infNorm (autNeg x) ≤ Rq.infNorm x := by
  unfold Rq.infNorm
  refine Finset.sup_le fun k _ => ?_
  rw [coeff_autNeg]
  split_ifs
  · exact Rq.natAbs_centered_coeff_le_infNorm x 0
  · rw [centered, ZMod.natAbs_valMinAbs_neg]
    exact Rq.natAbs_centered_coeff_le_infNorm x _

lemma flatEquiv_symm_apply {m : ℕ} (x : Fin (m * n) → ZMod q) (i : Fin m) :
    (flatEquiv q n m).symm x i = ofCoeffs fun j => x (finProdFinEquiv (i, j)) := rfl

/-- The `i`-th block of `w ∈ ℤ^{mn}`, reduced mod `q`, is `w_i mod q ∈ R_q`. -/
lemma flatEquiv_symm_modq {m : ℕ} (w : Fin (m * n) → ℤ) (i : Fin m) :
    (flatEquiv q n m).symm (modq w) i = redHom q n (fun j => w (finProdFinEquiv (i, j))) := by
  apply coeff_injective
  funext j
  rw [flatEquiv_symm_apply, coeff_ofCoeffs, coeff_redHom]
  rfl

/-- `v ∈ L(a⋆, I⋆_S) ⇒ v⋆ ∈ L(a, I_S)`. -/
lemma mem_latA_autNeg {m : ℕ} {a v : Fin m → Rq q n} {S : Finset (Fin F.k)}
    (hv : v ∈ latA (fun i => autNeg (a i)) (idealStar F S)) :
    (fun i => autNeg (v i)) ∈ latA a (idealS F S) := by
  obtain ⟨s, hs⟩ := hv
  refine ⟨autNeg s, fun i => ?_⟩
  have h := hs i
  rw [idealStar_eq_comap, Ideal.mem_comap, map_sub, map_mul, autNeg_autNeg] at h
  exact h

/-- **Definition** ([SS11, §3.1]). `a^⊥(I_S) mod q`, as a `q`-ary subgroup of `(ℤ/qℤ)^{mn}`:
`ℤ^{mn}/a^⊥(I_S) ≅ (ℤ/qℤ)^{mn} ⧸ perpS F a S`. -/
noncomputable abbrev perpS {m : ℕ} (a : Fin m → (Rq q n)ˣ) (S : Finset (Fin F.k)) :
    AddSubgroup (Fin (m * n) → ZMod q) :=
  toFlat (aPerp (fun i => (a i : Rq q n)) (idealS F S))

/-- **Lemma** (smoothing step of [SS11, Lemma 3.4]). If `a ∉ badSet F m S̄ B`, i.e.
`λ_1^∞(L(a, I_{S̄})) ≥ B` (`0 < B ≤ q`), and `σ ≥ √(ln(2mn(1 + 1/δ))/π)·q/B`, then
`σ ≥ η_δ(a^⊥(I_S))`. -/
theorem dualTail_le_of_not_mem_badSet {m : ℕ} {S : Finset (Fin F.k)} {B σ δ : ℝ}
    (hB : 0 < B) (hBq : B ≤ q) (hσ : 0 < σ) (hδ : 0 < δ)
    (a : Fin m → (Rq q n)ˣ) (ha : a ∉ badSet F m Sᶜ B)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) * q / B ≤ σ) :
    dualTail σ (perpS F a S) ≤ δ := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  refine lemma2_1_dual hσ hδ (div_pos hB hq) _ ?_ (by rwa [div_div_eq_mul_div])
  intro w hw hw0
  rw [lemma3_1, mem_toFlat] at hw
  by_contra hcon
  push Not at hcon
  have hwB : ∀ k, |(w k : ℝ)| < B := fun k => by
    have := hcon k; rwa [mul_div_cancel₀ _ hq.ne'] at this
  set v := (flatEquiv q n m).symm (modq w) with hvdef
  have hv : ∀ i, v i = redHom q n (fun j => w (finProdFinEquiv (i, j))) :=
    flatEquiv_symm_modq w
  apply ha
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨_, mem_latA_autNeg F hw, ?_, fun i => ?_⟩
  · intro h0
    apply hw0
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hvi : v i = 0 := by
      have := congrFun h0 i
      simp only [Pi.zero_apply] at this
      rw [← autNeg_autNeg (v i), this, map_zero]
    have h := congrArg (fun u => coeff u j) hvi
    simp only [hv i, coeff_redHom] at h
    have h' : ((w (finProdFinEquiv (i, j)) : ℤ) : ZMod q) = 0 := by
      rw [h]; simp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have hlt : |w (finProdFinEquiv (i, j))| < (q : ℤ) := by
      have := (hwB (finProdFinEquiv (i, j))).trans_le hBq
      exact_mod_cast this
    exact Int.eq_zero_of_abs_lt_dvd h' hlt
  · refine (Nat.cast_le.mpr (infNorm_autNeg_le (v i))).trans_lt ?_
    rw [hv i]
    exact infNorm_redHom_le fun j => hwB _

open Classical in
/-- **Lemma** (the failure event of [SS11, Lemma 3.4] lies in that of Lemma 3.2 for `S̄`). -/
theorem card_tv_le {m : ℕ} (S : Finset (Fin F.k)) {B σ δ : ℝ} (hB : 0 < B) (hBq : B ≤ q)
    (hσ : 0 < σ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) * q / B ≤ σ)
    (c : Fin (m * n) → ℝ) :
    (Finset.univ.filter fun a : Fin m → (Rq q n)ˣ =>
        ENNReal.ofReal (2 * δ) < tv ((dgauss hσ c).map (modLat (perpS F a S)))
          (uniform ((Fin (m * n) → ZMod q) ⧸ perpS F a S))).card
      ≤ (badSet F m Sᶜ B).card := by
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  by_contra hbad
  exact absurd (lemma2_4 hσ c _ (dualTail_le_of_not_mem_badSet F hB hBq hσ hδ a hbad hσB) hδ2)
    (not_le.mpr ha)

open Classical in
/-- Same, for the smoothing event `σ < η_δ(a^⊥(I_S))`. -/
theorem card_dualTail_le {m : ℕ} (S : Finset (Fin F.k)) {B σ δ : ℝ} (hB : 0 < B)
    (hBq : B ≤ q) (hσ : 0 < σ) (hδ : 0 < δ)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) * q / B ≤ σ) :
    (Finset.univ.filter fun a : Fin m → (Rq q n)ˣ => δ < dualTail σ (perpS F a S)).card
      ≤ (badSet F m Sᶜ B).card := by
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  by_contra hbad
  exact absurd (dualTail_le_of_not_mem_badSet F hB hBq hσ hδ a hbad hσB) (not_le.mpr ha)

/-! ### The two choices of `B` -/

/-- Arithmetic of the first bound: `B = q^{(1−1/m)|S̄|/k − ε}/√n` satisfies `0 < B ≤ q` and
`√(L/π)·q/B = √(nL/π)·q^{1 − (1−1/m)(1 − |S|/k) + ε}`. -/
lemma first_arith {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin F.k)) {ε L σ : ℝ} (hε : 0 < ε)
    (hσB : Real.sqrt (n * L / Real.pi) *
      (q : ℝ) ^ (1 - (1 - 1 / (m : ℝ)) * (1 - S.card / F.k) + ε) ≤ σ) :
    let B := (q : ℝ) ^ ((1 - 1 / (m : ℝ)) * Sᶜ.card / F.k - ε) / Real.sqrt n
    0 < B ∧ B ≤ q ∧ Real.sqrt (L / Real.pi) * q / B ≤ σ := by
  intro B
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsn : 0 < Real.sqrt n := by linarith
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hSk : (S.card : ℝ) ≤ F.k := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; exact_mod_cast this
  have hcard : ((Sᶜ.card : ℕ) : ℝ) = F.k - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by exact_mod_cast hSk)]
  set β := (1 - 1 / (m : ℝ)) * Sᶜ.card / F.k - ε with hβ
  have hm1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm0]; exact_mod_cast hm
  have hβ1 : β ≤ 1 := by
    have h1 : (1 - 1 / (m : ℝ)) * Sᶜ.card / F.k ≤ 1 := by
      rw [div_le_one hk, hcard]
      have : 1 / (m : ℝ) ≥ 0 := by positivity
      calc (1 - 1 / (m : ℝ)) * (F.k - S.card) ≤ 1 * (F.k - S.card) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith [S.card.cast_nonneg (α := ℝ)])
        _ ≤ F.k := by linarith [S.card.cast_nonneg (α := ℝ)]
    linarith
  refine ⟨div_pos (Real.rpow_pos_of_pos hq0 _) hsn, ?_, ?_⟩
  · calc B ≤ (q : ℝ) ^ β := div_le_self (Real.rpow_pos_of_pos hq0 _).le hsn1
      _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le hβ1
      _ = q := Real.rpow_one _
  · have hexp : 1 - (1 - 1 / (m : ℝ)) * (1 - S.card / F.k) + ε = 1 - β := by
      rw [hβ, hcard]; field_simp; ring
    have heq : Real.sqrt (L / Real.pi) * q / B
        = Real.sqrt (n * L / Real.pi) * (q : ℝ) ^ (1 - β) := by
      rw [Real.rpow_sub hq0, Real.rpow_one,
        show (n : ℝ) * L / Real.pi = n * (L / Real.pi) by ring, Real.sqrt_mul (by linarith)]
      have : (0 : ℝ) < (q : ℝ) ^ β := Real.rpow_pos_of_pos hq0 _
      rw [show B = (q : ℝ) ^ β / Real.sqrt n from rfl]
      field_simp
    rw [heq, ← hexp]; exact hσB

/-- Arithmetic of the second bound (`S = ∅`): `B = q^{1 − 1/m − kε}` satisfies `0 < B ≤ q` and
`√(L/π)·q/B = √(L/π)·q^{1/m + kε}`. -/
lemma second_arith {m : ℕ} (hm : 1 ≤ m) {ε L σ : ℝ} (hε : 0 < ε)
    (hσB : Real.sqrt (L / Real.pi) * (q : ℝ) ^ (1 / (m : ℝ) + F.k * ε) ≤ σ) :
    let B := (q : ℝ) ^ (1 - 1 / (m : ℝ) - F.k * ε)
    0 < B ∧ B ≤ q ∧ Real.sqrt (L / Real.pi) * q / B ≤ σ := by
  intro B
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨Real.rpow_pos_of_pos hq0 _, ?_, ?_⟩
  · calc B ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le (by
          have : 0 ≤ 1 / (m : ℝ) := by positivity
          nlinarith)
      _ = q := Real.rpow_one _
  · have heq : Real.sqrt (L / Real.pi) * q / B
        = Real.sqrt (L / Real.pi) * (q : ℝ) ^ (1 / (m : ℝ) + F.k * ε) := by
      have h1 : (1 / (m : ℝ) + F.k * ε) = 1 - (1 - 1 / (m : ℝ) - F.k * ε) := by ring
      rw [h1, Real.rpow_sub hq0, Real.rpow_one, mul_div_assoc]
    rw [heq]; exact hσB

/-! ### Lemma 3.4 -/

open Classical in
/-- **Lemma 3.4, first bound** ([SS11]). For
`σ ≥ √(n ln(2mn(1 + 1/δ))/π)·q^{1 − (1 − 1/m)(1 − |S|/k_q) + ε}`, all but a fraction
`≤ 2^{4mn} q^{−εmn}` of `a ∈ (R_q^×)^m` have
`Δ[t mod a^⊥(I_S); U(ℤ^{mn}/a^⊥(I_S))] ≤ 2δ` for `t ← D_{ℤ^{mn},σ,c}`. -/
theorem lemma3_4_first (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin F.k)) {ε δ σ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hσ : 0 < σ)
    (hσB : Real.sqrt (n * Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) *
      (q : ℝ) ^ (1 - (1 - 1 / (m : ℝ)) * (1 - S.card / F.k) + ε) ≤ σ)
    (c : Fin (m * n) → ℝ) :
    ((Finset.univ.filter fun a : Fin m → (Rq q n)ˣ =>
        ENNReal.ofReal (2 * δ) < tv ((dgauss hσ c).map (modLat (perpS F a S)))
          (uniform ((Fin (m * n) → ZMod q) ⧸ perpS F a S))).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  obtain ⟨hB, hBq, hσB'⟩ := first_arith F hm S hε hσB
  exact (Nat.cast_le.mpr (card_tv_le F S hB hBq hσ hδ hδ2 hσB' c)).trans
    (lemma3_2_first F hirr hm Sᶜ ε)

open Classical in
/-- **Lemma 3.4, second bound** ([SS11]). For `S = ∅` and
`σ ≥ √(ln(2mn(1 + 1/δ))/π)·q^{1/m + k_q ε}`, all but a fraction `≤ 2^{4mn} q^{−εmn}` of
`a ∈ (R_q^×)^m` have `Δ[t mod a^⊥; U(ℤ^{mn}/a^⊥)] ≤ 2δ`. -/
theorem lemma3_4_second {m : ℕ} (hm : 1 ≤ m) {ε δ σ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hσ : 0 < σ)
    (hσB : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ) * (1 + 1 / δ)) / Real.pi) *
      (q : ℝ) ^ (1 / (m : ℝ) + F.k * ε) ≤ σ)
    (c : Fin (m * n) → ℝ) :
    ((Finset.univ.filter fun a : Fin m → (Rq q n)ˣ =>
        ENNReal.ofReal (2 * δ) < tv ((dgauss hσ c).map (modLat (perpS F a ∅)))
          (uniform ((Fin (m * n) → ZMod q) ⧸ perpS F a ∅))).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  obtain ⟨hB, hBq, hσB'⟩ := second_arith F hm hε hσB
  have h := card_tv_le F ∅ hB hBq hσ hδ hδ2 hσB' c
  rw [Finset.compl_empty] at h
  exact (Nat.cast_le.mpr h).trans (lemma3_2_second F hm ε)

end FheSchemes.NTRU.Regularity
