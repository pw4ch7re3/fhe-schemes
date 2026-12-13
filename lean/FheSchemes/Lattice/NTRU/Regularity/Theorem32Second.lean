/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Theorem32
import FheSchemes.Lattice.NTRU.Regularity.Lemma33
import FheSchemes.Common.Gaussian.Rounding

/-!
# [SS11, Theorem 3.2], second bound

For `δ = q^{−ε′n}`, the terms of the inclusion–exclusion sums (1), (2) are handled as in
[SS11, proof of Theorem 3.2]:
* numerator, `S = ∅`: `σ ≥ η_δ((1,−a)^⊥)` for `(1,−a)` outside the Lemma 3.2 (second bound) bad
  set, then pointwise Lemma 2.4;
* numerator, `S ≠ ∅`: for `j ∈ S` and `(1,−a)` outside the Lemma 3.3 bad set of `I_{j}`, the
  coset is `2N`-separated (`num_sep`), so its mass is at most `D(N·ℤ^{2n})`
  (`Common/Gaussian/Rounding`), with `N ≈ q^{1/2+ε′/2}/2`;
* denominator, `|S| ≤ k/2`: Lemma 3.5's dual route; `|S| > k/2`: separation from
  `λ₁^∞(L_S) ≥ q^{|S|/k}/√n` (`den_sep`).

The hypothesis on `σ` carries an extra factor `√n` compared with the paper (see the docstring of
`theorem3_2_second`).
-/

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian PMF

set_option linter.unusedSectionVars false

/-- Inclusion–exclusion with a uniform error `E` on every term. -/
lemma incl_excl_approx' {k : ℕ} {x c E : ℝ} (t : Finset (Fin k) → ℝ)
    (h : ∀ S : Finset (Fin k), |t S - c * x ^ S.card| ≤ E) :
    |∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ S.card * t S - c * (1 - x) ^ k|
      ≤ 2 ^ k * E := by
  rw [← alt_sum_pow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        |(-1 : ℝ) ^ S.card * t S - c * ((-1) ^ S.card * x ^ S.card)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powerset, E := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [show (-1 : ℝ) ^ S.card * t S - c * ((-1) ^ S.card * x ^ S.card)
          = (-1) ^ S.card * (t S - c * x ^ S.card) by ring, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact h S
    _ = 2 ^ k * E := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring

/-- `|t − u| ≤ E` for `t, u ∈ [0, E]`. -/
lemma abs_sub_le_of_le {t u E : ℝ} (ht : 0 ≤ t) (htE : t ≤ E) (hu : 0 ≤ u) (huE : u ≤ E) :
    |t - u| ≤ E :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-! ### The bad set of Lemma 3.3 for pairs `(1, −a)` -/

omit [NeZero n] in
lemma mem_aPerp_smul {m : ℕ} (c : (Rq q n)ˣ) (a : Fin m → Rq q n) (I : Ideal (Rq q n))
    (t : Fin m → Rq q n) : t ∈ aPerp (fun i => (c : Rq q n) * a i) I ↔ t ∈ aPerp a I := by
  show ((∀ i, t i ∈ I) ∧ _) ↔ ((∀ i, t i ∈ I) ∧ _)
  refine and_congr_right fun _ => ?_
  rw [show ∑ i, t i * ((c : Rq q n) * a i) = c * ∑ i, t i * a i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
  constructor
  · intro h
    have := congrArg ((↑c⁻¹ : Rq q n) * ·) h
    simpa [← mul_assoc] using this
  · intro h; rw [h, mul_zero]

lemma mem_perpBadSet_smul {m : ℕ} (S : Finset (Fin F.k)) (B : ℝ) (c : (Rq q n)ˣ)
    (w : Fin m → (Rq q n)ˣ) :
    (fun i => c * w i) ∈ perpBadSet F m S B ↔ w ∈ perpBadSet F m S B := by
  simp only [perpBadSet, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mul,
    mem_aPerp_smul]

lemma perpBadSet_mono {m : ℕ} (S : Finset (Fin F.k)) {B B' : ℝ} (h : B ≤ B') :
    perpBadSet F m S B ⊆ perpBadSet F m S B' := by
  intro a ha
  simp only [perpBadSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨t, ht, ht0, htB⟩ := ha
  exact ⟨t, ht, ht0, fun i => (htB i).trans_le h⟩

open Classical in
/-- `#{a : (1, −a) ∈ perpBad}·|R_q^×| ≤ #perpBad`. -/
theorem card_pair_perpBad_le (S : Finset (Fin F.k)) (B : ℝ) :
    (Finset.univ.filter fun a : (Rq q n)ˣ =>
        (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ perpBadSet F 2 S B).card * Fintype.card (Rq q n)ˣ
      ≤ (perpBadSet F 2 S B).card := by
  rw [mul_comm, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun pr : (Rq q n)ˣ × (Rq q n)ˣ => fun i => pr.1 * (![1, -pr.2] : Fin 2 → (Rq q n)ˣ) i)
    ?_ ?_
  · intro pr hpr
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.coe_univ, Set.mem_univ, true_and] at hpr
    exact (mem_perpBadSet_smul F S B pr.1 _).mpr hpr.2
  · intro pr _ pr' _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0] at h1
    exact Prod.ext h0 (neg_injective (mul_left_cancel h1))

/-! ### Separation of the cosets -/

/-- **Lemma** ([SS11, proof of Theorem 3.2], property 1 of `φ`). If `(1, −a)` is not in the
Lemma 3.3 bad set of `I_{j}` at bound `2K ≤ q` for some `j ∈ S`, then distinct points of
`(z_1, z_2) + (1,−a)^⊥(I_S)` are at `ℓ_∞`-distance `≥ 2K`. -/
theorem num_sep (a : (Rq q n)ˣ) (z1 z2 : Rq q n) {S : Finset (Fin F.k)} {j : Fin F.k}
    (hj : j ∈ S) {K : ℕ} (hKq : (2 * K : ℝ) ≤ q)
    (ha : (![1, -a] : Fin 2 → (Rq q n)ˣ) ∉ perpBadSet F 2 {j} (2 * K)) :
    ∀ v ∈ {x : Fin (2 * n) → ℤ |
        redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
          ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - z2) j = 0},
      ∀ w ∈ {x : Fin (2 * n) → ℤ |
        redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
          ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - z2) j = 0},
      (∀ i, |v i - w i| < 2 * K) → v = w := by
  intro v hv w hw hvw
  by_contra hne
  apply ha
  simp only [Set.mem_ofPred_eq, pairEquiv_apply] at hv hw
  set d : Fin 2 → Fin n → ℤ := fun i l => v (finProdFinEquiv (i, l)) - w (finProdFinEquiv (i, l))
  have hd : ∀ i, redHom q n (d i) = redHom q n (fun l => v (finProdFinEquiv (i, l)))
      - redHom q n (fun l => w (finProdFinEquiv (i, l))) := fun i => by
    rw [← map_sub]; rfl
  refine mem_perpBadSet_of_short F hKq _ d ?_ ?_ ?_
  · intro h0
    apply hne
    funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective x
    have := congrFun (congrFun h0 i) l
    simp only [d, Pi.zero_apply] at this
    linarith
  · refine ⟨fun i => ?_, ?_⟩
    · rw [← mem_idealS_iff] at hv hw
      have h2 : redHom q n (d 1) ∈ idealS F S := by
        rw [hd]
        have := (idealS F S).sub_mem hv.2 hw.2
        rwa [sub_sub_sub_cancel_right] at this
      have h2' : redHom q n (d 1) ∈ idealS F {j} := by
        rw [mem_idealS_iff] at h2 ⊢
        intro j' hj'
        rw [Finset.mem_singleton] at hj'
        subst hj'; exact h2 j' hj
      fin_cases i
      · show redHom q n (d 0) ∈ idealS F {j}
        rw [hd, show (redHom q n fun l => v (finProdFinEquiv (0, l))) - redHom q n
          (fun l => w (finProdFinEquiv (0, l))) = a * redHom q n (d 1) by
          rw [hd]; linear_combination hv.1 - hw.1]
        exact Ideal.mul_mem_left _ _ h2'
      · exact h2'
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
        Units.val_neg, mul_one, hd]
      linear_combination hv.1 - hw.1
  · intro i l
    have := hvw (finProdFinEquiv (i, l))
    simp only [d]
    exact_mod_cast this

/-- Separation of `z + (I_S + qℤ^n)` from `λ_1^∞(I_S + qℤ^n) ≥ q^{|S|/k}/√n` (Lemma 3.2's
`lambda_latS`). -/
theorem den_sep (hirr : Irreducible (negacyclicPoly ℚ n)) (z : Rq q n) (S : Finset (Fin F.k))
    {K : ℕ} (hK : (2 * K : ℝ) ≤ (q : ℝ) ^ ((S.card : ℝ) / F.k) / Real.sqrt n) :
    ∀ v ∈ {f : Fin n → ℤ | ∀ j ∈ S, crt F (redHom q n f - z) j = 0},
      ∀ w ∈ {f : Fin n → ℤ | ∀ j ∈ S, crt F (redHom q n f - z) j = 0},
      (∀ i, |v i - w i| < 2 * K) → v = w := by
  intro v hv w hw hvw
  by_contra hne
  simp only [Set.mem_ofPred_eq, ← mem_idealS_iff] at hv hw
  have hmem : v - w ∈ latS F S := by
    rw [mem_latS, map_sub]
    have := (idealS F S).sub_mem hv hw
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨j, hj⟩ := lambda_latS F hirr hmem (sub_ne_zero.mpr hne)
  have := hvw j
  have h' : |((v - w) j : ℤ)| < 2 * K := by simpa using this
  have h'' : |(((v - w) j : ℤ) : ℝ)| < 2 * K := by exact_mod_cast h'
  linarith

open Classical in
/-- **Lemma** (the final count of [SS11, proof of Theorem 3.2]). If `Pr[X = a]` is within
`8η/|R_q^×|` of `1/|R_q^×|` for all good `a ∈ R_q^×` and at most a fraction `β` of `a` is bad,
then `Δ(X, U(R_q^×)) ≤ 8η + β`. -/
theorem tv_le_of_good (P : PMF (Rq q n)) (good : (Rq q n)ˣ → Prop) {η β : ℝ} (hη0 : 0 ≤ η)
    (hgood : ∀ a, good a →
      |(P a).toReal - 1 / Fintype.card (Rq q n)ˣ| ≤ 8 * η / Fintype.card (Rq q n)ˣ)
    (hbad : ((Finset.univ.filter fun a => ¬ good a).card : ℝ)
      ≤ β * Fintype.card (Rq q n)ˣ) :
    tv P ((uniform (Rq q n)ˣ).map Units.val) ≤ ENNReal.ofReal (8 * η + β) := by
  set Mc : ℝ := (Fintype.card (Rq q n)ˣ : ℝ) with hMcdef
  have hMcpos : 0 < Mc := by rw [hMcdef]; exact_mod_cast Fintype.card_pos
  set g : (Rq q n)ˣ → ℝ := fun u => if good u then 8 * η / Mc else 1 / Mc with hgdef
  have hg0 : ∀ u, 0 ≤ g u := fun u => by
    simp only [hgdef]; split_ifs <;> positivity
  have hQunit : ∀ u : (Rq q n)ˣ, ((uniform (Rq q n)ˣ).map Units.val) (u : Rq q n)
      = (Fintype.card (Rq q n)ˣ : ENNReal)⁻¹ := by
    intro u
    rw [map_apply, tsum_eq_single u]
    · simp [uniform_apply]
    · intro b hb
      rw [ite_eq_right_iff]
      intro h; exact absurd (Units.ext h).symm hb
  have hQnon : ∀ x : Rq q n, ¬ IsUnit x → ((uniform (Rq q n)ˣ).map Units.val) x = 0 := by
    intro x hx
    rw [map_apply]
    refine tsum_eq_zero_iff.mpr fun u => ?_
    rw [ite_eq_right_iff]
    rintro rfl; exact absurd u.isUnit hx
  have hpt : ∀ x : Rq q n, ((uniform (Rq q n)ˣ).map Units.val) x - P x
      ≤ ENNReal.ofReal (∑ u : (Rq q n)ˣ, if (u : Rq q n) = x then g u else 0) := by
    intro x
    by_cases hx : IsUnit x
    · obtain ⟨u0, rfl⟩ := hx
      have hs : (∑ u : (Rq q n)ˣ, if (u : Rq q n) = ↑u0 then g u else 0) = g u0 := by
        rw [Finset.sum_eq_single u0]
        · simp
        · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact absurd (Units.ext h) hb
        · intro h; exact absurd (Finset.mem_univ u0) h
      rw [hs]
      apply sub_le_ofReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (hg0 u0)
      rw [hQunit, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hMcdef]
      by_cases hu : good u0
      · have h := hgood u0 hu
        rw [abs_sub_comm, one_div] at h
        have h' := le_abs_self (Mc⁻¹ - (P (u0 : Rq q n)).toReal)
        simp only [hgdef, hu, ite_true]
        linarith
      · simp only [hgdef, hu, ite_false, one_div]
        linarith [ENNReal.toReal_nonneg (a := P (u0 : Rq q n))]
    · rw [hQnon x hx, zero_tsub]; exact bot_le
  have hsum : ∑ u, g u ≤ 8 * η + β := by
    simp only [hgdef]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hgc : ((Finset.univ.filter fun a => good a).card : ℝ) ≤ Mc := by
      rw [hMcdef]; exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    have e1 : ((Finset.univ.filter fun a => good a).card : ℝ) * (8 * η / Mc) ≤ 8 * η := by
      rw [mul_div_assoc', div_le_iff₀ hMcpos]; nlinarith
    have e2 : ((Finset.univ.filter fun a => ¬ good a).card : ℝ) * (1 / Mc) ≤ β := by
      rw [mul_one_div, div_le_iff₀ hMcpos]; exact hbad
    linarith
  rw [tv_comm]
  calc tv ((uniform (Rq q n)ˣ).map Units.val) P
      = ∑ x, (((uniform (Rq q n)ˣ).map Units.val) x - P x) := tsum_fintype _
    _ ≤ ∑ x, ENNReal.ofReal (∑ u : (Rq q n)ˣ, if (u : Rq q n) = x then g u else 0) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ENNReal.ofReal (∑ x, ∑ u : (Rq q n)ˣ, if (u : Rq q n) = x then g u else 0) :=
        (ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun u _ => by
          split_ifs
          exacts [hg0 u, le_rfl]).symm
    _ = ENNReal.ofReal (∑ u, g u) := by
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]; simp
    _ ≤ ENNReal.ofReal (8 * η + β) := ENNReal.ofReal_le_ofReal hsum

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Theorem 3.2, second bound** ([SS11]), with `σ` corrected by a factor `√n`. Let `n ≥ 8`
with `x^n + 1` irreducible over `ℚ`, `0 < ε′ < 1/3`, `2k_qε′ < 1`, `q ≥ n^{k_q/(1 − 2k_qε′)}`,
`p ∈ R_q^×`, `y_i ∈ R_q`, `z_i = −y_i p⁻¹`. If `σ ≥ n·√(ln(8nq))·q^{(1 + k_qε′)/2}`, then
`Δ[(y_1 + p f_1)/(y_2 + p f_2) mod q ; U(R_q^×)] ≤ 2^{10n} q^{−ε′n}` for `f_i ← D^×_{σ,z_i}`.

The paper assumes `σ ≥ √(n ln(8nq))·q^{(1+k_qε′)/2}`; its handling of (2) bounds
`η_δ(I_S + qℤ^n)` through a Minkowski upper bound on `λ_1^∞` of the dual, which is the wrong
direction for Lemma 2.1, and the dual route (`dualTail_idealLat_le`) needs the extra `√n`. -/
theorem theorem3_2_second (hirr : Irreducible (negacyclicPoly ℚ n)) (hn8 : 8 ≤ n)
    {σ ε' : ℝ} (hσ : 0 < σ) (hε' : 0 < ε') (hε'3 : ε' < 1 / 3) (hkε : 2 * F.k * ε' < 1)
    (hq : (n : ℝ) ^ ((F.k : ℝ) / (1 - 2 * F.k * ε')) ≤ q)
    (hσB : (n : ℝ) * Real.sqrt (Real.log (8 * n * q)) * (q : ℝ) ^ ((1 + F.k * ε') / 2) ≤ σ)
    (p : (Rq q n)ˣ) (y1 y2 : Rq q n) :
    tv (ratioDist hσ p y1 y2) ((uniform (Rq q n)ˣ).map Units.val)
      ≤ ENNReal.ofReal (2 ^ (10 * n) * (q : ℝ) ^ (-(ε' * n))) := by
  set k := F.k with hkdef
  set δ := (q : ℝ) ^ (-(ε' * n)) with hδdef
  set x := F.x with hxdef
  have hq1 : (1 : ℝ) < q := one_lt_q
  have hq0 : (0 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast F.k_pos
  have hk0 : (0 : ℝ) < k := by linarith
  have hkn : k ≤ n := k_le_n F
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hq0 _
  have hx0 : 0 < x := F.x_pos
  have hx2 : x ≤ 1 / 2 := F.x_le_half
  by_cases htriv : 1 ≤ 2 ^ (10 * n) * δ
  · exact (tv_le_one _ _).trans (by rw [ENNReal.one_le_ofReal]; exact htriv)
  push Not at htriv
  have h2pow : ∀ a b : ℕ, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun a b h =>
    pow_le_pow_right₀ (by norm_num) h
  have hδsmall : 2 ^ (6 * n + 2) * δ ≤ 1 / 4 := by
    have : (2 : ℝ) ^ (6 * n + 2) * 4 ≤ 2 ^ (10 * n) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact h2pow _ _ (by omega)
    nlinarith
  have hδ2 : δ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ 2 ^ (6 * n + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hinvδ : 1 / δ ≤ (q : ℝ) ^ n := by
    rw [hδdef, one_div, ← Real.rpow_neg hq0.le, neg_neg, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith)
  have hpos : 0 < 1 - 2 * k * ε' := by linarith
  have hsqn : Real.sqrt n ≤ (q : ℝ) ^ (1 / (2 * k) - ε') := by
    have e : (1 : ℝ) / (2 * k) - ε' = (1 - 2 * k * ε') / (2 * k) := by field_simp
    have e2 : (k : ℝ) / (1 - 2 * k * ε') * ((1 - 2 * k * ε') / (2 * k)) = 1 / 2 := by
      field_simp
      exact div_self (by linarith)
    calc Real.sqrt n = ((n : ℝ) ^ ((k : ℝ) / (1 - 2 * k * ε'))) ^ ((1 - 2 * k * ε') / (2 * k)) := by
          rw [← Real.rpow_mul (by linarith), e2, Real.sqrt_eq_rpow]
      _ ≤ (q : ℝ) ^ ((1 - 2 * k * ε') / (2 * k)) :=
          Real.rpow_le_rpow (by positivity) hq (by positivity)
      _ = (q : ℝ) ^ (1 / (2 * k) - ε') := by rw [e]
  have hqn : (n : ℝ) ≤ q := by
    refine le_trans ?_ hq
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [le_div_iff₀ hpos]; nlinarith)
  -- `Y = q^{1/2 + ε′/2}`, `N = ⌊Y/2⌋`
  set Y := (q : ℝ) ^ (1 / 2 + ε' / 2) with hYdef
  have hY2 : 2 ≤ Y := by
    have h1 : Real.sqrt q ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    have h2 : 2 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  set N := ⌊Y / 2⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have : NeZero N := ⟨by omega⟩
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith)
  have hNge : Y / 4 ≤ N := by
    have := Nat.lt_floor_add_one (Y / 2)
    rw [← hNdef] at this
    linarith
  have hYq : Y ≤ q := by
    conv_rhs => rw [← Real.rpow_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have h2Nq : (2 * N : ℝ) ≤ q := by linarith
  have hYσ : Y ≤ (q : ℝ) ^ ((1 + k * ε') / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith)
  have hYsqn : Y * Real.sqrt n ≤ (q : ℝ) ^ (1 / 2 + 1 / (2 * k) - ε' / 2) := by
    calc Y * Real.sqrt n ≤ Y * (q : ℝ) ^ (1 / (2 * k) - ε') :=
          mul_le_mul_of_nonneg_left hsqn (by positivity)
      _ = (q : ℝ) ^ (1 / 2 + 1 / (2 * k) - ε' / 2) := by
          rw [hYdef, ← Real.rpow_add hq0]; congr 1; ring
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hBL : ∀ j : Fin k, (2 * N : ℝ) ≤ (q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
      (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
        Real.sqrt n := by
    intro j
    rw [Finset.card_singleton, le_div_iff₀ hsn0]
    have e : 1 / ((2 : ℕ) : ℝ) + (1 - 1 / ((2 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) / F.k - ε' / 2
        = 1 / 2 + 1 / (2 * k) - ε' / 2 := by push_cast; rw [← hkdef]; field_simp; ring
    rw [e]
    nlinarith
  have hden_sep : ∀ S : Finset (Fin k), k < 2 * S.card →
      (2 * N : ℝ) ≤ (q : ℝ) ^ ((S.card : ℝ) / F.k) / Real.sqrt n := by
    intro S hS
    rw [le_div_iff₀ hsn0]
    have hS' : ((k : ℝ) + 1) / (2 * k) ≤ (S.card : ℝ) / k := by
      rw [div_le_div_iff₀ (by positivity) hk0]
      have : ((k : ℕ) : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
      nlinarith
    have : (q : ℝ) ^ (1 / 2 + 1 / (2 * k) - ε' / 2) ≤ (q : ℝ) ^ ((S.card : ℝ) / F.k) := by
      apply Real.rpow_le_rpow_of_exponent_le hq1.le
      have e : ((k : ℝ) + 1) / (2 * k) = 1 / 2 + 1 / (2 * k) := by field_simp
      rw [e] at hS'
      linarith
    nlinarith
  -- smoothing of `N·ℤ^M`
  have hΛ : 0 ≤ Real.log (8 * n * q) := Real.log_nonneg (by nlinarith)
  have hsL : ∀ c : ℝ, 1 ≤ c → c ≤ 4 →
      Real.sqrt (Real.log (c * n * (1 + 1 / δ)) / Real.pi)
        ≤ n * Real.sqrt (Real.log (8 * n * q)) := by
    intro c hc hc4
    have hL := log_le_n_log (by linarith) hc4 hn1 hq1.le hδ0 rfl hinvδ
    have hL0 : 0 ≤ Real.log (c * n * (1 + 1 / δ)) := by
      apply Real.log_nonneg
      have : 0 < 1 / δ := by positivity
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hn1) (by linarith)
    have := sqrt_le_n_sqrt (by linarith : (0 : ℝ) ≤ n) hL0 hL
    refine le_trans (Real.sqrt_le_sqrt ?_) this
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [div_le_div_iff_of_pos_right hπ]; nlinarith
  have hsmooth : ∀ c : ℝ, 1 ≤ c → c ≤ 4 →
      Real.sqrt (Real.log (c * n * (1 + 1 / δ)) / Real.pi) * N ≤ σ := by
    intro c hc hc4
    calc Real.sqrt (Real.log (c * n * (1 + 1 / δ)) / Real.pi) * N
        ≤ (n * Real.sqrt (Real.log (8 * n * q))) * (q : ℝ) ^ ((1 + k * ε') / 2) := by
          apply mul_le_mul (hsL c hc hc4) (by linarith) (by positivity) (by positivity)
      _ ≤ σ := hσB
  -- `D(N·ℤ^M) ≤ 3·4^M/Y^M`
  have hNpow : ∀ M : ℕ, (1 + 4 * δ) / (N : ℝ) ^ M ≤ 3 * ((Y / 4) ^ M)⁻¹ := by
    intro M
    have hp : (Y / 4) ^ M ≤ (N : ℝ) ^ M := pow_le_pow_left₀ (by linarith) hNge M
    have h1 : ((N : ℝ) ^ M)⁻¹ ≤ ((Y / 4) ^ M)⁻¹ := inv_anti₀ (by positivity) hp
    rw [div_eq_mul_inv]
    have : 0 ≤ ((N : ℝ) ^ M)⁻¹ := by positivity
    nlinarith
  have hmass2 : mass (dgauss hσ (0 : Fin (2 * n) → ℝ)) {x | ∀ i, (N : ℤ) ∣ x i}
      ≤ 3 * ((Y / 4) ^ (2 * n))⁻¹ := by
    have h := toOuterMeasure_mulLat_le (M := 2 * n) (K := N) hσ hδ0 hδ2 (by
      have := hsmooth 4 (by norm_num) le_rfl
      rw [show (2 : ℝ) * ((2 * n : ℕ) : ℝ) = 4 * n by push_cast; ring]; exact this)
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (hNpow _)
  have hmass1 : mass (dgauss hσ (0 : Fin n → ℝ)) {x | ∀ i, (N : ℤ) ∣ x i}
      ≤ 3 * ((Y / 4) ^ n)⁻¹ := by
    have h := toOuterMeasure_mulLat_le (M := n) (K := N) hσ hδ0 hδ2 (hsmooth 2 (by norm_num)
      (by norm_num))
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (hNpow _)
  have hYpow2 : 3 * ((Y / 4) ^ (2 * n))⁻¹ ≤ 2 ^ (4 * n + 2) * (((q : ℝ) ^ n)⁻¹ * δ) := by
    have e : ((Y / 4) ^ (2 * n))⁻¹ = 2 ^ (4 * n) * (((q : ℝ) ^ n)⁻¹ * δ) := by
      rw [div_pow, inv_div, hYdef, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 + ε' / 2)) (2 * n),
        ← Real.rpow_mul hq0.le, hδdef,
        show (1 / 2 + ε' / 2) * ((2 * n : ℕ) : ℝ) = (n : ℝ) + ε' * n by push_cast; ring,
        Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_neg hq0.le,
        show (4 : ℝ) ^ (2 * n) = 2 ^ (4 * n) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf]
      field_simp
    rw [e, pow_add]
    have : 0 ≤ (2 : ℝ) ^ (4 * n) * (((q : ℝ) ^ n)⁻¹ * δ) := by positivity
    nlinarith
  have hYpow1 : 3 * ((Y / 4) ^ n)⁻¹ ≤ 2 ^ (2 * n + 2) * δ := by
    have e : ((Y / 4) ^ n)⁻¹ = 2 ^ (2 * n) * (Y ^ n)⁻¹ := by
      rw [div_pow, inv_div, show (4 : ℝ) ^ n = 2 ^ (2 * n) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
      ring
    have hY : (Y ^ n)⁻¹ ≤ δ := by
      rw [hYdef, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 + ε' / 2)) n, ← Real.rpow_mul hq0.le,
        hδdef, Real.rpow_neg hq0.le]
      apply inv_anti₀ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hq1.le (by nlinarith)
    rw [e, pow_add]
    have : 0 ≤ (2 : ℝ) ^ (2 * n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hY this]
  -- main terms
  set M := (1 - x) ^ k with hMdef
  set Mc : ℝ := (Fintype.card (Rq q n)ˣ : ℝ) with hMcdef
  have hM : (1 / 2 : ℝ) ^ k ≤ M := pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hMc : Mc = (q : ℝ) ^ n * M := by
    have h1 : 1 ≤ q ^ F.d := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
    have hqn' : (q : ℝ) ^ n = ((q : ℝ) ^ F.d) ^ k := by rw [← pow_mul, F.d_mul_k]
    rw [hMcdef, card_units F, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hMdef,
      hxdef, Factorization.x, hqn', ← mul_pow]
    congr 1
    field_simp
  have hMcpos : 0 < Mc := by rw [hMc]; positivity
  have hxpow : ∀ m : ℕ, x ^ m = ((q : ℝ) ^ (((m * F.d : ℕ) : ℝ)))⁻¹ := fun m => by
    rw [hxdef, Factorization.x, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm]
  have hxδ : ∀ m : ℕ, (n : ℝ) ≤ 2 * (m * F.d : ℕ) → x ^ m ≤ δ := by
    intro m hm
    rw [hxpow, hδdef, Real.rpow_neg hq0.le]
    apply inv_anti₀ (by positivity)
    have h3 := mul_le_mul_of_nonneg_right hε'3.le (by linarith only [hn1] : (0 : ℝ) ≤ n)
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith only [h3, hm])
  have hd : (n : ℝ) = F.d * k := by rw [hkdef]; exact_mod_cast F.d_mul_k.symm
  have hx1δ : x ≤ δ := by
    have h := hxpow 1
    rw [pow_one] at h
    rw [h, hδdef, Real.rpow_neg hq0.le]
    apply inv_anti₀ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    have hd0 : (0 : ℝ) < F.d := by exact_mod_cast F.d_pos
    have e : ε' * n = F.d * (k * ε') := by rw [hd]; ring
    push_cast
    rw [e, one_mul]
    exact mul_le_of_le_one_right hd0.le (by linarith only [hkε, hk0, hε'])
  have hcq : 0 < ((q : ℝ) ^ n)⁻¹ := by positivity
  set η := (2 : ℝ) ^ (6 * n + 2) * δ with hηdef
  have hη0 : 0 ≤ η := by positivity
  have herr : ∀ c : ℝ, 0 ≤ c → 2 ^ k * (2 ^ (4 * n + 2) * (c * δ)) ≤ η * (c * M) := by
    intro c hc
    have h4 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * (2 ^ (4 * n + 2) * (c * δ))
        = (2 ^ k * 2 ^ k) * 2 ^ (4 * n + 2) * (1 / 2) ^ k * (c * δ) := by
          rw [show ((2 : ℝ) ^ k * 2 ^ k) * 2 ^ (4 * n + 2) * (1 / 2) ^ k * (c * δ)
            = (2 ^ k * (1 / 2) ^ k) * (2 ^ k * (2 ^ (4 * n + 2) * (c * δ))) by ring, h4,
            one_mul]
      _ ≤ 2 ^ (2 * n) * 2 ^ (4 * n + 2) * M * (c * δ) := by
          gcongr
          rw [← pow_add]; exact h2pow _ _ (by omega)
      _ = η * (c * M) := by
          rw [hηdef, ← pow_add, show 2 * n + (4 * n + 2) = 6 * n + 2 by ring]; ring
  -- the denominators
  have hden : ∀ z : Rq q n, |mass (dgauss hσ (0 : Fin n → ℝ)) (accZ z) - M| ≤ η * M := by
    intro z
    rw [den_incl_excl F hσ z]
    have hterm : ∀ S : Finset (Fin k),
        |mass (dgauss hσ (0 : Fin n → ℝ)) {f | ∀ j ∈ S, crt F (redHom q n f - z) j = 0}
          - 1 * x ^ S.card| ≤ 2 ^ (2 * n + 2) * δ := by
      intro S
      by_cases hS : 2 * S.card ≤ k
      · have hsm : dualTail σ (idealLat F S) ≤ δ := by
          apply dualTail_idealLat_le F hirr S hσ hδ0
          refine le_trans ?_ hσB
          have hL := log_le_n_log (c := 2) (by norm_num) (by norm_num) hn1 hq1.le hδ0 rfl hinvδ
          have hL0 : 0 ≤ Real.log (2 * n * (1 + 1 / δ)) :=
            Real.log_nonneg (by
              have : 0 < 1 / δ := by positivity
              exact one_le_mul_of_one_le_of_one_le (by linarith only [hn1])
                (by linarith only [this]))
          refine mul_le_mul (sqrt_le_n_sqrt (by linarith only [hn1]) hL0 hL)
            (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity) (by positivity)
          have h1 : (2 * S.card : ℝ) ≤ k := by exact_mod_cast hS
          have h2 : 0 ≤ (k : ℝ) * ε' * k := by positivity
          rw [div_le_iff₀ hk0]; linarith only [h1, h2]
        refine (den_coset_approx F hσ z S hsm hδ2).trans ?_
        have h1 : x ^ S.card ≤ 1 := pow_le_one₀ hx0.le (by linarith only [hx2])
        have h2 : (4 : ℝ) ≤ 2 ^ (2 * n + 2) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ _ := h2pow _ _ (by omega)
        rw [one_mul]
        calc 4 * δ * x ^ S.card ≤ 4 * δ * 1 := by gcongr
          _ ≤ 2 ^ (2 * n + 2) * δ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right h2 hδ0.le
      · push Not at hS
        refine abs_sub_le_of_le (mass_nonneg _ _) ?_ (by positivity) ?_
        · refine le_trans ?_ (hmass1.trans hYpow1)
          exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (toOuterMeasure_le_of_sep (by omega) hσ _ (den_sep F hirr z S (hden_sep S hS)))
        · rw [one_mul]
          refine (hxδ _ ?_).trans (le_mul_of_one_le_left hδ0.le (one_le_pow₀ (by norm_num)))
          have hd0 : (0 : ℝ) < F.d := by exact_mod_cast F.d_pos
          have h1 : (k : ℝ) < 2 * S.card := by exact_mod_cast hS
          push_cast
          rw [hd]
          have h2 := mul_lt_mul_of_pos_left h1 hd0
          linarith only [h2]
    have h := incl_excl_approx' (k := k) (x := x) (c := 1)
      (fun S => mass (dgauss hσ (0 : Fin n → ℝ)) {f | ∀ j ∈ S, crt F (redHom q n f - z) j = 0})
      hterm
    rw [one_mul] at h
    refine h.trans ?_
    calc (2 : ℝ) ^ k * (2 ^ (2 * n + 2) * δ) ≤ 2 ^ k * (2 ^ (4 * n + 2) * (1 * δ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h2pow _ _ (by omega)) hδ0.le) (by positivity)
      _ ≤ η * (1 * M) := herr 1 zero_le_one
      _ = η * M := by ring
  -- the bad sets
  set B0 := (q : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ) - F.k * (ε' / 2)) with hB0def
  have hnum0 : ∀ a : (Rq q n)ˣ, (![1, -a] : Fin 2 → (Rq q n)ˣ) ∉ badSet F 2 Finset.univ B0 →
      dualTail σ (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) ∅) ≤ δ := by
    intro a ha
    obtain ⟨hB, hBq, hσB'⟩ := second_arith F (m := 2) (by norm_num) (ε := ε' / 2)
      (L := Real.log (2 * ((2 * n : ℕ) : ℝ) * (1 + 1 / δ))) (σ := σ) (by positivity) (by
        rw [show 2 * ((2 * n : ℕ) : ℝ) * (1 + 1 / δ) = 4 * n * (1 + 1 / δ) by push_cast; ring]
        refine le_trans ?_ hσB
        refine mul_le_mul (hsL 4 (by norm_num) le_rfl) (le_of_eq ?_) (by positivity)
          (by positivity)
        congr 1; push_cast; ring)
    refine dualTail_le_of_not_mem_badSet F hB hBq hσ hδ0 _ ?_ hσB'
    rw [Finset.compl_empty]; exact ha
  -- `good` is kept opaque so that `Decidable (good a)` is `Classical.propDecidable`
  obtain ⟨good, hgooddef⟩ : ∃ good : (Rq q n)ˣ → Prop, good = fun a =>
    (![1, -a] : Fin 2 → (Rq q n)ˣ) ∉ badSet F 2 Finset.univ B0 ∧
      ∀ j : Fin k, (![1, -a] : Fin 2 → (Rq q n)ˣ) ∉ perpBadSet F 2 {j}
        ((q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
          (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
            Real.sqrt n) := ⟨_, rfl⟩
  have hgood : ∀ a : (Rq q n)ˣ, good a →
      |(ratioDist hσ p y1 y2 a).toReal - 1 / Mc| ≤ 8 * η / Mc := by
    intro a ha
    simp only [hgooddef] at ha
    have hterm : ∀ S : Finset (Fin k),
        |mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
            {x | redHom q n (pairEquiv n x).1 - zOf p y1
                = a * (redHom q n (pairEquiv n x).2 - zOf p y2)
              ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - zOf p y2) j = 0}
          - ((q : ℝ) ^ n)⁻¹ * x ^ S.card| ≤ 2 ^ (4 * n + 2) * (((q : ℝ) ^ n)⁻¹ * δ) := by
      intro S
      have h4 : (4 : ℝ) ≤ 2 ^ (4 * n + 2) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ _ := h2pow _ _ (by omega)
      rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · refine (num_coset_approx F hσ a _ _ ∅ (hnum0 a ha.1) hδ2).trans ?_
        rw [Finset.card_empty, pow_zero, mul_one]
        have : 0 ≤ ((q : ℝ) ^ n)⁻¹ * δ := by positivity
        calc 4 * δ * ((q : ℝ) ^ n)⁻¹ = 4 * (((q : ℝ) ^ n)⁻¹ * δ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 this
      · refine abs_sub_le_of_le (mass_nonneg _ _) ?_ (by positivity) ?_
        · refine le_trans ?_ (hmass2.trans hYpow2)
          exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (toOuterMeasure_le_of_sep (by omega) hσ _ (num_sep F a _ _ hj h2Nq
              (fun h => ha.2 j (perpBadSet_mono F {j} (hBL j) h))))
        · have hxs : x ^ S.card ≤ x :=
            pow_le_of_le_one hx0.le (by linarith only [hx2]) (Finset.card_ne_zero.mpr ⟨j, hj⟩)
          have : ((q : ℝ) ^ n)⁻¹ * x ^ S.card ≤ ((q : ℝ) ^ n)⁻¹ * δ :=
            mul_le_mul_of_nonneg_left (hxs.trans hx1δ) hcq.le
          exact this.trans (le_mul_of_one_le_left (by positivity) (by linarith only [h4]))
    have hnum := incl_excl_approx' (k := k) (x := x) (c := ((q : ℝ) ^ n)⁻¹)
      (fun S => mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
        {x | redHom q n (pairEquiv n x).1 - zOf p y1
            = a * (redHom q n (pairEquiv n x).2 - zOf p y2)
          ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - zOf p y2) j = 0}) hterm
    rw [← num_incl_excl F hσ (a : Rq q n)] at hnum
    have h := ratio_approx hcq hMpos hη0 hδsmall (hnum.trans (herr _ hcq.le)) (hden (zOf p y1))
      (hden (zOf p y2))
    rw [ratioDist_toReal]
    have hc : ((q : ℝ) ^ n)⁻¹ / M = 1 / Mc := by rw [hMc]; field_simp
    rw [hc] at h
    refine h.trans (le_of_eq ?_); ring
  -- counting the bad `a`
  have hc2 : (Fintype.card (Fin 2 → (Rq q n)ˣ) : ℝ) = Mc * Mc := by
    rw [Fintype.card_fun, Fintype.card_fin, hMcdef]; push_cast; ring
  have hqδ : (q : ℝ) ^ (-(ε' / 2 * ((2 : ℕ) : ℝ) * n)) = δ := by
    rw [hδdef]; congr 1; push_cast; ring
  have hdiv : ∀ A T : ℝ, A * Mc ≤ T → T ≤ 2 ^ (8 * n) * δ * (Mc * Mc) →
      A ≤ 2 ^ (8 * n) * δ * Mc := fun A T h1 h2 =>
    le_of_mul_le_mul_right ((h1.trans h2).trans_eq (by ring)) hMcpos
  have hA : ((Finset.univ.filter fun a : (Rq q n)ˣ =>
      (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Finset.univ B0).card : ℝ)
        ≤ 2 ^ (8 * n) * δ * Mc := by
    refine hdiv _ ((badSet F 2 Finset.univ B0).card : ℝ)
      (by rw [hMcdef]; exact_mod_cast card_pair_bad_le F Finset.univ B0) ?_
    have := lemma3_2_second F (m := 2) (by norm_num) (ε' / 2)
    rw [hc2, hqδ, show 4 * 2 * n = 8 * n by ring] at this
    exact this
  have hBj : ∀ j : Fin k, ((Finset.univ.filter fun a : (Rq q n)ˣ =>
      (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ perpBadSet F 2 {j}
        ((q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
          (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
            Real.sqrt n)).card : ℝ) ≤ 2 ^ (8 * n) * δ * Mc := by
    intro j
    refine hdiv _ ((perpBadSet F 2 {j} ((q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
          (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
            Real.sqrt n)).card : ℝ)
      (by rw [hMcdef]; exact_mod_cast card_pair_perpBad_le F {j} _) ?_
    have := lemma3_3_first F hirr (m := 2) (by norm_num) {j} (ε' / 2)
    rw [hc2, hqδ, show 4 * 2 * n = 8 * n by ring] at this
    exact this
  have hbad : ((Finset.univ.filter fun a => ¬ good a).card : ℝ) ≤ 2 ^ (9 * n) * δ * Mc := by
    have hsub : (Finset.univ.filter fun a => ¬ good a) ⊆
        (Finset.univ.filter fun a : (Rq q n)ˣ =>
          (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Finset.univ B0) ∪
        (Finset.univ : Finset (Fin k)).biUnion fun j =>
          Finset.univ.filter fun a : (Rq q n)ˣ =>
            (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ perpBadSet F 2 {j}
              ((q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
                (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
                  Real.sqrt n) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgooddef, not_and_or,
        not_forall, not_not] at ha
      rw [Finset.mem_union, Finset.mem_biUnion]
      rcases ha with h | ⟨j, hj⟩
      · left; simpa using h
      · right; exact ⟨j, Finset.mem_univ _, by simpa using hj⟩
    have hk2 : ((k : ℕ) : ℝ) + 1 ≤ 2 ^ n := by
      have : k + 1 ≤ 2 ^ n := (Nat.lt_two_pow_self).trans_le' (by omega)
      exact_mod_cast this
    calc ((Finset.univ.filter fun a => ¬ good a).card : ℝ)
        ≤ ((Finset.univ.filter fun a : (Rq q n)ˣ =>
            (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Finset.univ B0).card : ℝ) +
          ∑ j : Fin k, ((Finset.univ.filter fun a : (Rq q n)ˣ =>
            (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ perpBadSet F 2 {j}
              ((q : ℝ) ^ (1 / ((2 : ℕ) : ℝ) +
                (1 - 1 / ((2 : ℕ) : ℝ)) * (({j} : Finset (Fin k)).card : ℝ) / F.k - ε' / 2) /
                  Real.sqrt n)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ ≤ 2 ^ (8 * n) * δ * Mc + ∑ _j : Fin k, 2 ^ (8 * n) * δ * Mc :=
          add_le_add hA (Finset.sum_le_sum fun j _ => hBj j)
      _ = ((k : ℝ) + 1) * (2 ^ (8 * n) * δ * Mc) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 ^ n * (2 ^ (8 * n) * δ * Mc) := by gcongr
      _ = 2 ^ (9 * n) * δ * Mc := by
          rw [show 9 * n = n + 8 * n by ring, pow_add]; ring
  have hfinal : 8 * η + 2 ^ (9 * n) * δ ≤ 2 ^ (10 * n) * δ := by
    have e : 8 * η = 2 ^ (6 * n + 5) * δ := by
      rw [hηdef, show 6 * n + 5 = 6 * n + 2 + 3 by ring, pow_add]; ring
    rw [e]
    have a1 := h2pow (6 * n + 5) (9 * n) (by omega)
    have a3 : (2 : ℝ) ^ (9 * n) * 2 ≤ 2 ^ (10 * n) := by
      rw [← pow_succ]; exact h2pow _ _ (by omega)
    calc 2 ^ (6 * n + 5) * δ + 2 ^ (9 * n) * δ ≤ 2 ^ (9 * n) * δ + 2 ^ (9 * n) * δ :=
          add_le_add_left (mul_le_mul_of_nonneg_right a1 hδ0.le) _
      _ = 2 ^ (9 * n) * 2 * δ := by ring
      _ ≤ 2 ^ (10 * n) * δ := mul_le_mul_of_nonneg_right a3 hδ0.le
  exact (tv_le_of_good (ratioDist hσ p y1 y2) good hη0 hgood hbad).trans
    (ENNReal.ofReal_le_ofReal hfinal)

end FheSchemes.NTRU.Regularity
