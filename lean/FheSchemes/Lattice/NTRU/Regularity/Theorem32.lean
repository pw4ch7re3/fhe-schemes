/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Theorem32Setup

/-!
# [SS11, Theorem 3.2], first bound

**Theorem 3.2** ([SS11]). For `0 < ε′ < 1/3`, `p ∈ R_q^×`, `y_i ∈ R_q`, `z_i = −y_i p⁻¹` and
`σ ≥ n·√(ln(8nq))·q^{1/2 + ε′}`:
`Δ[(y_1 + p·D^×_{σ,z_1})/(y_2 + p·D^×_{σ,z_2}) mod q ; U(R_q^×)] ≤ 2^{10n} q^{−⌊ε′k⌋·n/k}`
(`theorem3_2_first`).

The proof is the paper's: inclusion–exclusion over the factors of `x^n + 1`
(`num_incl_excl`, `den_incl_excl`, Eqs. (1), (2)), each term a coset probability computed by
the pointwise form of Lemma 2.4 (`num_coset_approx`, `den_coset_approx`), with smoothing from
Lemma 3.4's argument (`(1, −a) ∉` the bad set of Lemma 3.2) for the numerator and from Lemma 3.5's
`dualTail_idealLat_le` for the denominators.

Differences from the text, all inside the proof:
* One threshold `s_0 = ⌊ε′k⌋` and one `δ = q^{−s_0 d}` are used for numerator and denominators;
  terms with `|S| > s_0` are bounded by monotonicity in `S` (`incl_excl_approx`).
* The bad `a` are counted through pairs: `L(c·a, I) = L(a, I)` (`latA_smul`), so
  `#{a : (1, −a) bad}·|R_q^×| ≤ #{bad pairs}` (`card_pair_bad_le`), then Lemma 3.2 with `m = 2`.
* The relative errors combine as `|N/(A_1A_2) − 1/|R_q^×|| ≤ 8η/|R_q^×|`, `η = 4^{k+1}δ`
  (`ratio_approx`); `|R_q^×| = q^n(1 − q^{−d})^k` (`card_units`).
-/

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian PMF

set_option linter.unusedSectionVars false

/-! ### Real-number estimates -/

/-- `Σ_{S ⊆ [k]} (−1)^{|S|} x^{|S|} = (1 − x)^k`. -/
lemma alt_sum_pow (k : ℕ) (x : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ S.card * x ^ S.card
      = (1 - x) ^ k := by
  have h := Finset.prod_add (fun _ : Fin k => -x) (fun _ => (1 : ℝ)) Finset.univ
  simp only [Finset.prod_const, one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at h
  rw [show (1 - x) = -x + 1 by ring, h]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **Lemma** (the estimate of [SS11, proof of Theorem 3.2]). If the terms `t_S` of an
inclusion–exclusion sum are within relative error `4δ`, `δ = x^{s_0}`, of `c·x^{|S|}` for
`|S| ≤ s_0`, and `t` is antitone in `S`, then
`|Σ_S (−1)^{|S|} t_S − c(1 − x)^k| ≤ 2^k·4cδ`. -/
lemma incl_excl_approx {k s0 : ℕ} {x c : ℝ} (t : Finset (Fin k) → ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hc : 0 ≤ c) (hδ : x ^ s0 ≤ 1 / 2)
    (h1 : ∀ S : Finset (Fin k), S.card ≤ s0 →
      |t S - c * x ^ S.card| ≤ 4 * x ^ s0 * (c * x ^ S.card))
    (h2 : ∀ S S' : Finset (Fin k), S' ⊆ S → t S ≤ t S') (h0 : ∀ S, 0 ≤ t S) :
    |∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ S.card * t S - c * (1 - x) ^ k|
      ≤ 2 ^ k * (4 * c * x ^ s0) := by
  have hδ0 : 0 ≤ x ^ s0 := pow_nonneg hx0 _
  have hterm : ∀ S : Finset (Fin k), |t S - c * x ^ S.card| ≤ 4 * c * x ^ s0 := by
    intro S
    have hxS : x ^ S.card ≤ 1 := pow_le_one₀ hx0 hx1
    by_cases hS : S.card ≤ s0
    · refine (h1 S hS).trans ?_
      have : 0 ≤ c * x ^ s0 := mul_nonneg hc hδ0
      nlinarith [mul_le_mul_of_nonneg_left hxS this]
    · push Not at hS
      obtain ⟨S', hS'S, hS'⟩ := Finset.exists_subset_card_eq hS.le
      have ht := h2 S S' hS'S
      have h1' := (abs_le.mp (h1 S' hS'.le)).2
      rw [hS'] at h1'
      have hcx : c * x ^ S.card ≤ c * x ^ s0 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hS.le) hc
      have hcx0 : 0 ≤ c * x ^ S.card := mul_nonneg hc (pow_nonneg hx0 _)
      have hcd : 0 ≤ c * x ^ s0 := mul_nonneg hc hδ0
      have : 4 * x ^ s0 * (c * x ^ s0) ≤ 2 * (c * x ^ s0) := by nlinarith
      rw [abs_le]; constructor <;> nlinarith [h0 S]
  rw [← alt_sum_pow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        |(-1 : ℝ) ^ S.card * t S - c * ((-1) ^ S.card * x ^ S.card)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powerset, 4 * c * x ^ s0 := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [show (-1 : ℝ) ^ S.card * t S - c * ((-1) ^ S.card * x ^ S.card)
          = (-1) ^ S.card * (t S - c * x ^ S.card) by ring, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact hterm S
    _ = 2 ^ k * (4 * c * x ^ s0) := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring

/-- **Lemma.** Relative errors `η ≤ 1/4` on `N ≈ cM`, `A_1, A_2 ≈ M` give
`|N/(A_1 A_2) − c/M| ≤ 8η·c/M`. -/
lemma ratio_approx {N A1 A2 c M η : ℝ} (hc : 0 < c) (hM : 0 < M) (hη : 0 ≤ η)
    (hη4 : η ≤ 1 / 4) (hN : |N - c * M| ≤ η * (c * M)) (h1 : |A1 - M| ≤ η * M)
    (h2 : |A2 - M| ≤ η * M) :
    |N / (A1 * A2) - c / M| ≤ 8 * η * (c / M) := by
  have hA1 := abs_le.mp h1
  have hA2 := abs_le.mp h2
  have hA1l : 3 / 4 * M ≤ A1 := by nlinarith
  have hA2l : 3 / 4 * M ≤ A2 := by nlinarith
  have hA2u : A2 ≤ 5 / 4 * M := by nlinarith
  have hA1p : 0 < A1 := by linarith
  have hA2p : 0 < A2 := by linarith
  have hnum : |N * M - A1 * A2 * c| ≤ 13 / 4 * η * c * M ^ 2 := by
    rw [show N * M - A1 * A2 * c
      = (N - c * M) * M + c * M * (M - A2) + c * A2 * (M - A1) by ring]
    calc _ ≤ |(N - c * M) * M| + |c * M * (M - A2)| + |c * A2 * (M - A1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |N - c * M| * M + c * M * |A2 - M| + c * A2 * |A1 - M| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hM, abs_of_pos hc,
            abs_of_pos hA2p, abs_sub_comm M A2, abs_sub_comm M A1]
      _ ≤ η * (c * M) * M + c * M * (η * M) + c * (5 / 4 * M) * (η * M) := by
          gcongr
      _ = 13 / 4 * η * c * M ^ 2 := by ring
  rw [div_sub_div _ _ (mul_pos hA1p hA2p).ne' hM.ne', abs_div,
    abs_of_pos (mul_pos (mul_pos hA1p hA2p) hM), div_le_iff₀ (mul_pos (mul_pos hA1p hA2p) hM)]
  have hAA : 9 / 16 * M ^ 2 ≤ A1 * A2 := by nlinarith
  calc |N * M - A1 * A2 * c| ≤ 13 / 4 * η * c * M ^ 2 := hnum
    _ ≤ 8 * η * c * (9 / 16 * M ^ 2) := by nlinarith [mul_nonneg hη hc.le, sq_nonneg M]
    _ ≤ 8 * η * c * (A1 * A2) := by gcongr
    _ = 8 * η * (c / M) * (A1 * A2 * M) := by field_simp


/-! ### Probabilities of cosets -/

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

lemma mass_modLat {N : ℕ} (P : PMF (Fin N → ℤ)) (H : AddSubgroup (Fin N → ZMod q))
    (C : (Fin N → ZMod q) ⧸ H) : mass P (modLat H ⁻¹' {C}) = ((P.map (modLat H)) C).toReal := by
  rw [mass, ← toOuterMeasure_map_apply, toOuterMeasure_apply_singleton]

/-- `x = q^{−d}`. -/
noncomputable def Factorization.x : ℝ := ((q : ℝ) ^ F.d)⁻¹

lemma Factorization.x_pos : 0 < F.x := by
  have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  unfold Factorization.x; positivity

lemma Factorization.x_le_half : F.x ≤ 1 / 2 := by
  unfold Factorization.x
  have h : (2 : ℝ) ≤ (q : ℝ) ^ F.d := by exact_mod_cast two_le_qd F
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- **Lemma** ([SS11, proof of Theorem 3.2]). If `σ ≥ η_δ((1,−a)^⊥(I_S))`, then
`D_{ℤ^{2n},σ}((z_1,z_2) + (1,−a)^⊥(I_S)) = q^{−n−|S|d}(1 ± 4δ)`. -/
theorem num_coset_approx {σ δ : ℝ} (hσ : 0 < σ) (a : (Rq q n)ˣ) (z1 z2 : Rq q n)
    (S : Finset (Fin F.k))
    (hδ : dualTail σ (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S) ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    |mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
        {x | redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
          ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - z2) j = 0}
      - ((q : ℝ) ^ n)⁻¹ * F.x ^ S.card|
      ≤ 4 * δ * (((q : ℝ) ^ n)⁻¹ * F.x ^ S.card) := by
  rw [num_event_eq, mass_modLat]
  have h := lemma2_4_pointwise hσ 0 _ hδ hδ2 (QuotientAddGroup.mk (flatEquiv q n 2 ![z1, z2]))
  rw [card_quot_perpS] at h
  have he : (1 : ℝ) / ((q ^ (n + S.card * F.d) : ℕ) : ℝ) = ((q : ℝ) ^ n)⁻¹ * F.x ^ S.card := by
    rw [Factorization.x]; push_cast
    rw [pow_add, pow_mul', one_div, mul_inv, inv_pow]
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_div_assoc, div_eq_mul_one_div δ, he]; ring

/-- **Lemma** ([SS11, proof of Theorem 3.2]). If `σ ≥ η_δ(I_S + qℤ^n)`, then
`D_{ℤ^n,σ}(z + I_S) = q^{−|S|d}(1 ± 4δ)`. -/
theorem den_coset_approx {σ δ : ℝ} (hσ : 0 < σ) (z : Rq q n) (S : Finset (Fin F.k))
    (hδ : dualTail σ (idealLat F S) ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    |mass (dgauss hσ (0 : Fin n → ℝ)) {f | ∀ j ∈ S, crt F (redHom q n f - z) j = 0}
      - 1 * F.x ^ S.card| ≤ 4 * δ * (1 * F.x ^ S.card) := by
  rw [den_event_eq, mass_modLat]
  have h := lemma2_4_pointwise hσ 0 _ hδ hδ2 (QuotientAddGroup.mk (coeff z))
  rw [card_quot_idealLat'] at h
  have he : (1 : ℝ) / ((q ^ (S.card * F.d) : ℕ) : ℝ) = 1 * F.x ^ S.card := by
    rw [Factorization.x]; push_cast
    rw [pow_mul', one_div, inv_pow, one_mul]
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_div_assoc, div_eq_mul_one_div δ, he]; ring

/-! ### Inclusion–exclusion -/

open Classical in
/-- **Lemma** ([SS11, Eq. (1)]). `D_{ℤ^{2n}}(u_1 = a u_2, u_2 ∈ R_q^×)
= Σ_S (−1)^{|S|} D_{ℤ^{2n}}(u_1 = a u_2, u_2 ∈ I_S)`. -/
theorem num_incl_excl {σ : ℝ} (hσ : 0 < σ) (a : Rq q n) (z1 z2 : Rq q n) :
    mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
        {x | redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
          ∧ IsUnit (redHom q n (pairEquiv n x).2 - z2)}
      = ∑ S ∈ (Finset.univ : Finset (Fin F.k)).powerset, (-1) ^ S.card *
          mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
            {x | redHom q n (pairEquiv n x).1 - z1 = a * (redHom q n (pairEquiv n x).2 - z2)
              ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - z2) j = 0} := by
  rw [← mass_and_forall_not]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, isUnit_iff_crt F, ne_eq]

open Classical in
/-- **Lemma** ([SS11, Eq. (2)]). `D_{ℤ^n}(z + R_q^×) = Σ_S (−1)^{|S|} D_{ℤ^n}(z + I_S)`. -/
theorem den_incl_excl {σ : ℝ} (hσ : 0 < σ) (z : Rq q n) :
    mass (dgauss hσ (0 : Fin n → ℝ)) (accZ z)
      = ∑ S ∈ (Finset.univ : Finset (Fin F.k)).powerset, (-1) ^ S.card *
          mass (dgauss hσ (0 : Fin n → ℝ)) {f | ∀ j ∈ S, crt F (redHom q n f - z) j = 0} := by
  rw [← mass_forall_not]
  congr 1
  ext f
  simp only [accZ, Set.mem_ofPred_eq, isUnit_iff_crt F, ne_eq]

/-- **Lemma.** `Pr[ratio = a] = D_{ℤ^{2n}}(u_1 = a u_2, u_2 ∈ R_q^×)/(D(A_1)·D(A_2))`. -/
theorem ratioDist_toReal {σ : ℝ} (hσ : 0 < σ) (p : (Rq q n)ˣ) (y1 y2 : Rq q n) (a : (Rq q n)ˣ) :
    (ratioDist hσ p y1 y2 a).toReal
      = mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
          {x | redHom q n (pairEquiv n x).1 - zOf p y1
              = a * (redHom q n (pairEquiv n x).2 - zOf p y2)
            ∧ IsUnit (redHom q n (pairEquiv n x).2 - zOf p y2)} /
        (mass (dgauss hσ (0 : Fin n → ℝ)) (accZ (zOf p y1)) *
          mass (dgauss hσ (0 : Fin n → ℝ)) (accZ (zOf p y2))) := by
  rw [ratioDist_apply, ratio_event_eq, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]
  rfl

/-- `Pr[ratio = a] = 0` for `a ∉ R_q^×`. -/
theorem ratioDist_eq_zero {σ : ℝ} (hσ : 0 < σ) (p : (Rq q n)ˣ) (y1 y2 : Rq q n) {a : Rq q n}
    (ha : ¬ IsUnit a) : ratioDist hσ p y1 y2 a = 0 := by
  rw [ratioDist_apply, ratio_event_eq_empty p y1 y2 ha, Set.preimage_empty,
    MeasureTheory.measure_empty,
    zero_mul, zero_mul]

/-! ### The bad `a` ([SS11, proof of Theorem 3.2]) -/

omit [NeZero n] in
lemma latA_smul {m : ℕ} (c : (Rq q n)ˣ) (a : Fin m → Rq q n) (I : Ideal (Rq q n)) :
    latA (fun i => (c : Rq q n) * a i) I = latA a I := by
  ext t
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨c * s, fun i => by rw [← mul_assoc, mul_comm (a i)]; exact hs i⟩
  · rintro ⟨s, hs⟩
    refine ⟨(↑c⁻¹ : Rq q n) * s, fun i => ?_⟩
    rw [show (c : Rq q n) * a i * ((↑c⁻¹ : Rq q n) * s) = a i * s by
      rw [mul_comm (c : Rq q n), mul_assoc, ← mul_assoc (c : Rq q n), Units.mul_inv, one_mul]]
    exact hs i

/-- `L(c·a, I_S) = L(a, I_S)` for `c ∈ R_q^×`: the bad set is invariant under scaling. -/
lemma mem_badSet_smul {m : ℕ} (S : Finset (Fin F.k)) (B : ℝ) (c : (Rq q n)ˣ)
    (w : Fin m → (Rq q n)ˣ) :
    (fun i => c * w i) ∈ badSet F m S B ↔ w ∈ badSet F m S B := by
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mul]
  rw [latA_smul]

open Classical in
/-- **Lemma.** `#{a : (1, −a) bad}·|R_q^×| ≤ #bad pairs`, via `(c, a) ↦ (c, −ca)`. -/
theorem card_pair_bad_le (S : Finset (Fin F.k)) (B : ℝ) :
    (Finset.univ.filter fun a : (Rq q n)ˣ =>
        (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 S B).card * Fintype.card (Rq q n)ˣ
      ≤ (badSet F 2 S B).card := by
  rw [mul_comm, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun pr : (Rq q n)ˣ × (Rq q n)ˣ => fun i => pr.1 * (![1, -pr.2] : Fin 2 → (Rq q n)ˣ) i)
    ?_ ?_
  · intro pr hpr
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.coe_univ, Set.mem_univ, true_and] at hpr
    exact (mem_badSet_smul F S B pr.1 _).mpr hpr.2
  · intro pr _ pr' _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0] at h1
    have := mul_left_cancel h1
    exact Prod.ext h0 (neg_injective this)

/-! ### Arithmetic of the hypothesis on `σ` -/

/-- `ln(c·n·(1 + 1/δ)) ≤ n·ln(8nq)` for `c ≤ 4` and `1/δ ≤ q^n`. -/
lemma log_le_n_log {c N Q δ : ℝ} (hc : 0 < c) (hc4 : c ≤ 4) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hδ : 0 < δ) {k : ℕ} (hNk : (k : ℝ) = N) (hδQ : 1 / δ ≤ Q ^ k) :
    Real.log (c * N * (1 + 1 / δ)) ≤ N * Real.log (8 * N * Q) := by
  have hQk : 1 ≤ Q ^ k := one_le_pow₀ hQ
  have h1 : c * N * (1 + 1 / δ) ≤ 8 * N * Q ^ k := by
    have : 1 + 1 / δ ≤ 2 * Q ^ k := by linarith
    calc c * N * (1 + 1 / δ) ≤ 4 * N * (2 * Q ^ k) := by
          gcongr
      _ = 8 * N * Q ^ k := by ring
  have hpos : 0 < c * N * (1 + 1 / δ) := by positivity
  have hQ0 : 0 < Q := by linarith
  have hl8 : 0 ≤ Real.log (8 * N) := Real.log_nonneg (by linarith)
  calc Real.log (c * N * (1 + 1 / δ)) ≤ Real.log (8 * N * Q ^ k) :=
        Real.log_le_log hpos h1
    _ = Real.log (8 * N) + N * Real.log Q := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hNk]
    _ ≤ N * Real.log (8 * N) + N * Real.log Q := by nlinarith
    _ = N * Real.log (8 * N * Q) := by
        rw [Real.log_mul (by positivity) hQ0.ne']; ring

/-- `√(nL/π) ≤ n√Λ` for `0 ≤ L ≤ nΛ`. -/
lemma sqrt_le_n_sqrt {N L Λ : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) (hLΛ : L ≤ N * Λ) :
    Real.sqrt (N * L / Real.pi) ≤ N * Real.sqrt Λ := by
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc Real.sqrt (N * L / Real.pi) ≤ Real.sqrt (N * N * Λ) := by
        apply Real.sqrt_le_sqrt
        calc N * L / Real.pi ≤ N * L := div_le_self (mul_nonneg hN hL) hπ
          _ ≤ N * (N * Λ) := mul_le_mul_of_nonneg_left hLΛ hN
          _ = N * N * Λ := by ring
    _ = N * Real.sqrt Λ := by rw [Real.sqrt_mul (mul_self_nonneg N), Real.sqrt_mul_self hN]

/-- `a − b ≤ r` in `ℝ` gives `a − b ≤ ofReal r` in `ℝ≥0∞`. -/
lemma sub_le_ofReal {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {r : ℝ} (hr : 0 ≤ r)
    (h : a.toReal - b.toReal ≤ r) : a - b ≤ ENNReal.ofReal r := by
  rw [tsub_le_iff_right, ← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add hr ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Theorem 3.2, first bound -/

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Theorem 3.2, first bound** ([SS11]). Let `n ≥ 8` be a power of 2 (`x^n + 1` irreducible
over `ℚ`), `q` prime, `0 < ε′ < 1/3`, `p ∈ R_q^×`, `y_1, y_2 ∈ R_q`, `z_i = −y_i p⁻¹`. If
`σ ≥ n·√(ln(8nq))·q^{1/2 + ε′}`, then for `f_i ← D^×_{σ,z_i}`,
`Δ[(y_1 + p f_1)/(y_2 + p f_2) mod q ; U(R_q^×)] ≤ 2^{10n} q^{−⌊ε′k_q⌋·n/k_q}`. -/
theorem theorem3_2_first (hirr : Irreducible (negacyclicPoly ℚ n)) {σ ε' : ℝ} (hσ : 0 < σ)
    (hε' : 0 < ε') (hε'3 : ε' < 1 / 3)
    (hσB : (n : ℝ) * Real.sqrt (Real.log (8 * n * q)) * (q : ℝ) ^ (1 / 2 + ε') ≤ σ)
    (p : (Rq q n)ˣ) (y1 y2 : Rq q n) :
    tv (ratioDist hσ p y1 y2) ((uniform (Rq q n)ˣ).map Units.val)
      ≤ ENNReal.ofReal (2 ^ (10 * n) * (q : ℝ) ^ (-((⌊ε' * F.k⌋₊ : ℝ) * n / F.k))) := by
  set k := F.k with hkdef
  set s0 := ⌊ε' * k⌋₊ with hs0
  set x := F.x with hxdef
  set δ := x ^ s0 with hδdef
  have hq1 : (1 : ℝ) < q := one_lt_q
  have hq0 : (0 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast F.k_pos
  have hkn : k ≤ n := k_le_n F
  have hs0k : (s0 : ℝ) ≤ ε' * k := Nat.floor_le (by positivity)
  have hs0k' : s0 ≤ k := by
    have : (s0 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hx0 : 0 < x := F.x_pos
  have hx2 : x ≤ 1 / 2 := F.x_le_half
  have hqd : (1 : ℝ) ≤ (q : ℝ) ^ F.d := one_le_pow₀ hq1.le
  -- `q^{−s_0 n/k} = δ`
  have hpow : (q : ℝ) ^ (-((s0 : ℝ) * n / k)) = δ := by
    rw [mul_div_assoc, ← d_real F, Real.rpow_neg hq0.le, ← Nat.cast_mul, Real.rpow_natCast,
      hδdef, hxdef, Factorization.x, inv_pow, ← pow_mul, mul_comm]
  rw [hpow]
  have hδ0 : 0 < δ := pow_pos hx0 _
  rcases Nat.eq_zero_or_pos s0 with h0 | hs0pos
  · refine (tv_le_one _ _).trans ?_
    rw [ENNReal.one_le_ofReal, hδdef, h0, pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  have hδx : δ ≤ x := pow_le_of_le_one hx0.le (by linarith) hs0pos.ne'
  have hδ2 : δ ≤ 1 / 2 := hδx.trans hx2
  set η := (4 : ℝ) ^ (k + 1) * δ with hηdef
  have hη0 : 0 ≤ η := by positivity
  have h2pow : ∀ a b : ℕ, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun a b h =>
    pow_le_pow_right₀ (by norm_num) h
  have h8η : 8 * η = 2 ^ (2 * k + 5) * δ := by
    rw [hηdef, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  have hconst : 8 * η ≤ 2 ^ (10 * n) * δ := by
    rw [h8η]; exact mul_le_mul_of_nonneg_right (h2pow _ _ (by omega)) hδ0.le
  by_cases hη : 1 / 4 < η
  · refine (tv_le_one _ _).trans ?_
    rw [ENNReal.one_le_ofReal]; linarith
  push Not at hη
  -- `1/δ ≤ q^n`
  have hinvδ : 1 / δ ≤ (q : ℝ) ^ n := by
    rw [hδdef, hxdef, Factorization.x, inv_pow, one_div, inv_inv, ← pow_mul]
    refine pow_le_pow_right₀ hq1.le ?_
    calc F.d * s0 ≤ F.d * k := Nat.mul_le_mul_left _ hs0k'
      _ = n := F.d_mul_k
  have hcard_le : ∀ S : Finset (Fin k), S.card ≤ s0 → (S.card : ℝ) / k ≤ ε' := by
    intro S hS
    rw [div_le_iff₀ hk0]
    exact (Nat.cast_le.mpr hS).trans hs0k
  have hΛ : 0 ≤ Real.log (8 * n * q) := Real.log_nonneg (by nlinarith)
  -- smoothing of `I_S + qℤ^n`
  have hden_smooth : ∀ S : Finset (Fin k), S.card ≤ s0 → dualTail σ (idealLat F S) ≤ δ := by
    intro S hS
    apply dualTail_idealLat_le F hirr S hσ hδ0
    refine le_trans ?_ hσB
    have hL := log_le_n_log (c := 2) (by norm_num) (by norm_num) hn1 hq1.le hδ0 rfl hinvδ
    have hL0 : 0 ≤ Real.log (2 * n * (1 + 1 / δ)) :=
      Real.log_nonneg (by have : 0 < 1 / δ := by positivity
                          nlinarith)
    refine mul_le_mul (sqrt_le_n_sqrt (by linarith) hL0 hL)
      (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity) (by positivity)
    have := hcard_le S hS; linarith
  -- smoothing of `(1, −a)^⊥(I_S)` outside the bad set
  set B : Finset (Fin k) → ℝ := fun S =>
    (q : ℝ) ^ ((1 - 1 / ((2 : ℕ) : ℝ)) * Sᶜ.card / F.k - ε' / 2) / Real.sqrt n with hBdef
  have hnum_smooth : ∀ (a : (Rq q n)ˣ) (S : Finset (Fin k)), S.card ≤ s0 →
      (![1, -a] : Fin 2 → (Rq q n)ˣ) ∉ badSet F 2 Sᶜ (B S) →
      dualTail σ (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S) ≤ δ := by
    intro a S hS hbad
    have hL := log_le_n_log (c := 4) (by norm_num) (by norm_num) hn1 hq1.le hδ0 rfl hinvδ
    have hL0 : 0 ≤ Real.log (4 * n * (1 + 1 / δ)) :=
      Real.log_nonneg (by have : 0 < 1 / δ := by positivity
                          nlinarith)
    have harith := first_arith F (m := 2) (by norm_num) S (ε := ε' / 2)
      (L := Real.log (2 * ((2 * n : ℕ) : ℝ) * (1 + 1 / δ))) (σ := σ) (by positivity) (by
        rw [show 2 * ((2 * n : ℕ) : ℝ) * (1 + 1 / δ) = 4 * n * (1 + 1 / δ) by push_cast; ring]
        refine le_trans ?_ hσB
        refine mul_le_mul (sqrt_le_n_sqrt (by linarith) hL0 hL)
          (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by positivity) (by positivity)
        have := hcard_le S hS
        have e : 1 - (1 - 1 / ((2 : ℕ) : ℝ)) * (1 - S.card / F.k) + ε' / 2
            = 1 / 2 + (S.card / k) / 2 + ε' / 2 := by push_cast; ring
        rw [e]; linarith)
    obtain ⟨hB, hBq, hσB'⟩ := harith
    exact dualTail_le_of_not_mem_badSet F hB hBq hσ hδ0 _ hbad hσB'
  -- `|R_q^×| = q^n (1 − x)^k`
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
  have herr : ∀ c : ℝ, 0 ≤ c → 2 ^ k * (4 * c * δ) ≤ η * (c * M) := by
    intro c hc
    have h4 : (4 : ℝ) ^ (k + 1) * (1 / 2) ^ k = 4 * 2 ^ k := by
      rw [pow_succ, mul_comm _ (4 : ℝ), mul_assoc, ← mul_pow]; norm_num
    calc 2 ^ k * (4 * c * δ) = (4 : ℝ) ^ (k + 1) * (1 / 2) ^ k * δ * c := by rw [h4]; ring
      _ ≤ (4 : ℝ) ^ (k + 1) * M * δ * c := by gcongr
      _ = η * (c * M) := by rw [hηdef]; ring
  -- the denominators
  have hden : ∀ z : Rq q n, |mass (dgauss hσ (0 : Fin n → ℝ)) (accZ z) - M| ≤ η * M := by
    intro z
    rw [den_incl_excl F hσ z]
    have h := incl_excl_approx (k := k) (s0 := s0) (x := x) (c := 1)
      (fun S => mass (dgauss hσ (0 : Fin n → ℝ)) {f | ∀ j ∈ S, crt F (redHom q n f - z) j = 0})
      hx0.le (by linarith) zero_le_one hδ2
      (fun S hS => den_coset_approx F hσ z S (hden_smooth S hS) hδ2)
      (fun S S' hSS' => mass_mono _ fun f hf j hj => hf j (hSS' hj)) (fun S => mass_nonneg _ _)
    rw [one_mul] at h
    exact h.trans ((herr 1 zero_le_one).trans (le_of_eq (by ring)))
  -- the good `a`
  let good : (Rq q n)ˣ → Prop := fun a => ∀ S : Finset (Fin k), S.card ≤ s0 →
    dualTail σ (perpS (m := 2) F (![1, -a] : Fin 2 → (Rq q n)ˣ) S) ≤ δ
  have hqn : 0 < ((q : ℝ) ^ n)⁻¹ := by positivity
  have hgood : ∀ a : (Rq q n)ˣ, good a →
      |(ratioDist hσ p y1 y2 a).toReal - 1 / Mc| ≤ 8 * η / Mc := by
    intro a ha
    have hnum := incl_excl_approx (k := k) (s0 := s0) (x := x) (c := ((q : ℝ) ^ n)⁻¹)
      (fun S => mass (dgauss hσ (0 : Fin (2 * n) → ℝ))
        {x | redHom q n (pairEquiv n x).1 - zOf p y1
            = a * (redHom q n (pairEquiv n x).2 - zOf p y2)
          ∧ ∀ j ∈ S, crt F (redHom q n (pairEquiv n x).2 - zOf p y2) j = 0})
      hx0.le (by linarith) hqn.le hδ2
      (fun S hS => num_coset_approx F hσ a _ _ S (ha S hS) hδ2)
      (fun S S' hSS' => mass_mono _ fun f hf => ⟨hf.1, fun j hj => hf.2 j (hSS' hj)⟩)
      (fun S => mass_nonneg _ _)
    rw [← num_incl_excl F hσ (a : Rq q n)] at hnum
    have h := ratio_approx hqn hMpos hη0 hη (hnum.trans (herr _ hqn.le)) (hden (zOf p y1))
      (hden (zOf p y2))
    rw [ratioDist_toReal]
    have hc : ((q : ℝ) ^ n)⁻¹ / M = 1 / Mc := by rw [hMc]; field_simp
    rw [hc] at h
    refine h.trans (le_of_eq ?_); ring
  -- the bad `a`: at most a fraction `2^{k+8n} δ`
  have hY : ∀ S : Finset (Fin k), ((Finset.univ.filter fun a : (Rq q n)ˣ =>
      (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Sᶜ (B S)).card : ℝ)
        ≤ 2 ^ (8 * n) * δ * Mc := by
    intro S
    have h1 : ((Finset.univ.filter fun a : (Rq q n)ˣ =>
        (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Sᶜ (B S)).card : ℝ) * Mc
          ≤ (badSet F 2 Sᶜ (B S)).card := by
      rw [hMcdef]; exact_mod_cast card_pair_bad_le F Sᶜ (B S)
    have h2 : ((badSet F 2 Sᶜ (B S)).card : ℝ) ≤ 2 ^ (4 * 2 * n) *
        (q : ℝ) ^ (-(ε' / 2 * ((2 : ℕ) : ℝ) * n)) * Fintype.card (Fin 2 → (Rq q n)ˣ) :=
      lemma3_2_first F hirr (m := 2) (by norm_num) Sᶜ (ε' / 2)
    have hc2 : (Fintype.card (Fin 2 → (Rq q n)ˣ) : ℝ) = Mc * Mc := by
      rw [Fintype.card_fun, Fintype.card_fin, hMcdef]; push_cast; ring
    have hqε : (q : ℝ) ^ (-(ε' / 2 * ((2 : ℕ) : ℝ) * n)) ≤ δ := by
      rw [← hpow]
      apply Real.rpow_le_rpow_of_exponent_le hq1.le
      have : (s0 : ℝ) * n / k ≤ ε' * n := by
        rw [div_le_iff₀ hk0]; nlinarith
      push_cast; linarith
    rw [hc2] at h2
    have h3 : ((Finset.univ.filter fun a : (Rq q n)ˣ =>
        (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Sᶜ (B S)).card : ℝ) * Mc
          ≤ 2 ^ (8 * n) * δ * Mc * Mc := by
      refine h1.trans (h2.trans ?_)
      rw [show 4 * 2 * n = 8 * n by ring]
      calc (2 : ℝ) ^ (8 * n) * (q : ℝ) ^ (-(ε' / 2 * ((2 : ℕ) : ℝ) * n)) * (Mc * Mc)
          ≤ 2 ^ (8 * n) * δ * (Mc * Mc) := by gcongr
        _ = 2 ^ (8 * n) * δ * Mc * Mc := by ring
    exact le_of_mul_le_mul_right h3 hMcpos
  have hbad : ((Finset.univ.filter fun a => ¬ good a).card : ℝ) ≤ 2 ^ (k + 8 * n) * δ * Mc := by
    have hsub : (Finset.univ.filter fun a => ¬ good a) ⊆
        ((Finset.univ : Finset (Fin k)).powerset.filter (·.card ≤ s0)).biUnion fun S =>
          Finset.univ.filter fun a : (Rq q n)ˣ =>
            (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Sᶜ (B S) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, not_forall] at ha
      obtain ⟨S, hS, hnot⟩ := ha
      rw [Finset.mem_biUnion]
      refine ⟨S, by simp [hS], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hb
      exact hnot (hnum_smooth a S hS hb)
    have hT : (((Finset.univ : Finset (Fin k)).powerset.filter (·.card ≤ s0)).card : ℝ)
        ≤ 2 ^ k := by
      have := Finset.card_filter_le ((Finset.univ : Finset (Fin k)).powerset) (·.card ≤ s0)
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc ((Finset.univ.filter fun a => ¬ good a).card : ℝ)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.card ≤ s0),
            ((Finset.univ.filter fun a : (Rq q n)ˣ =>
              (![1, -a] : Fin 2 → (Rq q n)ˣ) ∈ badSet F 2 Sᶜ (B S)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.card ≤ s0),
            2 ^ (8 * n) * δ * Mc := Finset.sum_le_sum fun S _ => hY S
      _ ≤ 2 ^ k * (2 ^ (8 * n) * δ * Mc) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hT (by positivity)
      _ = 2 ^ (k + 8 * n) * δ * Mc := by rw [pow_add]; ring
  -- the statistical distance
  have hfinal : 8 * η + 2 ^ (k + 8 * n) * δ ≤ 2 ^ (10 * n) * δ := by
    rw [h8η]
    have a1 := h2pow (2 * k + 5) (9 * n) (by omega)
    have a2 := h2pow (k + 8 * n) (9 * n) (by omega)
    have a3 : (2 : ℝ) ^ (9 * n) * 2 ≤ 2 ^ (10 * n) := by
      rw [← pow_succ]; exact h2pow _ _ (by omega)
    nlinarith
  set P := ratioDist hσ p y1 y2 with hPdef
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
  have hsum : ∑ u, g u ≤ 8 * η + 2 ^ (k + 8 * n) * δ := by
    simp only [hgdef]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hgc : ((Finset.univ.filter fun a => good a).card : ℝ) ≤ Mc := by
      rw [hMcdef]; exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    have e1 : ((Finset.univ.filter fun a => good a).card : ℝ) * (8 * η / Mc) ≤ 8 * η := by
      rw [mul_div_assoc', div_le_iff₀ hMcpos]; nlinarith
    have e2 : ((Finset.univ.filter fun a => ¬ good a).card : ℝ) * (1 / Mc)
        ≤ 2 ^ (k + 8 * n) * δ := by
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
    _ ≤ ENNReal.ofReal (2 ^ (10 * n) * δ) := ENNReal.ofReal_le_ofReal (hsum.trans hfinal)

end FheSchemes.NTRU.Regularity
