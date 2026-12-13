/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Security.Theorem3

/-!
# KeyGen rarely restarts on uniform coins ([CS15, §3.1, proof of Theorem 3])

The paper says "with probability exponentially close to 1, there exists `i` such that `x_i` is
not the largest, and `⌊x_i/p⌉` is odd". On uniform coins in `[0, X)` we prove

  `Pr[KeyGen ok] ≥ 1 − (τ+1)·((X + P)/(2X))^τ`   when `1 ≤ p ≤ P` on the support of `D`,

so the denominator of `theorem_3` is close to `1` once `P ≪ X`.

* `two_mul_card_even_le`: at most `(X + p)/2` integers `x ∈ [0, X)` have even `⌊x/p⌉`, because
  `x ↦ x + p` flips the parity of `⌊x/p⌉` (`round_add_one`).
* `card_not_ok_le`: if KeyGen restarts, every coin but the largest has even `⌊x/p⌉`.
-/

namespace FheSchemes.CS15

open PMF Finset
open scoped Classical

variable {τ : ℕ} [NeZero τ]

/-- The number of `x ∈ [0, X)` with even `⌊x/p⌉`. -/
noncomputable def evenCount (p X : ℕ) : ℕ :=
  ((range X).filter fun x : ℕ => Even (round ((x : ℚ) / p))).card

lemma round_add_p {p : ℕ} (hp : 1 ≤ p) (x : ℕ) :
    round (((x + p : ℕ) : ℚ) / p) = round ((x : ℚ) / p) + 1 := by
  have : (((x + p : ℕ) : ℚ) / p) = (x : ℚ) / p + 1 := by
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    push_cast; field_simp
  rw [this, round_add_one]

/-- **At most `(X + p)/2` coins have even `⌊x/p⌉`.** -/
theorem two_mul_evenCount_le {p : ℕ} (hp : 1 ≤ p) (X : ℕ) : 2 * evenCount p X ≤ X + p := by
  set E := (range X).filter fun x : ℕ => Even (round ((x : ℚ) / p))
  set O := (range X).filter fun x : ℕ => ¬ Even (round ((x : ℚ) / p))
  have hEO : E.card + O.card = X := by
    rw [card_filter_add_card_filter_not, card_range]
  -- the even coins below `X − p` map into the odd ones
  have h1 : (E.filter fun x => x + p < X).card ≤ O.card := by
    refine card_le_card_of_injOn (fun x => x + p) ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_range, E] at hx
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range, O]
      refine ⟨hx.2, ?_⟩
      rw [round_add_p hp, Int.even_add_one]
      exact not_not.mpr hx.1.2
    · intro a _ b _ h; simpa using h
  have h2 : (E.filter fun x => ¬ x + p < X).card ≤ p := by
    calc (E.filter fun x => ¬ x + p < X).card ≤ (Ico (X - p) X).card := by
          refine card_le_card fun x hx => ?_
          simp only [mem_filter, mem_range, E] at hx
          simp only [mem_Ico]; omega
      _ ≤ p := by simp; omega
  have h3 := card_filter_add_card_filter_not (s := E) (fun x => x + p < X)
  unfold evenCount
  change 2 * E.card ≤ X + p
  omega

/-- If KeyGen restarts, every coin but the largest has even `⌊x/p⌉`. -/
lemma not_ok_imp (p : ℕ) (xs : Fin (τ + 1) → ℤ) (h : keyGen p xs = none) :
    ∀ i, Even (round ((xs ((topIdx xs).succAbove i) : ℚ) / p)) := by
  intro i
  unfold keyGen keyOf at h
  split_ifs at h with h'
  simp only [not_exists] at h'
  exact Int.not_odd_iff_even.mp (h' i)

/-- **Restart count**: at most `(τ+1)·X·evenCount^τ` coin vectors make KeyGen restart. -/
theorem card_not_ok_le (p X : ℕ) :
    ((univ.filter fun us : Fin (τ + 1) → Fin X => keyGen p (coinsZ us) = none).card : ℝ)
      ≤ (τ + 1) * X * (evenCount p X : ℝ) ^ τ := by
  set e : Fin X → ℝ := fun x => if Even (round (((x : ℕ) : ℚ) / p)) then 1 else 0
  have hsub : (univ.filter fun us : Fin (τ + 1) → Fin X => keyGen p (coinsZ us) = none)
      ⊆ univ.biUnion fun a : Fin (τ + 1) => univ.filter fun us : Fin (τ + 1) → Fin X =>
          ∀ i, Even (round (((us (a.succAbove i) : ℕ) : ℚ) / p)) := by
    intro us hus
    simp only [mem_filter, mem_univ, true_and] at hus
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    refine ⟨topIdx (coinsZ us), fun i => ?_⟩
    have := not_ok_imp p (coinsZ us) hus i
    simpa only [coinsZ, Int.cast_natCast] using this
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  push_cast
  have hcard : ∀ a : Fin (τ + 1), ((univ.filter fun us : Fin (τ + 1) → Fin X =>
      ∀ i, Even (round (((us (a.succAbove i) : ℕ) : ℚ) / p))).card : ℝ)
      = X * (evenCount p X : ℝ) ^ τ := by
    intro a
    rw [card_filter]; push_cast
    rw [← (Fin.insertNthEquiv (fun _ => Fin X) a).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    have : ∀ w : Fin τ → Fin X, (if ∀ i, Even (round (((w i : ℕ) : ℚ) / p)) then (1 : ℝ) else 0)
        = ∏ i, e (w i) := by
      intro w
      by_cases h : ∀ i, Even (round (((w i : ℕ) : ℚ) / p))
      · rw [ite_eq_left h]; symm; refine prod_eq_one fun i _ => ?_
        simp only [e]; simp [h i]
      · rw [ite_eq_right h]; simp only [not_forall] at h; obtain ⟨i, hi⟩ := h; symm
        refine prod_eq_zero (mem_univ i) ?_
        simp only [e]; simp [hi]
    simp_rw [this]
    have hs : ∑ w : Fin τ → Fin X, ∏ i, e (w i) = (∑ x : Fin X, e x) ^ τ := by
      rw [sum_pow' univ e τ, Fintype.piFinset_univ]
    have he : ∑ x : Fin X, e x = evenCount p X := by
      unfold evenCount
      rw [card_filter, ← Fin.sum_univ_eq_sum_range]; push_cast; rfl
    rw [hs, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hcard]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
  exact le_of_eq (by ring)

/-- **Lower bound on `Pr[KeyGen ok]`** for uniform coins and `1 ≤ p ≤ P` on the support of `D`. -/
theorem okHyb_ge (D : PMF ℕ) (X P : ℕ) [NeZero X] (hD : ∀ p ∈ D.support, 1 ≤ p ∧ p ≤ P) :
    1 - (τ + 1) * (((X : ℝ) + P) / (2 * X)) ^ τ ≤ okHyb τ D X := by
  set L : ℝ := 1 - (τ + 1) * (((X : ℝ) + P) / (2 * X)) ^ τ
  rcases lt_or_ge L 0 with hL | hL
  · exact hL.le.trans ENNReal.toReal_nonneg
  have hX : (0 : ℝ) < X := by exact_mod_cast NeZero.pos X
  have hXp : (0 : ℝ) < (X : ℝ) ^ (τ + 1) := by positivity
  -- per `p`
  have hp : ∀ p ∈ D.support, L ≤
      ((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ) / X ^ (τ + 1) := by
    intro p hpD
    obtain ⟨hp1, hpP⟩ := hD p hpD
    have hev : (evenCount p X : ℝ) ≤ ((X : ℝ) + P) / 2 := by
      have := two_mul_evenCount_le hp1 X
      have : (2 * evenCount p X : ℝ) ≤ X + P := by exact_mod_cast this.trans (by omega)
      linarith
    have hc := card_not_ok_le (τ := τ) p X
    have hsplit : ((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ)
        + ((univ.filter fun us : Fin (τ + 1) → Fin X => keyGen p (coinsZ us) = none).card : ℝ)
        = X ^ (τ + 1) := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (τ + 1) → Fin X)))
        (fun us => KeyOk (p, coinsZ us))
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      have e : (univ.filter fun us : Fin (τ + 1) → Fin X => ¬ KeyOk (p, coinsZ us))
          = univ.filter fun us => keyGen p (coinsZ us) = none := by
        ext us; simp [KeyOk, Option.isSome_iff_ne_none]
      rw [e] at this; exact_mod_cast this
    rw [le_div_iff₀ hXp]
    have hpow : (evenCount p X : ℝ) ^ τ ≤ (((X : ℝ) + P) / 2) ^ τ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hev τ
    have : (τ + 1) * X * (evenCount p X : ℝ) ^ τ ≤ (τ + 1) * (((X : ℝ) + P) / (2 * X)) ^ τ * X ^ (τ + 1) := by
      rw [div_mul_eq_div_div_swap, div_pow, pow_succ]
      have hXt : (0 : ℝ) < X ^ τ := by positivity
      calc (τ + 1) * X * (evenCount p X : ℝ) ^ τ ≤ (τ + 1) * X * (((X : ℝ) + P) / 2) ^ τ := by gcongr
        _ = _ := by
          rw [div_pow, div_pow]; field_simp
    nlinarith
  -- average over `p`
  unfold okHyb hybCoins
  have hT : ∑' c, {c | KeyOk c}.indicator (D.bind fun p =>
        (uniform (Fin (τ + 1) → Fin X)).map fun us => (p, coinsZ us)) c
      = ∑' p, D p * ENNReal.ofReal
          (((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ) / X ^ (τ + 1)) := by
    have := tsum_indicator_bind_mul D (fun p => (uniform (Fin (τ + 1) → Fin X)).map fun us => (p, coinsZ us))
      {c | KeyOk c} (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    congr 1; funext p; congr 1
    have := tsum_indicator_map_mul (uniform (Fin (τ + 1) → Fin X)) (fun us => (p, coinsZ us))
      {c | KeyOk c} (fun _ => 1)
    simp only [mul_one] at this
    rw [this, tsum_fintype]
    simp only [uniform_apply, Fintype.card_fun, Fintype.card_fin]
    rw [card_filter, Nat.cast_sum, sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine sum_congr rfl fun us _ => ?_
    rw [ENNReal.ofReal_div_of_pos hXp, ENNReal.div_eq_inv_mul, ← Nat.cast_pow, ENNReal.ofReal_natCast]
    congr 1
    by_cases h : KeyOk (p, coinsZ us) <;> simp [Set.indicator, h]
  rw [hT]
  have : ENNReal.ofReal L ≤ ∑' p, D p * ENNReal.ofReal
      (((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ) / X ^ (τ + 1)) := by
    calc ENNReal.ofReal L = ∑' p, D p * ENNReal.ofReal L := by rw [ENNReal.tsum_mul_right]; simp
      _ ≤ _ := tsum_le_tsum fun p => by
          by_cases hpD : p ∈ D.support
          · gcongr; exact hp p hpD
          · rw [PMF.mem_support_iff, not_not] at hpD; simp [hpD]
  have hfin : ∑' p, D p * ENNReal.ofReal
      (((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ) / X ^ (τ + 1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc _ ≤ ∑' p, D p * 1 := tsum_le_tsum fun p => by
            gcongr; rw [ENNReal.ofReal_le_one, div_le_one hXp]
            calc ((univ.filter fun us : Fin (τ + 1) → Fin X => KeyOk (p, coinsZ us)).card : ℝ)
                ≤ (univ : Finset (Fin (τ + 1) → Fin X)).card := by exact_mod_cast card_filter_le _ _
              _ = X ^ (τ + 1) := by simp
      _ = 1 := by simp
  have := ENNReal.toReal_mono hfin this
  rwa [ENNReal.toReal_ofReal hL] at this

/-- **Theorem 3 with an explicit denominator**: if `1 ≤ p ≤ P` on the support of `D` and
`L = 1 − (τ+1)((X+P)/(2X))^τ > 0`, then
`Adv^{IND-CPA}(A) ≤ relAdv(B_0) + relAdv(B_1) + 4·((τ+1)τ/X + ½√(X/2^τ)) / L`. -/
theorem theorem_3_explicit {σ : Type*} (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ)
    (D : PMF ℕ) (X P : ℕ) [NeZero X] (φ : PMF ℤ) (hD : ∀ p ∈ D.support, 1 ≤ p ∧ p ≤ P)
    (hL : 0 < 1 - (τ + 1) * (((X : ℝ) + P) / (2 * X)) ^ τ)
    (hR : ∃ c ∈ {c | KeyOk c}, c ∈ (realCoins τ D X φ).support)
    (hH : ∃ c ∈ {c | KeyOk c}, c ∈ (hybCoins τ D X).support) :
    cpaAdv (ahe (realCoins τ D X φ) hR) A
      ≤ relAdv D X φ hR hH (cont A false) + relAdv D X φ hR hH (cont A true)
        + 4 * ((τ + 1) * τ / X + √(X / 2 ^ τ) / 2) / (1 - (τ + 1) * (((X : ℝ) + P) / (2 * X)) ^ τ) := by
  refine (theorem_3 A D X φ hR hH).trans ?_
  gcongr
  exact okHyb_ge D X P hD

end FheSchemes.CS15
