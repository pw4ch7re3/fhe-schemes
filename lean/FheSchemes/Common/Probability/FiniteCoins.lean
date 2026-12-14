/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.OddCoprime
import FheSchemes.Common.Probability.StatDist

/-!
# Finite coin spaces: independent samples, conditioning, statistical distance

Glue between the `PMF` view of an experiment and counting over its (finite, uniform) coins:

* `iid_map`: `n` samples of `f(X)` are `f` applied to `n` samples of `X`;
* `iid_uniform`: `n` independent uniform samples are uniform on `α^n`;
* `prob_filter`: conditioning (`PMF.filter`, a restart loop) divides by the probability of
  the condition;
* `tv_toReal_eq`: on a finite type, `d(P, Q) = ½·∑_x |P(x) − Q(x)|`.
-/

namespace FheSchemes

open PMF Finset

variable {α β : Type*}

theorem iid_map (P : PMF α) (f : α → β) (n : ℕ) :
    iid (P.map f) n = (iid P n).map fun c i => f (c i) := by
  show iid (P.bind fun x => PMF.pure (f x)) n = _
  rw [← iid_bind_pure_comp]; rfl

theorem iid_apply (P : PMF α) : ∀ (n : ℕ) (c : Fin n → α), iid P n c = ∏ i, P (c i)
  | 0, c => by
    simp only [iid, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    rw [if_pos (funext fun i => i.elim0)]
  | n + 1, c => by
    rw [iid, PMF.bind_apply, tsum_eq_single (c 0)]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail c)]
      · rw [PMF.pure_apply, if_pos (Fin.cons_self_tail c).symm, mul_one, iid_apply P n,
          Fin.prod_univ_succ]
        rfl
      · intro r hr
        rw [PMF.pure_apply, if_neg, mul_zero]
        intro h; apply hr; rw [h]; rfl
    · intro x hx
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
      intro r
      rw [PMF.pure_apply, if_neg, mul_zero]
      intro h; apply hx; rw [h]; rfl

theorem iid_uniform [Fintype α] [Nonempty α] (n : ℕ) :
    iid (uniform α) n = uniform (Fin n → α) := by
  ext c
  rw [iid_apply, uniform_apply]
  simp only [uniform_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun]
  rw [Nat.cast_pow, ENNReal.inv_pow]

lemma prob_eq_tsum (P : PMF α) (E : Set α) :
    prob P E = (∑' a, E.indicator P a).toReal := by
  unfold prob; rw [toOuterMeasure_apply]

theorem prob_filter (P : PMF α) (s E : Set α) (h : ∃ a ∈ s, a ∈ P.support) :
    prob (P.filter s h) E = prob P (s ∩ E) / prob P s := by
  unfold prob
  rw [toOuterMeasure_apply, toOuterMeasure_apply, toOuterMeasure_apply, ← ENNReal.toReal_div]
  congr 1
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> by_cases hE : a ∈ E <;> simp [Set.indicator_apply, ha, hE, filter_apply]

lemma prob_univ (P : PMF α) : prob P Set.univ = 1 := by
  unfold prob; rw [toOuterMeasure_apply, Set.indicator_univ, P.tsum_coe]; rfl

theorem prob_compl (P : PMF α) (E : Set α) : prob P Eᶜ = 1 - prob P E := by
  have h := prob_union_le P E Eᶜ
  have h2 : prob P E + prob P Eᶜ ≤ 1 := by
    unfold prob
    rw [← ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
      ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
    rw [toOuterMeasure_apply, toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [← P.tsum_coe]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ E <;> simp [Set.indicator_apply, ha]
  rw [Set.union_compl_self, prob_univ] at h
  linarith

/-- On a finite type, statistical distance is half the `ℓ₁` distance. -/
theorem tv_toReal_eq [Fintype α] (P Q : PMF α) :
    (tv P Q).toReal = (1 / 2) * ∑ x, |(P x).toReal - (Q x).toReal| := by
  have hP : ∑ x, (P x).toReal = 1 := by
    have := P.tsum_coe; rw [tsum_fintype] at this
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top P x), this]; rfl
  have hQ : ∑ x, (Q x).toReal = 1 := by
    have := Q.tsum_coe; rw [tsum_fintype] at this
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top Q x), this]; rfl
  have hpos : ∀ x, (P x - Q x).toReal = max ((P x).toReal - (Q x).toReal) 0 := by
    intro x
    rcases le_total (P x) (Q x) with h | h
    · rw [tsub_eq_zero_of_le h, ENNReal.toReal_zero, eq_comm, max_eq_right]
      linarith [ENNReal.toReal_mono (PMF.apply_ne_top Q x) h]
    · rw [ENNReal.toReal_sub_of_le h (PMF.apply_ne_top P x), eq_comm, max_eq_left]
      linarith [ENNReal.toReal_mono (PMF.apply_ne_top P x) h]
  rw [tv, tsum_fintype, ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top P x)
    tsub_le_self)]
  simp_rw [hpos]
  have habs : ∀ x, |(P x).toReal - (Q x).toReal| = 2 * max ((P x).toReal - (Q x).toReal) 0 -
      ((P x).toReal - (Q x).toReal) := by
    intro x
    rcases le_total ((P x).toReal) ((Q x).toReal) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [habs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hP, hQ]
  ring

end FheSchemes
