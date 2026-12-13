/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.StatDist

/-!
# Inclusion–exclusion for probabilities

[SS11, proof of Theorem 3.2, Eqs. (1), (2)]: "Using the inclusion-exclusion principle, we obtain
`D(z + a^⊥×) = Σ_S (−1)^{|S|} D(z + a^⊥(I_S))`". In general form (`mass_forall_not`):
`Pr[∀ j, ¬B_j] = Σ_{S ⊆ ι} (−1)^{|S|} Pr[∀ j ∈ S, B_j]`, from
`∏_j (1 − 1_{B_j}) = Σ_S (−1)^{|S|} ∏_{j∈S} 1_{B_j}` (`Finset.prod_add`).

`mass P s = Pr_P[s] ∈ ℝ` and the bound `|P(x) − Q(x)| ≤ ε` for `Δ(P, Q) ≤ ε`
(`abs_sub_le_of_tv_le`) are also recorded here.
-/

namespace FheSchemes

open PMF

variable {α : Type*}

/-- **Definition.** `Pr_P[s]` as a real number. -/
noncomputable def mass (P : PMF α) (s : Set α) : ℝ := (P.toOuterMeasure s).toReal

lemma mass_nonneg (P : PMF α) (s : Set α) : 0 ≤ mass P s := ENNReal.toReal_nonneg

lemma toOuterMeasure_ne_top (P : PMF α) (s : Set α) : P.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← (PMF.toOuterMeasure_apply_eq_one_iff P Set.univ).mpr (Set.subset_univ _)]
    exact (P.toOuterMeasure).mono (Set.subset_univ _))

lemma mass_le_one (P : PMF α) (s : Set α) : mass P s ≤ 1 := by
  have h : P.toOuterMeasure s ≤ 1 := by
    rw [← (PMF.toOuterMeasure_apply_eq_one_iff P Set.univ).mpr (Set.subset_univ _)]
    exact (P.toOuterMeasure).mono (Set.subset_univ _)
  unfold mass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

lemma mass_mono (P : PMF α) {s t : Set α} (h : s ⊆ t) : mass P s ≤ mass P t :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top P t) ((P.toOuterMeasure).mono h)

lemma summable_toReal (P : PMF α) : Summable fun x => (P x).toReal :=
  ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)

open Classical in
lemma mass_eq_tsum (P : PMF α) (s : Set α) :
    mass P s = ∑' x, (P x).toReal * (if x ∈ s then 1 else 0) := by
  rw [mass, PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  · intro x
    exact ne_top_of_le_ne_top (PMF.apply_ne_top P x) (Set.indicator_le_self _ _ _)

/-- `Π_j (1 − 1_{B_j}) = Σ_S (−1)^{|S|} Π_{j∈S} 1_{B_j}`, as indicators. -/
lemma indicator_forall_not {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Prop)
    [DecidablePred B] :
    (if ∀ j, ¬ B j then (1 : ℝ) else 0)
      = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (-1) ^ S.card * (if ∀ j ∈ S, B j then (1 : ℝ) else 0) := by
  have h1 : (if ∀ j, ¬ B j then (1 : ℝ) else 0)
      = ∏ j, ((-(if B j then (1 : ℝ) else 0)) + 1) := by
    by_cases h : ∀ j, ¬ B j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact (Finset.prod_eq_one fun j _ => by simp [h j]).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 1
  split_ifs <;> rfl

/-- Same, restricted to an event `C`. -/
lemma indicator_and_forall_not {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Prop) [Decidable C]
    (B : ι → Prop) [DecidablePred B] :
    (if C ∧ ∀ j, ¬ B j then (1 : ℝ) else 0)
      = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (-1) ^ S.card * (if C ∧ ∀ j ∈ S, B j then (1 : ℝ) else 0) := by
  by_cases hC : C
  · simp only [hC, true_and]; exact indicator_forall_not B
  · simp [hC]

open Classical in
/-- **Lemma** (inclusion–exclusion). `Pr[C ∧ ∀ j, ¬B_j] = Σ_S (−1)^{|S|} Pr[C ∧ ∀ j ∈ S, B_j]`. -/
theorem mass_and_forall_not {ι : Type*} [Fintype ι] (P : PMF α) (C : α → Prop)
    (B : ι → α → Prop) :
    mass P {x | C x ∧ ∀ j, ¬ B j x}
      = ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (-1) ^ S.card * mass P {x | C x ∧ ∀ j ∈ S, B j x} := by
  rw [mass_eq_tsum]
  have hs : ∀ S ∈ (Finset.univ : Finset ι).powerset, Summable fun x =>
      (-1 : ℝ) ^ S.card * ((P x).toReal *
        (if x ∈ {x | C x ∧ ∀ j ∈ S, B j x} then 1 else 0)) := by
    intro S _
    refine Summable.of_norm_bounded (summable_toReal P) fun x => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    split_ifs <;> simp
  calc _ = ∑' x, ∑ S ∈ (Finset.univ : Finset ι).powerset,
          (-1 : ℝ) ^ S.card * ((P x).toReal *
            (if x ∈ {x | C x ∧ ∀ j ∈ S, B j x} then 1 else 0)) := by
        refine tsum_congr fun x => ?_
        have h := congrArg (fun r => (P x).toReal * r)
          (indicator_and_forall_not (C x) (fun j => B j x))
        simp only [Finset.mul_sum] at h
        convert h using 1
        · simp only [Set.mem_ofPred_eq]; congr 1; split_ifs <;> rfl
        · refine Finset.sum_congr rfl fun S _ => ?_
          simp only [Set.mem_ofPred_eq]
          rw [mul_left_comm]
    _ = ∑ S ∈ (Finset.univ : Finset ι).powerset, ∑' x,
          (-1 : ℝ) ^ S.card * ((P x).toReal *
            (if x ∈ {x | C x ∧ ∀ j ∈ S, B j x} then 1 else 0)) :=
        Summable.tsum_finsetSum hs
    _ = _ := Finset.sum_congr rfl fun S _ => by
        rw [tsum_mul_left, mass_eq_tsum]
        congr 1; refine tsum_congr fun x => ?_
        congr 1; split_ifs <;> rfl

open Classical in
/-- **Lemma** (inclusion–exclusion). `Pr[∀ j, ¬B_j] = Σ_S (−1)^{|S|} Pr[∀ j ∈ S, B_j]`. -/
theorem mass_forall_not {ι : Type*} [Fintype ι] (P : PMF α) (B : ι → α → Prop) :
    mass P {x | ∀ j, ¬ B j x}
      = ∑ S ∈ (Finset.univ : Finset ι).powerset, (-1) ^ S.card * mass P {x | ∀ j ∈ S, B j x} := by
  have h := mass_and_forall_not P (fun _ => True) B
  simp only [true_and] at h
  exact h

/-- **Lemma.** If `Δ(P, Q) ≤ ε` then `|P(x) − Q(x)| ≤ ε`. -/
theorem abs_sub_le_of_tv_le (P Q : PMF α) {ε : ℝ} (hε : 0 ≤ ε) (h : tv P Q ≤ ENNReal.ofReal ε)
    (x : α) : |(P x).toReal - (Q x).toReal| ≤ ε := by
  have h1 : P x ≤ Q x + tv P Q :=
    le_trans le_add_tsub (add_le_add le_rfl (le_tsum (fun y => P y - Q y) x))
  have h2 : Q x ≤ P x + tv P Q := by
    rw [tv_comm]
    exact le_trans le_add_tsub (add_le_add le_rfl (le_tsum (fun y => Q y - P y) x))
  have hP := PMF.apply_ne_top P x
  have hQ := PMF.apply_ne_top Q x
  have h1' := ENNReal.toReal_mono (by finiteness) (h1.trans (add_le_add le_rfl h))
  have h2' := ENNReal.toReal_mono (by finiteness) (h2.trans (add_le_add le_rfl h))
  rw [ENNReal.toReal_add hQ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h1'
  rw [ENNReal.toReal_add hP ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h2'
  rw [abs_le]; constructor <;> linarith

end FheSchemes
