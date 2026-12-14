/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.FiniteCoins

/-!
# Independent repetition with a verification step

[DGHV10, §4.1.1] ends with "Repeating the algorithm `B` for `(8/ε)·ω(log λ)` times will
therefore recover such `p`'s with overwhelming probability". Repetition only helps if the
solver can tell a correct output from a wrong one; we model a trial as a distribution on
`Option γ` (`none` = rejected) and output the first accepted result.

* `prob_bind_le_split`: a bind whose second step can fail only from a set `S` (always) or a set
  `N` (with probability `≤ δ`);
* `prob_iid_forall_le`: `L` independent samples all land in `E` with probability
  `≤ Pr[E]^L`;
* `tryRuns`, `tryRuns_err`: if one trial outputs `x` with probability `≥ s` and a wrong accepted
  value with probability `≤ f`, then `T` independent trials miss `x` with probability
  `≤ (1 − s)^T + T·f`.
-/

namespace FheSchemes

open PMF

variable {α β γ : Type*}

/-- The second step lands in `E` only from `S` (with any probability) or from `N` (with
probability `≤ δ`). -/
theorem prob_bind_le_split (P : PMF α) (K : α → PMF β) (E : Set β) (S N : Set α) {δ : ℝ}
    (hδ : 0 ≤ δ) (h0 : ∀ a, a ∉ S → a ∉ N → prob (K a) E = 0)
    (hN : ∀ a ∈ N, prob (K a) E ≤ δ) :
    prob (P.bind K) E ≤ prob P S + prob P N * δ := by
  have hpt : ∀ a, P a * (K a).toOuterMeasure E ≤
      S.indicator P a + N.indicator P a * ENNReal.ofReal δ := by
    intro a
    by_cases hS : a ∈ S
    · rw [Set.indicator_of_mem hS]
      exact (mul_le_of_le_one_right' (toOuterMeasure_le_one _ _)).trans le_self_add
    · rw [Set.indicator_of_notMem hS, zero_add]
      by_cases hn : a ∈ N
      · rw [Set.indicator_of_mem hn]
        gcongr
        exact (ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hN a hn))
      · have : (K a).toOuterMeasure E = 0 := by
          have h := h0 a hS hn
          unfold prob at h
          exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (toOuterMeasure_ne_top _ _)
        rw [this, mul_zero]; positivity
  have hsum : (P.bind K).toOuterMeasure E ≤
      P.toOuterMeasure S + P.toOuterMeasure N * ENNReal.ofReal δ := by
    rw [toOuterMeasure_bind_apply, toOuterMeasure_apply, toOuterMeasure_apply]
    calc ∑' a, P a * (K a).toOuterMeasure E
        ≤ ∑' a, (S.indicator P a + N.indicator P a * ENNReal.ofReal δ) :=
          ENNReal.tsum_le_tsum hpt
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  unfold prob
  rw [← ENNReal.toReal_ofReal hδ, ← ENNReal.toReal_mul, ← ENNReal.toReal_add
    (toOuterMeasure_ne_top P S) (ENNReal.mul_ne_top (toOuterMeasure_ne_top P N)
      ENNReal.ofReal_ne_top)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top P S,
    ENNReal.mul_ne_top (toOuterMeasure_ne_top P N) ENNReal.ofReal_ne_top⟩) hsum

/-- **Lower bound through the first step**: if every first-step outcome in `A` leads to `E`
with probability `≥ c`, the whole experiment lands in `E` with probability `≥ Pr[A]·c`. -/
theorem prob_bind_ge_mul (P : PMF α) (K : α → PMF β) (E : Set β) (A : Set α) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ A, a ∈ P.support → c ≤ prob (K a) E) :
    prob P A * c ≤ prob (P.bind K) E := by
  have hpt : ∀ a, A.indicator P a * ENNReal.ofReal c ≤ P a * (K a).toOuterMeasure E := by
    intro a
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
      by_cases hs : a ∈ P.support
      · gcongr
        exact (ENNReal.ofReal_le_ofReal (h a ha hs)).trans
          (ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)).le
      · rw [(PMF.apply_eq_zero_iff P a).mpr hs, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem ha, zero_mul]; exact zero_le'
  have hsum : P.toOuterMeasure A * ENNReal.ofReal c ≤ (P.bind K).toOuterMeasure E := by
    rw [toOuterMeasure_bind_apply, toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum hpt
  unfold prob
  rw [← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hsum

/-- The success probability of a two-step experiment is the average of the second step's. -/
theorem probTrue_bind (P : PMF α) (K : α → PMF Bool) :
    probTrue (P.bind K) = ∑' a, (P a).toReal * probTrue (K a) := by
  unfold probTrue
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

/-- `L` independent samples all land in `E` with probability at most `Pr[E]^L`. -/
theorem prob_iid_forall_le (P : PMF α) (E : Set α) :
    ∀ L : ℕ, prob (iid P L) {ys | ∀ j, ys j ∈ E} ≤ prob P E ^ L := by
  intro L
  induction L with
  | zero => simpa using prob_le_one (iid P 0) {ys | ∀ j, ys j ∈ E}
  | succ L ih =>
    have hK : ∀ a, (iid P L).bind (fun xs : Fin L → α =>
        PMF.pure (Fin.cons a xs : Fin (L + 1) → α)) =
        (iid P L).map (fun xs : Fin L → α => (Fin.cons a xs : Fin (L + 1) → α)) :=
      fun a => rfl
    rw [iid]
    refine (prob_bind_le_split P _ _ ∅ E (pow_nonneg (prob_nonneg P E) L) ?_ ?_).trans ?_
    · intro a _ ha
      rw [hK, prob_map]
      have : (fun xs : Fin L → α => (Fin.cons a xs : Fin (L + 1) → α)) ⁻¹'
          {ys | ∀ j, ys j ∈ E} = ∅ := by
        ext xs
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨0, by simpa using ha⟩
      rw [this]; simp [prob]
    · intro a _
      rw [hK, prob_map]
      refine (prob_mono _ ?_).trans ih
      intro xs hxs j
      simpa using hxs j.succ
    · simp [prob, pow_succ, mul_comm]

/-- **Algorithm** (independent repetition): run the trials in order and output the first
accepted result (`none` if all are rejected). -/
noncomputable def tryRuns (run : β → PMF (Option γ)) : (T : ℕ) → (Fin T → β) → PMF (Option γ)
  | 0, _ => PMF.pure none
  | T + 1, bs => (run (bs 0)).bind fun o => o.elim (tryRuns run T (Fin.tail bs)) fun x =>
      PMF.pure (some x)

lemma tryRuns_succ (run : β → PMF (Option γ)) (T : ℕ) (b : β) (bs : Fin T → β) :
    tryRuns run (T + 1) (Fin.cons b bs) =
      (run b).bind fun o => o.elim (tryRuns run T bs) fun x => PMF.pure (some x) := by
  simp only [tryRuns, Fin.cons_zero, Fin.tail_cons]

/-- **Repetition** ([DGHV10, §4.1.1]): if one trial (on input `b ← D`) outputs `x` with
probability `≥ s` and a wrong accepted value with probability `≤ f`, then `T` independent trials
miss `x` with probability at most `(1 − s)^T + T·f`. -/
theorem tryRuns_err (D : PMF β) (run : β → PMF (Option γ)) (x : γ) {s f : ℝ}
    (hs : s ≤ prob (D.bind run) {some x})
    (hf : prob (D.bind run) {o | o ≠ some x ∧ o ≠ none} ≤ f) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ T : ℕ, prob ((iid D T).bind (tryRuns run T)) {o | o ≠ some x} ≤ (1 - s) ^ T + T * f := by
  have hf0 : 0 ≤ f := (prob_nonneg _ _).trans hf
  intro T
  induction T with
  | zero =>
    simpa using prob_le_one ((iid D 0).bind (tryRuns run 0)) {o | o ≠ some x}
  | succ T ih =>
    have e : (iid D (T + 1)).bind (tryRuns run (T + 1)) =
        (D.bind run).bind fun o => o.elim ((iid D T).bind (tryRuns run T))
          fun y => PMF.pure (some y) := by
      rw [iid, PMF.bind_bind, PMF.bind_bind]
      congr 1; funext b
      simp only [PMF.bind_bind, PMF.pure_bind, tryRuns_succ]
      rw [PMF.bind_comm]
      congr 1; funext o
      cases o with
      | none => rfl
      | some y => simp [PMF.bind_const]
    rw [e]
    have hN : prob (D.bind run) {none} ≤ 1 - s := by
      have := prob_mono (D.bind run) (show ({none} : Set (Option γ)) ⊆ {some x}ᶜ by simp)
      rw [prob_compl] at this
      linarith
    have hδ : 0 ≤ (1 - s) ^ T + T * f := by
      have : 0 ≤ 1 - s := by linarith
      positivity
    refine (prob_bind_le_split _ _ _ {o | o ≠ some x ∧ o ≠ none} {none} hδ ?_ ?_).trans ?_
    · intro a ha hn
      simp only [Set.mem_setOf_eq, not_and, not_not, Set.mem_singleton_iff] at ha hn
      cases a with
      | none => exact absurd rfl hn
      | some y =>
        have : y = x := by
          by_contra h; exact absurd (ha (by simpa using h)) (by simp)
        subst this
        exact prob_pure_of_not_mem (by simp)
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact ih
    · have h1 : prob (D.bind run) {none} * ((1 - s) ^ T + T * f) ≤
          (1 - s) * ((1 - s) ^ T + T * f) := mul_le_mul_of_nonneg_right hN hδ
      have hs' : 0 ≤ 1 - s := by linarith
      have h2 : (1 - s) * (T * f) ≤ T * f := by
        have : 0 ≤ (T : ℝ) * f := by positivity
        nlinarith
      push_cast
      nlinarith [pow_succ (1 - s) T]

end FheSchemes
