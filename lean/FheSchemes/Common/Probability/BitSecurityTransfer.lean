/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.AdaptiveTranscript
import FheSchemes.Common.Probability.Pinsker

/-!
# Transfer of bit security between close distributions ([MW17, Lemma 3.3]; [MW18, Lemma 4])

[MW17, Definition 1]: an adversary `A` against a scheme `S^P` with oracle access to an ensemble
`(P_θ)_θ` succeeds with probability `ε_A^P` and costs `t_A/ε_A^P`, where `t_A` bounds its running
time and its number of oracle calls. [MW17, Lemma 3.3] ([MW18, Lemma 4], [LMSS22, Theorem 1]):
if `t_A/ε_A^P ≥ 2^κ` and `δ(P_θ, Q_θ) ≤ 2^{−κ/2}` for a `2^{−κ/2}`-efficient measure `δ`, then
`t_A/ε_A^Q ≥ 2^{κ−3}`.

We prove it for `δ = √(D/2)`, the instance used by [LMSS22, Theorem 1] (`max_θ D(P_θ‖Q_θ) ≤
2^{1−κ}`), on the oracle-transcript model of `Common/Probability/AdaptiveTranscript`: the run of
`A` is a strategy of at most `t` queries and its success is an event `W` of the transcript.
We write `s = 2^{−κ}`.

* `iid`, `prob_none`: the `n`-fold independent repetition of the game ([MW17, proof of Lemma 3.3])
  and `Pr[A wins none of n copies] = (1 − ε)^n`;
* `sub_le_tvDist`: `Pr_Q[E] − Pr_P[E] ≤ Δ(P, Q)` (probability preservation);
* `succ_transfer`: if `D(trP‖trQ) ≤ 2ts` and `ε^P ≤ ts`, then `ε^Q ≤ 8ts`;
* `succ_transfer_oracle`: the same for an adaptive `t`-query adversary with `D(P_θ‖Q_θ) ≤ 2s`.

**On the proof.** [MW17] repeats the game `n = 1/ε^Q` times, which need not be an integer. We take
`n = 1` when `ε^Q ≥ 1/2` and `n = ⌈1/ε^Q⌉` otherwise, using `(1 − ε)^n ≤ e^{−nε} ≤ e^{−1}`; the
numeric margin is then `1 − e^{−1} − √(3/16) > 3/16`, so the constant `2³` of [MW17] is kept.
-/

namespace FheSchemes.FiniteDist

open Finset Real

/-- **Lemma** (probability preservation of `Δ`). -/
theorem sub_le_tvDist {Y : Type*} [Fintype Y] {P Q : Y → ℝ} (hP : IsDist P) (hQ : IsDist Q)
    (E : Finset Y) : ∑ y ∈ E, Q y - ∑ y ∈ E, P y ≤ tvDist P Q := by
  classical
  have hc : ∀ F : Y → ℝ, ∑ y ∈ Eᶜ, F y = ∑ y, F y - ∑ y ∈ E, F y := fun F => by
    rw [eq_sub_iff_add_eq, add_comm, sum_add_sum_compl]
  have h1 : ∑ y ∈ E, (Q y - P y) ≤ ∑ y ∈ E, |P y - Q y| :=
    sum_le_sum fun y _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : ∑ y ∈ Eᶜ, (P y - Q y) ≤ ∑ y ∈ Eᶜ, |P y - Q y| :=
    sum_le_sum fun y _ => le_abs_self _
  have h3 : ∑ y, |P y - Q y| = ∑ y ∈ E, |P y - Q y| + ∑ y ∈ Eᶜ, |P y - Q y| :=
    (sum_add_sum_compl E _).symm
  rw [sum_sub_distrib] at h1
  rw [sum_sub_distrib, hc, hc, hP.2, hQ.2] at h2
  rw [tvDist, h3]
  linarith

namespace Adv

variable {X : Type*}

/-- **Definition** (`n` independent samples, as an `n`-query strategy with a single query). -/
def iid : (n : ℕ) → Adv Unit X n
  | 0 => done
  | n + 1 => step (fun _ => 1) (fun _ => iid n)

variable [Fintype X] [DecidableEq X]

lemma valid_iid : ∀ n, (iid (X := X) n).Valid
  | 0 => trivial
  | n + 1 => ⟨⟨fun _ => zero_le_one, by simp⟩, fun _ => valid_iid n⟩

/-- `Pr[no sample lies in W] = (Pr[x ∉ W])^n`. -/
theorem prob_none (P : X → ℝ) (W : Finset X) [DecidablePred (· ∈ W)] :
    ∀ n, ∑ τ : Fin n → Unit × X,
      (if ∀ i, (τ i).2 ∉ W then trProb (iid n) (fun _ => P) τ else 0) =
        (∑ x ∈ Wᶜ, P x) ^ n
  | 0 => by simp [trProb, iid]
  | n + 1 => by
    rw [sum_fin_succ, pow_succ, Fintype.sum_prod_type]
    simp only [Fintype.univ_punit, sum_singleton]
    have : ∀ x : X, ∑ s : Fin n → Unit × X,
        (if ∀ i, ((Fin.cons ((), x) s : Fin (n + 1) → Unit × X) i).2 ∉ W then
          trProb (iid (n + 1)) (fun _ => P) (Fin.cons ((), x) s) else 0) =
        (if x ∉ W then P x else 0) * ∑ s : Fin n → Unit × X,
          (if ∀ i, (s i).2 ∉ W then trProb (iid n) (fun _ => P) s else 0) := by
      intro x
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [iid, trProb_cons, one_mul, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases hx : x ∈ W <;> by_cases hs : ∀ i, (s i).2 ∉ W <;> simp [hx, hs]
    simp only [this, prob_none P W n, ← sum_mul]
    rw [show (∑ x, if x ∉ W then P x else 0) = ∑ x ∈ Wᶜ, P x by rw [← sum_filter]; congr 1; ext x; simp]
    ring

end Adv

/-- `(1 − ε)^n ≤ e^{−1}` when `nε ≥ 1`. -/
lemma one_sub_pow_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n * ε) :
    (1 - ε) ^ n ≤ exp (-1) := by
  have hb : 1 - ε ≤ exp (-ε) := by linarith [add_one_le_exp (-ε)]
  calc (1 - ε) ^ n ≤ exp (-ε) ^ n := pow_le_pow_left₀ (by linarith) hb n
    _ = exp (-(n * ε)) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-1) := exp_le_exp.2 (by linarith)

/-- **Theorem** ([MW17, Lemma 3.3] for `δ = √(D/2)`, on one transcript distribution): with
`s = 2^{−κ}`, if `D(P‖Q) ≤ 2ts` (at most `t` queries, each with `D ≤ 2s`) and the success
probability under `P` satisfies `ε^P ≤ ts`, then `ε^Q ≤ 8ts = t·2^{−(κ−3)}`. -/
theorem succ_transfer {Y : Type*} [Fintype Y] [DecidableEq Y] {P Q : Y → ℝ} (hP : IsDist P) (hQ : IsDist Q)
    (hPQ : AbsCont P Q) (W : Finset Y) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hD : klDiv P Q ≤ 2 * t * s) (hsucc : ∑ y ∈ W, P y ≤ t * s) :
    ∑ y ∈ W, Q y ≤ 8 * (t * s) := by
  classical
  set ε := ∑ y ∈ W, Q y
  set εP := ∑ y ∈ W, P y
  have hε0 : 0 ≤ ε := sum_nonneg fun y _ => hQ.1 y
  have hε1 : ε ≤ 1 := by
    rw [← hQ.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hQ.1 y
  have hεP0 : 0 ≤ εP := sum_nonneg fun y _ => hP.1 y
  by_contra hcon
  push_neg at hcon
  have hεpos : 0 < ε := by nlinarith [mul_nonneg ht hs]
  have hts : t * s ≥ 0 := mul_nonneg ht hs
  rcases le_or_gt (1 / 2) ε with hbig | hsmall
  · -- one copy
    have hpin := tvDist_sq_le_klDiv_half hP hQ hPQ
    have hpres := sub_le_tvDist hP hQ W
    have htv0 : 0 ≤ tvDist P Q := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
    -- `Δ² ≤ ts < ε/8`, so `Δ < 7ε/8` (as `ε ≥ 1/2`) and `εP ≥ ε − Δ > ε/8 > ts`.
    have hΔ : tvDist P Q ^ 2 < ε / 8 := by linarith
    have h7 : (ε / 8) < (7 * ε / 8) ^ 2 := by nlinarith
    have hΔ' : tvDist P Q < 7 * ε / 8 := by nlinarith
    linarith
  · -- `n = ⌈1/ε⌉` copies
    set n := ⌈1 / ε⌉₊ with hn
    have hn1 : 1 ≤ n * ε := by
      have := Nat.le_ceil (1 / ε)
      rw [← hn] at this
      calc (1 : ℝ) = 1 / ε * ε := by field_simp
        _ ≤ n * ε := mul_le_mul_of_nonneg_right this hε0
    have hn2 : (n : ℝ) * ε ≤ 3 / 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε by positivity)
      rw [← hn] at this
      calc (n : ℝ) * ε ≤ (1 / ε + 1) * ε := mul_le_mul_of_nonneg_right this.le hε0
        _ = 1 + ε := by field_simp
        _ ≤ 3 / 2 := by linarith
    -- the `n`-fold product distributions, as `n`-query transcripts with one oracle
    let Pn := Adv.trProb (Adv.iid (X := Y) n) (fun _ => P)
    let Qn := Adv.trProb (Adv.iid (X := Y) n) (fun _ => Q)
    have hPn : IsDist Pn := Adv.trProb_isDist (fun _ => hP) _ (Adv.valid_iid n)
    have hQn : IsDist Qn := Adv.trProb_isDist (fun _ => hQ) _ (Adv.valid_iid n)
    have hPQn : AbsCont Pn Qn := Adv.trProb_absCont (fun _ => hP) (fun _ => hPQ) _ (Adv.valid_iid n)
    have hDn : klDiv Pn Qn ≤ n * (2 * t * s) :=
      Adv.klDiv_trProb_le (fun _ => hP) (fun _ => hPQ) (fun _ => hD) _ (Adv.valid_iid n)
    let E : Finset (Fin n → Unit × Y) := univ.filter fun τ => ∃ i, (τ i).2 ∈ W
    have hprob : ∀ {R : Y → ℝ}, IsDist R → ∑ τ ∈ E, Adv.trProb (Adv.iid n) (fun _ => R) τ =
        1 - (1 - ∑ y ∈ W, R y) ^ n := by
      intro R hR
      have hcW : ∑ y ∈ Wᶜ, R y = 1 - ∑ y ∈ W, R y := by
        rw [← hR.2, ← sum_add_sum_compl W]; ring
      have hnone := Adv.prob_none R W n
      rw [hcW] at hnone
      have hall := (Adv.trProb_isDist (fun _ => hR) _ (Adv.valid_iid n)).2
      rw [← hnone, ← hall, ← sum_filter, ← sum_add_sum_compl E]
      have : Eᶜ = univ.filter fun τ : Fin n → Unit × Y => ∀ i, (τ i).2 ∉ W := by
        ext τ; simp [E]
      rw [this]; ring
    have hQE : 1 - exp (-1) ≤ ∑ τ ∈ E, Qn τ := by
      rw [hprob hQ]; linarith [one_sub_pow_le hε0 hε1 hn1]
    have hPE : ∑ τ ∈ E, Pn τ ≤ n * εP := by
      rw [hprob hP]
      have hεP1 : εP ≤ 1 := by
        rw [← hP.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hP.1 y
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -εP by linarith) n
      simp only [mul_neg, ← sub_eq_add_neg] at this
      linarith
    have hpres := sub_le_tvDist hPn hQn E
    have hpin := tvDist_sq_le_klDiv_half hPn hQn hPQn
    have htv0 : 0 ≤ tvDist Pn Qn := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
    -- `x = n·t·s < (3/2)/8 = 3/16`
    have hx : (n : ℝ) * (t * s) < 3 / 16 := by
      have : (n : ℝ) * (t * s) * 8 < n * ε := by
        have := mul_lt_mul_of_pos_left hcon (show (0 : ℝ) < n by
          have : (0 : ℝ) < n * ε := by linarith
          exact pos_of_mul_pos_left this hε0)
        linarith
      linarith
    have hΔ2 : tvDist Pn Qn ^ 2 < 3 / 16 := by nlinarith
    have hΔ : tvDist Pn Qn < 4331 / 10000 := by nlinarith
    have he : exp (-1) < 3679 / 10000 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
      have := exp_one_gt_d9; norm_num at this ⊢; linarith
    have hεPn : (n : ℝ) * εP ≤ n * (t * s) := mul_le_mul_of_nonneg_left hsucc (Nat.cast_nonneg n)
    linarith

/-- **Theorem** ([MW17, Lemma 3.3]; [LMSS22, Theorem 1] for one adversary): an adaptive
`t`-query adversary whose success event `W` has probability `≤ t·2^{−κ}` against `(P_θ)` has success
probability `≤ t·2^{−(κ−3)}` against `(Q_θ)` when `D(P_θ‖Q_θ) ≤ 2^{1−κ}` for all `θ`
(`s = 2^{−κ}`). -/
theorem succ_transfer_oracle {Θ R : Type*} [Fintype Θ] [Fintype R] [DecidableEq Θ]
    [DecidableEq R] {P Q : Θ → R → ℝ}
    (hP : ∀ θ, IsDist (P θ)) (hQ : ∀ θ, IsDist (Q θ)) (hPQ : ∀ θ, AbsCont (P θ) (Q θ))
    {s : ℝ} (hs : 0 ≤ s) (hD : ∀ θ, klDiv (P θ) (Q θ) ≤ 2 * s) {t : ℕ} (A : Adv Θ R t)
    (hA : A.Valid) (W : Finset (Fin t → Θ × R))
    (hsucc : ∑ τ ∈ W, A.trProb P τ ≤ t * s) : ∑ τ ∈ W, A.trProb Q τ ≤ 8 * (t * s) := by
  refine succ_transfer (Adv.trProb_isDist hP A hA) (Adv.trProb_isDist hQ A hA)
    (Adv.trProb_absCont hP hPQ A hA) W (Nat.cast_nonneg t) hs ?_ hsucc
  have := Adv.klDiv_trProb_le hP hPQ hD A hA
  linarith

end FheSchemes.FiniteDist
