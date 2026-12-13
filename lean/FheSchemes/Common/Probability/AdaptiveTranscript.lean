/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.AbortingDistinguisher

/-!
# KL divergence of adaptive oracle transcripts ([MW17, Lemma 3.2]; [LMSS22, Lemma 5, Theorem 2])

An adaptive algorithm makes `n` queries `θ₁, …, θₙ` to a probability ensemble `(P_θ)_θ`, each
query chosen (at random) as a function of the earlier query/answer pairs. We model it as a tree
`Adv Θ R n`: a distribution `μ` on the first query and, for each pair `(θ, r)`, the strategy for
the remaining `n − 1` queries. `trProb A P` is the distribution of the transcript
`((θ₁, r₁), …, (θₙ, rₙ))` when the answers are drawn from `P`.

* `trProb_isDist`, `trProb_absCont`: transcripts are distributions, and `P_θ ≪ Q_θ` lifts.
* `klDiv_trProb_le`: if `D(P_θ‖Q_θ) ≤ ρ` for all `θ`, then `D(trP‖trQ) ≤ n ρ`. This is the
  sub-additivity (chain rule) of the KL divergence combined with [MW17, Lemma 3.2] (conditioned on
  the history, the next query is distributed identically in both worlds).
* `adv_trProb_le`: any aborting distinguisher on the transcript has advantage `adv ≤ n ρ`
  ([LMSS22, Lemma 5] with the corrected constant `q` instead of `q/2`, see
  `Common/Probability/AbortingDistinguisher`).

The final output of an adversary is a (randomized) function of its transcript, so by the data
processing inequality the bound covers every adversary that makes `n` queries; here the
distinguisher acts directly on the transcript (`AbortDist`), which is the general case.
-/

namespace FheSchemes.FiniteDist

open Finset Real

variable {Θ R : Type*}

/-- **Definition** (an adaptive `n`-query strategy against an oracle ensemble `(P_θ)_θ`). -/
inductive Adv (Θ R : Type*) : ℕ → Type _
  | done : Adv Θ R 0
  | step {n : ℕ} (μ : Θ → ℝ) (k : Θ × R → Adv Θ R n) : Adv Θ R (n + 1)

namespace Adv

/-- Well-formedness: every query distribution is a distribution. -/
def Valid [Fintype Θ] : {n : ℕ} → Adv Θ R n → Prop
  | 0, done => True
  | _ + 1, step μ k => IsDist μ ∧ ∀ x, Valid (k x)

/-- **Definition** (transcript distribution when the oracle answers query `θ` with `r ← P θ`). -/
def trProb : {n : ℕ} → Adv Θ R n → (Θ → R → ℝ) → (Fin n → Θ × R) → ℝ
  | 0, done, _, _ => 1
  | _ + 1, step μ k, P, t => μ (t 0).1 * P (t 0).1 (t 0).2 * trProb (k (t 0)) P (Fin.tail t)

variable [Fintype Θ] [Fintype R]

lemma sum_fin_succ {X : Type*} [Fintype X] {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) :
    ∑ t, f t = ∑ x, ∑ s : Fin n → X, f (Fin.cons x s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ fun _ => rfl).symm

lemma trProb_nonneg {P : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ)) :
    ∀ {n} (A : Adv Θ R n), A.Valid → ∀ t, 0 ≤ trProb A P t
  | 0, done, _, _ => zero_le_one
  | _ + 1, step μ k, hA, t =>
    mul_nonneg (mul_nonneg (hA.1.1 _) ((hP _).1 _)) (trProb_nonneg hP (k (t 0)) (hA.2 _) _)

lemma trProb_cons {n} (μ : Θ → ℝ) (k : Θ × R → Adv Θ R n) (P : Θ → R → ℝ) (x : Θ × R)
    (s : Fin n → Θ × R) :
    trProb (step μ k) P (Fin.cons x s) = μ x.1 * P x.1 x.2 * trProb (k x) P s := by
  simp [trProb]

/-- **Lemma** (transcripts are distributions). -/
theorem trProb_isDist {P : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ)) :
    ∀ {n} (A : Adv Θ R n), A.Valid → IsDist (trProb A P)
  | 0, done, _ => ⟨fun _ => zero_le_one, by simp [trProb]⟩
  | n + 1, step μ k, hA => by
    refine ⟨trProb_nonneg hP _ hA, ?_⟩
    rw [sum_fin_succ]
    simp only [trProb_cons, ← mul_sum]
    simp only [fun x => (trProb_isDist hP (k x) (hA.2 x)).2, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, (hP _).2, mul_one, hA.1.2]

/-- **Lemma** (absolute continuity lifts to transcripts). -/
theorem trProb_absCont {P Q : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ))
    (hPQ : ∀ θ, AbsCont (P θ) (Q θ)) :
    ∀ {n} (A : Adv Θ R n), A.Valid → AbsCont (trProb A P) (trProb A Q)
  | 0, done, _ => fun _ h => h
  | _ + 1, step μ k, hA => fun t h => by
    simp only [trProb] at h ⊢
    have h0 : 0 ≤ μ (t 0).1 := hA.1.1 _
    have h1 : 0 ≤ P (t 0).1 (t 0).2 := (hP _).1 _
    have h2 := trProb_nonneg hP (k (t 0)) (hA.2 _) (Fin.tail t)
    have hm : 0 < μ (t 0).1 := by
      rcases h0.eq_or_lt with e | e
      · rw [← e] at h; simp at h
      · exact e
    have hp : 0 < P (t 0).1 (t 0).2 := by
      rcases h1.eq_or_lt with e | e
      · rw [← e] at h; simp at h
      · exact e
    have hr : 0 < trProb (k (t 0)) P (Fin.tail t) := by
      rcases h2.eq_or_lt with e | e
      · rw [← e] at h; simp at h
      · exact e
    exact mul_pos (mul_pos hm (hPQ _ _ hp)) (trProb_absCont hP hPQ (k (t 0)) (hA.2 _) _ hr)

lemma mul_log_mul_split {a p b q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hab : 0 < a → 0 < b)
    (hpq : 0 < p → 0 < q) :
    a * p * log (a * p / (b * q)) = p * (a * log (a / b)) + a * (p * log (p / q)) := by
  rcases ha.eq_or_lt with e | ha'
  · subst e; simp
  rcases hp.eq_or_lt with e | hp'
  · subst e; simp
  have hb := hab ha'; have hq := hpq hp'
  rw [mul_div_mul_comm, log_mul (div_ne_zero ha'.ne' hb.ne') (div_ne_zero hp'.ne' hq.ne')]
  ring

/-- **Theorem** (KL chain rule for adaptive transcripts, [MW17, Lemma 3.2 and sub-additivity]):
`D(P_θ‖Q_θ) ≤ ρ` for all `θ` implies `D(trP‖trQ) ≤ n ρ` for every `n`-query strategy. -/
theorem klDiv_trProb_le {P Q : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ))
    (hPQ : ∀ θ, AbsCont (P θ) (Q θ)) {ρ : ℝ} (hρ : ∀ θ, klDiv (P θ) (Q θ) ≤ ρ) :
    ∀ {n} (A : Adv Θ R n), A.Valid → klDiv (trProb A P) (trProb A Q) ≤ n * ρ
  | 0, done, _ => by simp [klDiv, trProb]
  | n + 1, step μ k, hA => by
    have hcont : ∀ x, AbsCont (trProb (k x) P) (trProb (k x) Q) := fun x =>
      trProb_absCont hP hPQ (k x) (hA.2 x)
    have hdist : ∀ x, IsDist (trProb (k x) P) := fun x => trProb_isDist hP (k x) (hA.2 x)
    have hsplit : klDiv (trProb (step μ k) P) (trProb (step μ k) Q) =
        ∑ x : Θ × R, μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2)) +
        ∑ x : Θ × R, μ x.1 * P x.1 x.2 * klDiv (trProb (k x) P) (trProb (k x) Q) := by
      rw [klDiv, sum_fin_succ, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [trProb_cons]
      have hterm : ∀ s, μ x.1 * P x.1 x.2 * trProb (k x) P s *
          log (μ x.1 * P x.1 x.2 * trProb (k x) P s / (μ x.1 * Q x.1 x.2 * trProb (k x) Q s)) =
          trProb (k x) P s * (μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2))) +
          μ x.1 * P x.1 x.2 * (trProb (k x) P s * log (trProb (k x) P s / trProb (k x) Q s)) := by
        intro s
        refine mul_log_mul_split (mul_nonneg (hA.1.1 _) ((hP _).1 _)) ((hdist x).1 s) ?_
          (hcont x s)
        intro h
        have hm : 0 < μ x.1 := lt_of_le_of_ne (hA.1.1 _) (by
          intro e; rw [← e, zero_mul] at h; exact lt_irrefl 0 h)
        exact mul_pos hm (hPQ _ _ (pos_of_mul_pos_right h hm.le))
      simp only [hterm, sum_add_distrib, ← sum_mul, (hdist x).2, one_mul, ← mul_sum, klDiv]
    rw [hsplit]
    have h1 : ∑ x : Θ × R, μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2)) ≤ ρ := by
      rw [Fintype.sum_prod_type]
      have : ∀ θ, ∑ r, μ θ * P θ r * log (μ θ * P θ r / (μ θ * Q θ r)) =
          μ θ * klDiv (P θ) (Q θ) := fun θ => by
        rw [klDiv, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rcases (hA.1.1 θ).eq_or_lt with e | e
        · rw [← e]; simp
        · rw [mul_div_mul_left _ _ e.ne']; ring
      simp only [this]
      calc ∑ θ, μ θ * klDiv (P θ) (Q θ) ≤ ∑ θ, μ θ * ρ :=
            sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hρ θ) (hA.1.1 θ)
        _ = ρ := by rw [← sum_mul, hA.1.2, one_mul]
    have h2 : ∑ x : Θ × R, μ x.1 * P x.1 x.2 * klDiv (trProb (k x) P) (trProb (k x) Q) ≤ n * ρ := by
      calc _ ≤ ∑ x : Θ × R, μ x.1 * P x.1 x.2 * (n * ρ) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (klDiv_trProb_le hP hPQ hρ (k x) (hA.2 x)) (mul_nonneg (hA.1.1 _) ((hP _).1 _))
        _ = n * ρ := by
          rw [← sum_mul, Fintype.sum_prod_type]
          simp only [← mul_sum, (hP _).2, mul_one, hA.1.2, one_mul]
    push_cast
    linarith

/-- **Definition** (query budget): along every path of `A`, the costs `c θ` of its queries
sum to at most `C`. With `c = 1` this bounds the number of queries; with `c θ = 1` on the
decryption oracle and `0` elsewhere it is the `q` of [LMSS22, Definition 12, q-IND-CPA^D]. -/
def BudgetLE (c : Θ → ℝ) : {n : ℕ} → Adv Θ R n → ℝ → Prop
  | 0, done, C => 0 ≤ C
  | _ + 1, step _ k, C => ∀ x : Θ × R, BudgetLE c (k x) (C - c x.1)

/-- **Theorem** (KL chain rule with per-query budgets): if `D(P_θ‖Q_θ) ≤ ρ c θ` and the costs
along every path sum to at most `C`, then `D(trP‖trQ) ≤ ρ C`. -/
theorem klDiv_trProb_le_budget {P Q : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ))
    (hPQ : ∀ θ, AbsCont (P θ) (Q θ)) {c : Θ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ θ, klDiv (P θ) (Q θ) ≤ ρ * c θ) :
    ∀ {n} (A : Adv Θ R n) {C : ℝ}, A.Valid → A.BudgetLE c C →
      klDiv (trProb A P) (trProb A Q) ≤ ρ * C
  | 0, done, C, _, hC => by simpa [klDiv, trProb] using mul_nonneg hρ0 hC
  | n + 1, step μ k, C, hA, hC => by
    have hcont : ∀ x, AbsCont (trProb (k x) P) (trProb (k x) Q) := fun x =>
      trProb_absCont hP hPQ (k x) (hA.2 x)
    have hdist : ∀ x, IsDist (trProb (k x) P) := fun x => trProb_isDist hP (k x) (hA.2 x)
    have hsplit : klDiv (trProb (step μ k) P) (trProb (step μ k) Q) =
        ∑ x : Θ × R, μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2)) +
        ∑ x : Θ × R, μ x.1 * P x.1 x.2 * klDiv (trProb (k x) P) (trProb (k x) Q) := by
      rw [klDiv, sum_fin_succ, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [trProb_cons]
      have hterm : ∀ s, μ x.1 * P x.1 x.2 * trProb (k x) P s *
          log (μ x.1 * P x.1 x.2 * trProb (k x) P s / (μ x.1 * Q x.1 x.2 * trProb (k x) Q s)) =
          trProb (k x) P s * (μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2))) +
          μ x.1 * P x.1 x.2 * (trProb (k x) P s * log (trProb (k x) P s / trProb (k x) Q s)) := by
        intro s
        refine mul_log_mul_split (mul_nonneg (hA.1.1 _) ((hP _).1 _)) ((hdist x).1 s) ?_
          (hcont x s)
        intro h
        have hm : 0 < μ x.1 := lt_of_le_of_ne (hA.1.1 _) (by
          intro e; rw [← e, zero_mul] at h; exact lt_irrefl 0 h)
        exact mul_pos hm (hPQ _ _ (pos_of_mul_pos_right h hm.le))
      simp only [hterm, sum_add_distrib, ← sum_mul, (hdist x).2, one_mul, ← mul_sum, klDiv]
    rw [hsplit]
    have hfirst : ∀ θ, ∑ r, μ θ * P θ r * log (μ θ * P θ r / (μ θ * Q θ r)) =
        μ θ * klDiv (P θ) (Q θ) := fun θ => by
      rw [klDiv, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rcases (hA.1.1 θ).eq_or_lt with e | e
      · rw [← e]; simp
      · rw [mul_div_mul_left _ _ e.ne']; ring
    have h1 : ∑ x : Θ × R, μ x.1 * P x.1 x.2 * log (μ x.1 * P x.1 x.2 / (μ x.1 * Q x.1 x.2)) ≤
        ∑ θ, μ θ * (ρ * c θ) := by
      rw [Fintype.sum_prod_type]
      simp only [hfirst]
      exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hρ θ) (hA.1.1 θ)
    have h2 : ∑ x : Θ × R, μ x.1 * P x.1 x.2 * klDiv (trProb (k x) P) (trProb (k x) Q) ≤
        ∑ θ, μ θ * (ρ * (C - c θ)) := by
      calc _ ≤ ∑ x : Θ × R, μ x.1 * P x.1 x.2 * (ρ * (C - c x.1)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (klDiv_trProb_le_budget hP hPQ hρ0 hρ (k x) (hA.2 x) (hC x))
              (mul_nonneg (hA.1.1 _) ((hP _).1 _))
        _ = _ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun θ _ => ?_
          simp only
          rw [← sum_mul, ← mul_sum, (hP θ).2, mul_one]
    have h3 : ∑ θ, μ θ * (ρ * c θ) + ∑ θ, μ θ * (ρ * (C - c θ)) = ρ * C := by
      rw [← sum_add_distrib]
      simp only [← mul_add, add_sub_cancel]
      rw [← sum_mul, hA.1.2, one_mul]
    linarith

/-- **Theorem** (corrected [LMSS22, Lemma 5]): an aborting distinguisher on the transcript of an
`n`-query adaptive adversary has advantage at most `n · max_θ D(P_θ‖Q_θ)`. -/
theorem adv_trProb_le {P Q : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ)) (hQ : ∀ θ, IsDist (Q θ))
    (hPQ : ∀ θ, AbsCont (P θ) (Q θ)) {ρ : ℝ} (hρ : ∀ θ, klDiv (P θ) (Q θ) ≤ ρ) {n : ℕ}
    (A : Adv Θ R n) (hA : A.Valid) (D : AbortDist (Fin n → Θ × R)) :
    D.adv (trProb A P) (trProb A Q) ≤ n * ρ :=
  (AbortDist.adv_le_klDiv (trProb_isDist hP A hA) (trProb_isDist hQ A hA)
    (trProb_absCont hP hPQ A hA) D).trans (klDiv_trProb_le hP hPQ hρ A hA)

end Adv

end FheSchemes.FiniteDist
