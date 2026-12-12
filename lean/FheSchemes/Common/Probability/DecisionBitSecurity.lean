/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.BitSecurityTransfer
import FheSchemes.Common.Probability.BitSecurityDivergence

/-!
# Bit security of decision games under close distributions ([MW18, Theorem 8, Corollary 2])

A 1-bit secrecy game is run by an adversary that may abort. On the transcript distribution `P`
(finite), let `E` be the event that the adversary does not abort and `W ⊆ E` the event that its
guess is correct. Then ([MW18, Definitions 9, 10]) `α = P(E)`, `β = P(W)/P(E)` and
`adv = α (2β − 1)²` (`decAdv`).

[MW18, Theorem 8] ([LMSS22, Theorem 1]): if `S^P` is `κ`-bit secure and `δ(P_θ, Q_θ) ≤ 2^{−κ/2}`
for a `λ`-efficient `δ` (here `δ = √(D/2)`, i.e. `D(P_θ‖Q_θ) ≤ 2^{1−κ}`), then `S^Q` is
`(κ − 8)`-bit secure. With `s = 2^{−κ}` we prove, for one adversary with at most `T` queries:
if `adv^P ≤ T s` and `D(trP‖trQ) ≤ 2Ts`, then `adv^Q ≤ 256 T s` (`decision_transfer`).

**On the proof.** We follow [MW18]: Corollary 2 (here from `succ_transfer`) gives
`α_P ≥ α_Q/16`; then the conditional success probabilities are compared. [MW18] do this with a
hypothetical game in which the adversary may restart until it does not abort, whose running time
`T/α` is only bounded in expectation. We instead bound the conditional distributions directly:
`α_P · D(P|E ‖ Q|E) ≤ D(P‖Q)` (`mul_klDiv_cond_le`, from the log-sum inequality and the binary
Pinsker bound), which is the divergence the restarted game would accumulate, and then Pinsker.
The case split on `α_P ≤ α_Q` in [MW18] is not needed: `|δ_Q| ≤ |δ_P| + 2Δ ≤ 3√(Ts/α_P)` gives
`adv^Q ≤ 9 α_Q T s/α_P ≤ 144 T s`.

`lmss22_theorem2` assembles [LMSS22, Theorem 2] on the oracle-transcript model: two oracle
ensembles that differ only on the decryption oracle (per-query `D ≤ ρ`), at most `q` decryption
queries, and `qρ ≤ 2^{−κ−7}`; `(κ + 8)`-bit security in the ideal game gives `κ`-bit security in
the real one.
-/

namespace FheSchemes.FiniteDist

open Finset Real

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma tvDist_comm (P Q : Y → ℝ) : tvDist P Q = tvDist Q P := by
  simp only [tvDist, abs_sub_comm]

/-- **Definition** (advantage of an aborting adversary in a decision game, [MW18, Definition 10]):
`α (2β − 1)²` with `α = P(E)`, `β = P(W)/P(E)`. -/
noncomputable def decAdv (P : Y → ℝ) (E W : Finset Y) : ℝ :=
  mass P E * (2 * (mass P W / mass P E) - 1) ^ 2

lemma sum_cond_of_subset (P : Y → ℝ) {E W : Finset Y} (hWE : W ⊆ E) :
    ∑ x ∈ W, cond P E x = mass P W / mass P E := by
  rw [mass, sum_div]
  exact sum_congr rfl fun x hx => by simp [cond, hWE hx]

/-- `α_P · D(P|E ‖ Q|E) = Σ_{x∈E} P ln(P/Q) − α_P ln(α_P/α_Q)`. -/
lemma mul_klDiv_cond {P Q : Y → ℝ} (hP : IsDist P) (hPQ : AbsCont P Q) (E : Finset Y)
    (ha : 0 < mass P E) (hb : 0 < mass Q E) :
    mass P E * klDiv (cond P E) (cond Q E) =
      ∑ x ∈ E, P x * log (P x / Q x) - mass P E * log (mass P E / mass Q E) := by
  set a := mass P E
  set b := mass Q E
  have hout : ∀ x ∉ E, cond P E x * log (cond P E x / cond Q E x) = 0 := fun x hx => by
    simp [cond, hx]
  rw [klDiv, ← sum_add_sum_compl E, sum_eq_zero fun x hx => hout x (mem_compl.1 hx), add_zero,
    mul_sum, show a * log (a / b) = ∑ x ∈ E, P x * log (a / b) by rw [← sum_mul]; rfl,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [cond, hx, if_true]
  show a * (P x / a * log (P x / a / (Q x / b))) = P x * log (P x / Q x) - P x * log (a / b)
  rcases (hP.1 x).eq_or_lt with e | hpx
  · rw [← e]; simp
  have hqx := hPQ x hpx
  rw [show P x / a / (Q x / b) = (P x / Q x) / (a / b) by field_simp,
    log_div (by positivity) (by positivity)]
  field_simp

/-- **Lemma** (`α_P · D(P|E ‖ Q|E) ≤ D(P‖Q)`). -/
theorem mul_klDiv_cond_le {P Q : Y → ℝ} (hP : IsDist P) (hQ : IsDist Q) (hPQ : AbsCont P Q)
    (E : Finset Y) (ha : 0 < mass P E) :
    mass P E * klDiv (cond P E) (cond Q E) ≤ klDiv P Q := by
  set a := mass P E
  set b := mass Q E
  have hc : ∀ F : Y → ℝ, ∑ x ∈ Eᶜ, F x = ∑ x, F x - ∑ x ∈ E, F x := fun F => by
    rw [eq_sub_iff_add_eq, add_comm, sum_add_sum_compl]
  have hb : 0 < b := by
    obtain ⟨y, hy, hpy⟩ : ∃ y ∈ E, 0 < P y := by
      by_contra h; push_neg at h; have := sum_nonpos h; simp only [a, mass] at ha; linarith
    exact lt_of_lt_of_le (hPQ y hpy) (single_le_sum (fun x _ => hQ.1 x) hy)
  have hPc : ∑ x ∈ Eᶜ, P x = 1 - a := by rw [hc, hP.2]; rfl
  have hQc : ∑ x ∈ Eᶜ, Q x = 1 - b := by rw [hc, hQ.2]; rfl
  have ha1 : a ≤ 1 := by have := sum_nonneg fun x (_ : x ∈ Eᶜ) => hP.1 x; linarith
  have hb1 : b ≤ 1 := by have := sum_nonneg fun x (_ : x ∈ Eᶜ) => hQ.1 x; linarith
  have hab' : 0 < 1 - a → 0 < 1 - b := fun h => by
    rw [← hPc] at h; rw [← hQc]
    obtain ⟨y, hy, hpy⟩ : ∃ y ∈ Eᶜ, 0 < P y := by
      by_contra hc; push_neg at hc; linarith [sum_nonpos hc]
    exact lt_of_lt_of_le (hPQ y hpy) (single_le_sum (fun x _ => hQ.1 x) hy)
  have hbin := binKL_ge ha.le ha1 hb.le hb1 (fun _ => hb) hab'
  have hl2 := logSum Eᶜ hP.1 hQ.1 hPQ
  rw [hPc, hQc] at hl2
  have hkl : klDiv P Q = ∑ x ∈ E, P x * log (P x / Q x) + ∑ x ∈ Eᶜ, P x * log (P x / Q x) := by
    rw [klDiv, sum_add_sum_compl]
  rw [mul_klDiv_cond hP hPQ E ha hb, hkl]
  nlinarith [sq_nonneg (a - b)]

lemma absCont_cond {P Q : Y → ℝ} (hP : IsDist P) (hPQ : AbsCont P Q) (E : Finset Y)
    (hb : 0 < mass Q E) : AbsCont (cond P E) (cond Q E) := fun x h => by
  by_cases hx : x ∈ E
  · simp only [cond, hx, if_true] at h ⊢
    have hp : 0 < P x := by
      rcases (hP.1 x).eq_or_lt with e | e
      · rw [← e] at h; simp at h
      · exact e
    exact div_pos (hPQ x hp) hb
  · simp [cond, hx] at h

/-- **Theorem** ([MW18, Theorem 8] for `δ = √(D/2)`, one adversary, `s = 2^{−κ}`): if
`D(trP‖trQ) ≤ 2Ts` and `adv^P ≤ Ts`, then `adv^Q ≤ 256 T s = T·2^{−(κ−8)}`. -/
theorem decision_transfer {P Q : Y → ℝ} (hP : IsDist P) (hQ : IsDist Q) (hPQ : AbsCont P Q)
    {E W : Finset Y} (hWE : W ⊆ E) {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hD : klDiv P Q ≤ 2 * T * s) (hsec : decAdv P E W ≤ T * s) :
    decAdv Q E W ≤ 256 * (T * s) := by
  set a := mass P E
  set c := mass Q E
  have hTs : 0 ≤ T * s := mul_nonneg hT hs
  have hc0 : 0 ≤ c := sum_nonneg fun x _ => hQ.1 x
  -- `0 ≤ β_Q ≤ 1`
  have hβQ0 : 0 ≤ mass Q W / c := div_nonneg (sum_nonneg fun x _ => hQ.1 x) hc0
  have hβQ1 : mass Q W / c ≤ 1 := div_le_one_of_le₀
    (sum_le_sum_of_subset_of_nonneg hWE fun x _ _ => hQ.1 x) hc0
  have hδQ : (2 * (mass Q W / c) - 1) ^ 2 ≤ 1 := by nlinarith
  by_contra hcon
  push_neg at hcon
  have hcpos : 256 * (T * s) < c := by
    have : decAdv Q E W ≤ c := by
      unfold decAdv; nlinarith [sq_nonneg (2 * (mass Q W / c) - 1)]
    linarith
  have hc : 0 < c := by linarith
  -- Corollary 2: `α_P > α_Q/16`
  have ha : c / 16 < a := by
    by_contra h; push_neg at h
    have hT0 : 0 < T := by
      rcases hT.eq_or_lt with e | e
      · rw [← e] at hD
        have hpin := tvDist_sq_le_klDiv_half hP hQ hPQ
        have hpres := sub_le_tvDist hP hQ E
        have h0 : tvDist P Q ^ 2 ≤ 0 := by linarith
        have htv0 : 0 ≤ tvDist P Q := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
        have htv : tvDist P Q = 0 := by nlinarith
        have hsum : a ≤ c / 16 := h
        rw [htv] at hpres
        change c - a ≤ 0 at hpres
        linarith
      · exact e
    have := succ_transfer hP hQ hPQ E hT (s := c / (16 * T)) (by positivity)
      (by rw [show 2 * T * (c / (16 * T)) = c / 8 by field_simp; ring]; linarith)
      (by rw [show T * (c / (16 * T)) = c / 16 by field_simp]; exact h)
    rw [show T * (c / (16 * T)) = c / 16 by field_simp] at this
    change c ≤ 8 * (c / 16) at this
    linarith
  have hapos : 0 < a := by linarith
  -- conditional distributions
  have hcP := isDist_cond hP hapos
  have hcQ := isDist_cond hQ hc
  have hcPQ := absCont_cond hP hPQ E hc
  set Δ := tvDist (cond P E) (cond Q E)
  have hΔ0 : 0 ≤ Δ := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  have hΔ2 : a * Δ ^ 2 ≤ T * s := by
    have h1 := tvDist_sq_le_klDiv_half hcP hcQ hcPQ
    have h2 := mul_klDiv_cond_le hP hQ hPQ E hapos
    nlinarith
  have hβ1 := sub_le_tvDist hcP hcQ W
  have hβ2 := sub_le_tvDist hcQ hcP W
  rw [tvDist_comm] at hβ2
  rw [sum_cond_of_subset P hWE, sum_cond_of_subset Q hWE] at hβ1 hβ2
  set δP := 2 * (mass P W / a) - 1
  set δQ := 2 * (mass Q W / c) - 1
  have hδP : a * δP ^ 2 ≤ T * s := hsec
  -- `a δ_Q² ≤ a (|δ_P| + 2Δ)² ≤ 3 a δ_P² + 6 a Δ² ≤ 9 T s`
  have hdiff : |δQ - δP| ≤ 2 * Δ := by
    rw [abs_le]; constructor <;> simp only [δQ, δP] <;> linarith
  have hsq : δQ ^ 2 ≤ 3 * δP ^ 2 + 6 * Δ ^ 2 := by
    have : δQ ^ 2 ≤ (|δP| + 2 * Δ) ^ 2 := by
      have h := abs_sub_abs_le_abs_sub δQ δP
      have : |δQ| ≤ |δP| + 2 * Δ := by linarith
      rw [← sq_abs δQ]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    nlinarith [sq_nonneg (|δP| - Δ), sq_abs δP]
  have h9 : a * δQ ^ 2 ≤ 9 * (T * s) := by nlinarith
  -- `adv^Q = c δ_Q² ≤ 16 a δ_Q² ≤ 144 T s`
  have : decAdv Q E W ≤ 144 * (T * s) := by
    change c * δQ ^ 2 ≤ _
    have : c * δQ ^ 2 ≤ 16 * (a * δQ ^ 2) := by nlinarith [sq_nonneg δQ]
    linarith
  linarith

/-- **Theorem** ([LMSS22, Theorem 2], statistical part, on the oracle-transcript model).
`P` is the ideal game `G₁` (the decryption oracle returns `M_t(m)` for the exact message) and `Q`
the real game `G₀` (it returns `M_t(Dec_sk(ct))`); the oracles agree except on decryption queries,
where `D(P_θ‖Q_θ) ≤ ρ` (`ρ`-KLDP, [LMSS22, Definition 14], with the static error bound `t`).
Query `θ` costs `c θ` (`1` for decryption, `0` otherwise) and the adversary makes at most `q`
decryption queries. If `qρ ≤ 2^{−κ−7}`, `T ≥ 1` bounds the adversary's running time and its
advantage in `G₁` is at most `T·2^{−(κ+8)}`, then its advantage in `G₀` is at most `T·2^{−κ}`.
[LMSS22] then identify `G₁` with IND-CPA (the decryption oracle of `G₁` is simulatable). -/
theorem lmss22_theorem2 {Θ R : Type*} [Fintype Θ] [Fintype R] [DecidableEq Θ] [DecidableEq R]
    {P Q : Θ → R → ℝ} (hP : ∀ θ, IsDist (P θ)) (hQ : ∀ θ, IsDist (Q θ))
    (hPQ : ∀ θ, AbsCont (P θ) (Q θ)) {c : Θ → ℝ} {ρ q : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ θ, klDiv (P θ) (Q θ) ≤ ρ * c θ) {κ T : ℝ} (hρq : ρ * q ≤ (2 : ℝ) ^ (-(κ + 7)))
    (hT : 1 ≤ T) {n : ℕ} (A : Adv Θ R n) (hA : A.Valid) (hq : A.BudgetLE c q)
    {E W : Finset (Fin n → Θ × R)} (hWE : W ⊆ E)
    (hsec : decAdv (A.trProb P) E W ≤ T * (2 : ℝ) ^ (-(κ + 8))) :
    decAdv (A.trProb Q) E W ≤ T * (2 : ℝ) ^ (-κ) := by
  set s := (2 : ℝ) ^ (-(κ + 8))
  have hs : 0 ≤ s := by positivity
  have h7 : (2 : ℝ) ^ (-(κ + 7)) = 2 * s := by
    rw [show -(κ + 7) = 1 + -(κ + 8) by ring, rpow_add two_pos, rpow_one]
  have h0 : (2 : ℝ) ^ (-κ) = 256 * s := by
    rw [show -κ = 8 + -(κ + 8) by ring, rpow_add two_pos,
      show (2 : ℝ) ^ (8 : ℝ) = 256 by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num]
  have hD := Adv.klDiv_trProb_le_budget hP hPQ hρ0 hρ A hA hq
  have := decision_transfer (Adv.trProb_isDist hP A hA) (Adv.trProb_isDist hQ A hA)
    (Adv.trProb_absCont hP hPQ A hA) hWE (by linarith) hs
    (by nlinarith) hsec
  rw [h0]; linarith

end FheSchemes.FiniteDist
