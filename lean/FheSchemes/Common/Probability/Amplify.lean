/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.StatDist
import FheSchemes.Common.Probability.Event
import FheSchemes.Common.Probability.Subgaussian

/-!
# Probabilistic tools of the reduction in [DGHV10, Theorem 4.2]

* `probTrue_bind_le_add_tv`: a test run on `P` and on `Q` succeeds with probabilities that
  differ by at most `d(P, Q)` (Lemma 4.3 is used this way: `A` answers almost as well on the
  simulated ciphertexts `C_pk(x*)` as on real encryptions).
* `prob_ge_half_of_avg`: "a counting argument shows that the fraction ... in `P` is at least
  `ε/2`" ([DGHV10, §4.1.1]): if `E_x[f(x)] ≥ ε` with `0 ≤ f ≤ 1`, then `f(x) ≥ ε/2` with
  probability at least `ε/2`.
* `prob_majority_wrong_le`: Learn-LSB "takes majority vote": if each of `k` independent votes
  is right with probability `≥ 1/2 + η`, the majority is wrong (at most half the votes right)
  with probability `≤ (1 − 2η²)^k ≤ e^{−2kη²}`. The proof bounds the indicator by
  `∏_i c^{±1}` with `c = 1 + 2η` and uses `E[∏ g(x_i)] = E[g]^k` for independent samples.
-/

namespace FheSchemes

open PMF

variable {α β : Type*}

/-- **Lemma** (a test cannot separate close distributions). -/
theorem probTrue_bind_le_add_tv (P Q : PMF α) (D : α → PMF Bool) :
    probTrue (P.bind D) ≤ probTrue (Q.bind D) + (tv P Q).toReal := by
  have h1 : (P.bind D) true ≤ (Q.bind D) true + tv (P.bind D) (Q.bind D) := by
    rw [← tsub_le_iff_left]
    exact ENNReal.le_tsum (f := fun b => (P.bind D) b - (Q.bind D) b) true
  have h2 := h1.trans (add_le_add le_rfl (tv_bind_left P Q D))
  have htv : tv P Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    exact ENNReal.tsum_le_tsum (fun x => tsub_le_self) |>.trans (by rw [P.tsum_coe])
  unfold probTrue
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) htv]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, htv⟩) h2

/-- **Lemma.** A distinguisher's advantage is at most the statistical distance. -/
theorem distAdv_le_tv (D : α → PMF Bool) (P Q : PMF α) : distAdv D P Q ≤ (tv P Q).toReal := by
  have h1 := probTrue_bind_le_add_tv P Q D
  have h2 := probTrue_bind_le_add_tv Q P D
  rw [tv_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lemma** (averaging, [DGHV10, §4.1.1]): `E[f] ≥ ε`, `0 ≤ f ≤ 1` ⇒
`Pr[f ≥ ε/2] ≥ ε/2`. -/
theorem prob_ge_half_of_avg (P : PMF α) (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : ε ≤ ∑' x, (P x).toReal * f x) :
    ε / 2 ≤ prob P {x | ε / 2 ≤ f x} := by
  classical
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact (by linarith : ε / 2 ≤ 0).trans (prob_nonneg _ _)
  set G := {x | ε / 2 ≤ f x}
  have hsum : Summable fun x => (P x).toReal := ENNReal.summable_toReal (by rw [P.tsum_coe]; simp)
  have hpt : ∀ x, (P x).toReal * f x ≤ G.indicator (fun x => (P x).toReal) x + (P x).toReal * (ε / 2) :=
    fun x => by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx]
        have := ENNReal.toReal_nonneg (a := P x)
        nlinarith [hf1 x]
      · rw [Set.indicator_of_notMem hx]
        have : f x < ε / 2 := not_le.mp hx
        nlinarith [ENNReal.toReal_nonneg (a := P x)]
  have hs1 : Summable fun x => G.indicator (fun x => (P x).toReal) x :=
    hsum.indicator G
  have hs2 : Summable fun x => (P x).toReal * (ε / 2) := hsum.mul_right _
  have hs0 : Summable fun x => (P x).toReal * f x :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x))
  have htot : ∑' x, (P x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top P x), P.tsum_coe, ENNReal.toReal_one]
  have hG : prob P G = ∑' x, G.indicator (fun x => (P x).toReal) x := by
    unfold prob
    rw [toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
    · congr 1; funext x; by_cases hx : x ∈ G <;> simp [hx]
    · intro x; by_cases hx : x ∈ G <;> simp [hx, PMF.apply_ne_top]
  have := hε.trans ((hs0.tsum_le_tsum hpt (hs1.add hs2)))
  rw [hs1.tsum_add hs2, tsum_mul_right, htot, one_mul, ← hG] at this
  linarith

/-! ### Majority vote -/

/-- `E[∏_i g(x_i)] = E[g]^k` for `k` independent samples. -/
theorem tsum_iid_prod (b : PMF α) (g : α → ENNReal) (k : ℕ) :
    ∑' xs, iid b k xs * ∏ i, g (xs i) = (∑' x, b x * g x) ^ k := by
  induction k with
  | zero =>
    simp only [iid, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (PMF.pure _).tsum_coe
  | succ k ih =>
    rw [show iid b (k + 1) = b.bind fun x => (iid b k).bind fun ys =>
      PMF.pure (Fin.cons x ys : Fin (k + 1) → α) from rfl, tsum_bind_mul, pow_succ', ← ih,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [tsum_bind_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ys => ?_
    rw [tsum_pure_mul, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- **Lemma** (majority vote): if each of `k` independent votes is `true` with probability
`≥ 1/2 + η` (`0 ≤ η ≤ 1/2`), at most half of them are `true` with probability
`≤ (1 − 2η²)^k`. -/
theorem prob_majority_wrong_le (b : PMF Bool) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hb : 1 / 2 + η ≤ probTrue b) (k : ℕ) :
    prob (iid b k) {xs | 2 * (Finset.univ.filter fun i => xs i = true).card ≤ k} ≤
      (1 - 2 * η ^ 2) ^ k := by
  classical
  set E := {xs : Fin k → Bool | 2 * (Finset.univ.filter fun i => xs i = true).card ≤ k}
  set c : ENNReal := ENNReal.ofReal (1 + 2 * η)
  have hc1 : 1 ≤ c := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hc0 : c ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set g : Bool → ENNReal := fun x => if x = true then c⁻¹ else c
  -- the indicator is below `∏ g`
  have hind : ∀ xs, E.indicator (iid b k) xs ≤ iid b k xs * ∏ i, g (xs i) := by
    intro xs
    by_cases hx : xs ∈ E
    · rw [Set.indicator_of_mem hx]
      refine le_mul_of_one_le_right bot_le ?_
      simp only [g]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      set t := (Finset.univ.filter fun i => xs i = true).card
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i => xs i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      set f := (Finset.univ.filter fun i => ¬ xs i = true).card
      have hx' : 2 * t ≤ k := hx
      have hft : t ≤ f := by omega
      rw [show f = (f - t) + t by omega, pow_add, mul_comm, mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel hc0 hct, one_pow, mul_one]
      exact one_le_pow₀ hc1
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hE : (iid b k).toOuterMeasure E ≤ (b true * c⁻¹ + b false * c) ^ k := by
    rw [toOuterMeasure_apply]
    refine (tsum_le_tsum hind).trans (le_of_eq ?_)
    rw [tsum_iid_prod, tsum_bool]
    simp only [g, ite_true]
    simp [add_comm]
  -- the expectation of `g`
  set μ := probTrue b
  have hμ1 : μ ≤ 1 := probTrue_le_one b
  have hbt : b true = ENNReal.ofReal μ := (ENNReal.ofReal_toReal (PMF.apply_ne_top b true)).symm
  have hbf : b false = ENNReal.ofReal (1 - μ) := by
    have h1 : b false + b true = 1 := by rw [← tsum_bool]; exact b.tsum_coe
    have : b false = 1 - b true := by
      rw [← h1, ENNReal.add_sub_cancel_right (PMF.apply_ne_top b true)]
    rw [this, hbt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [probTrue_nonneg b])]
  have hcpos : 0 < 1 + 2 * η := by linarith
  have hg : b true * c⁻¹ + b false * c ≤ ENNReal.ofReal (1 - 2 * η ^ 2) := by
    rw [hbt, hbf, ← ENNReal.ofReal_inv_of_pos hcpos, ← ENNReal.ofReal_mul (probTrue_nonneg b),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
        (mul_nonneg (probTrue_nonneg b) (inv_nonneg.mpr hcpos.le)) (by nlinarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_add' _ _ _ hcpos.ne', div_le_iff₀ hcpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ μ - (1 / 2 + η))
      (by nlinarith : (0 : ℝ) ≤ 4 * η + 4 * η ^ 2)]
  have h2 : 0 ≤ 1 - 2 * η ^ 2 := by nlinarith
  unfold prob
  calc ((iid b k).toOuterMeasure E).toReal ≤ (ENNReal.ofReal (1 - 2 * η ^ 2) ^ k).toReal :=
        ENNReal.toReal_mono (by simp) (hE.trans (pow_le_pow_left₀ bot_le hg k))
    _ = (1 - 2 * η ^ 2) ^ k := by rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal h2]

end FheSchemes
