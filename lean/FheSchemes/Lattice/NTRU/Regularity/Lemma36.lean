/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma35
import FheSchemes.Common.NegacyclicNorm
import FheSchemes.Common.Probability.FilterBound
import FheSchemes.Common.Gaussian.Tail

/-!
# [SS11, Fig. 1] and Lemma 3.6: the revised NTRUEncrypt key generation has small keys

**[SS11, Fig. 1]** (revised key generation for NTRUEncrypt). "Inputs: `n, q ∈ ℤ`, `p ∈ R_q^×`,
`σ > 0`. Output: a key pair `(sk, pk) ∈ R × R_q^×`.
1. Sample `f′` from `D_{ℤ^n,σ}`; let `f = p·f′ + 1`; if `(f mod q) ∉ R_q^×`, resample.
2. Sample `g` from `D_{ℤ^n,σ}`; if `(g mod q) ∉ R_q^×`, resample.
3. Return secret key `sk = f` and public key `pk = h = pg/f ∈ R_q^×`."

Here `p` is a small polynomial of `R` whose reduction is a unit of `R_q`; "resample until accepted"
outputs the conditioned distribution `PMF.filter` (`keyGenFG` gives `(f, g)`).

**[SS11, Lemma 3.6].** "Let `n ≥ 8` be a power of 2 such that `Φ = x^n + 1` splits into `k_q`
irreducible factors modulo prime `q ≥ 8n`. Let `σ ≥ √(n ln n) · q^{1/k_q}`. The secret key
polynomials `f, g` returned by the algorithm of Fig. 1 satisfy, with probability `≥ 1 − 2^{−n+3}`:
`‖f‖ ≤ 2n‖p‖σ` and `‖g‖ ≤ √n σ`. If `deg p ≤ 1`, then `‖f‖ ≤ 4√n‖p‖σ` with probability
`≥ 1 − 2^{−n+3}`."

Proof as in [SS11]: "The probability under scope is lower than the probability of the same event
without rejection, divided by the acceptance probability. The result follows by combining
Lemmata 2.3 and 3.5." Lemma 3.5 is applied with `δ = 2/n²` (then `ln(2n(1 + 1/δ)) ≤ π ln n` for
`n ≥ 8`, using `π > 3.14`), giving acceptance probability `≥ 3/8`; Lemma 2.3 (with
`η_{1/5}(ℤ^n) ≤ σ`) gives `Pr[‖b‖ ≥ σ√n] ≤ (3/2)·2^{−n}`; so each of `f′, g` is long with
probability `≤ 4·2^{−n}` and `‖f‖ ≤ ‖p‖₁‖f′‖ + 1` (`l2_negConv_le`).
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

set_option linter.unusedSectionVars false

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-! ### Fig. 1 -/

/-- **Definition.** `1 ∈ R = ℤ[x]/(x^n + 1)` as a coefficient vector. -/
def oneVec : Fin n → ℤ := Pi.single 0 1

lemma redHom_oneVec : redHom q n oneVec = 1 := by
  show ofCoeffs (modq oneVec) = 1
  rw [ofCoeffs_eq_sum, Finset.sum_eq_single 0]
  · simp [oneVec, modq]
  · intro i _ hi; simp [oneVec, modq, hi]
  · simp

lemma redHom_negConv (p x : Fin n → ℤ) :
    redHom q n (negConv p x) = redHom q n p * redHom q n x := by
  show ofCoeffs (modq (negConv p x)) = ofCoeffs (modq p) * ofCoeffs (modq x)
  rw [ofCoeffs_mul]
  congr 1
  have := negConv_map (Int.castRingHom (ZMod q)) p x
  simp only [eq_intCast] at this
  exact this.symm

/-- **Definition** ([SS11, Fig. 1, step 1]). `f = p·f′ + 1 ∈ R`. -/
def keyF (p f' : Fin n → ℤ) : Fin n → ℤ := negConv p f' + oneVec

lemma redHom_keyF (p f' : Fin n → ℤ) :
    redHom q n (keyF p f') = redHom q n p * redHom q n f' + 1 := by
  rw [keyF, map_add, redHom_negConv, redHom_oneVec]

lemma mem_support_dgauss {σ : ℝ} (hσ : 0 < σ) (c : Fin n → ℝ) (x : Fin n → ℤ) :
    x ∈ (dgauss hσ c).support := by
  rw [PMF.mem_support_iff, dgauss_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (gw_pos σ c x) (gwTotal_pos hσ c)

/-- Acceptance set of step 1: `{f′ : p·f′ + 1 mod q ∈ R_q^×}`. -/
def accF (q : ℕ) [Fact q.Prime] (p : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {f' | IsUnit (redHom q n (keyF p f'))}

/-- Acceptance set of step 2: `{g : g mod q ∈ R_q^×}`. -/
def accG (q n : ℕ) [Fact q.Prime] [NeZero n] : Set (Fin n → ℤ) := {g | IsUnit (redHom q n g)}

lemma accF_nonempty {σ : ℝ} (hσ : 0 < σ) (p : Fin n → ℤ) :
    ∃ a ∈ accF q p, a ∈ (dgauss hσ 0).support :=
  ⟨0, by simp [accF, redHom_keyF], mem_support_dgauss hσ 0 0⟩

lemma accG_nonempty {σ : ℝ} (hσ : 0 < σ) : ∃ a ∈ accG q n, a ∈ (dgauss hσ 0).support :=
  ⟨oneVec, by simp [accG, redHom_oneVec], mem_support_dgauss hσ 0 _⟩

/-- **Definition** ([SS11, Fig. 1], secret part). The pair `(f, g)`: `f′ ← D_{ℤ^n,σ}`
conditioned on `p·f′ + 1 mod q ∈ R_q^×`, `f = p·f′ + 1`, and `g ← D_{ℤ^n,σ}` conditioned on
`g mod q ∈ R_q^×`. -/
noncomputable def keyGenFG {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [Fact q.Prime] (p : Fin n → ℤ) :
    PMF ((Fin n → ℤ) × (Fin n → ℤ)) :=
  ((dgauss hσ 0).filter (accF q p) (accF_nonempty hσ p)).bind fun f' =>
    ((dgauss hσ 0).filter (accG q n) (accG_nonempty hσ)).map fun g => (keyF p f', g)

/-! ### Probability estimates -/

lemma toOuterMeasure_add_compl {α : Type*} (P : PMF α) (A : Set α) :
    P.toOuterMeasure A + P.toOuterMeasure Aᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  simp_rw [Set.indicator_self_add_compl_apply]
  exact P.tsum_coe

lemma le_toOuterMeasure_of_compl {α : Type*} (P : PMF α) (A : Set α) {r : ℝ} (hr0 : 0 ≤ r)
    (h : P.toOuterMeasure Aᶜ ≤ ENNReal.ofReal r) :
    ENNReal.ofReal (1 - r) ≤ P.toOuterMeasure A := by
  have h1 := toOuterMeasure_add_compl P A
  rw [ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one, tsub_le_iff_right, ← h1]
  exact add_le_add le_rfl h

/-- `ln(2n(1 + n²/2)) ≤ π ln n` for `n ≥ 8`. -/
lemma log_le_pi_log {N : ℝ} (hN : 8 ≤ N) :
    Real.log (2 * N * (1 + 1 / (2 / N ^ 2))) ≤ Real.pi * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hlog8 : 2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos 1
    nlinarith
  have heq : 2 * N * (1 + 1 / (2 / N ^ 2)) = N ^ 3 * (1 + 2 / N ^ 2) := by
    field_simp; ring
  rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hl : Real.log (1 + 2 / N ^ 2) ≤ 2 / N ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / N ^ 2 by positivity); linarith
  have h64 : 2 / N ^ 2 ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpi := Real.pi_gt_d2
  push_cast
  nlinarith

/-- `η_{1/5}(ℤ^n) ≤ σ` once `σ ≥ √(n ln n)`, `n ≥ 8`. -/
lemma dualTail_Z_le {σ : ℝ} (hn8 : 8 ≤ n) (hσ : 0 < σ) (hσn : Real.sqrt (n * Real.log n) ≤ σ) :
    dualTail (q := 1) (N := n) σ ⊤ ≤ 1 / 5 := by
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  refine lemma2_1_dual (q := 1) hσ (by norm_num) one_pos ⊤ ?_ ?_
  · intro w _ hw0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    refine ⟨i, ?_⟩
    have : (1 : ℤ) ≤ |w i| := Int.one_le_abs hi
    simp only [Nat.cast_one, mul_one]
    exact_mod_cast this
  · rw [div_one]
    refine le_trans (Real.sqrt_le_sqrt ?_) hσn
    have hlogn : 2 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 := Real.exp_pos 1
      nlinarith
    have h12 : Real.log (2 * (n : ℝ) * (1 + 1 / (1 / 5))) = Real.log 12 + Real.log n := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; norm_num; ring
    have hl12 : Real.log 12 ≤ 2 * Real.log n := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by norm_num) (by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith)
    rw [h12, div_le_iff₀ Real.pi_pos]
    have hpi := Real.pi_gt_three
    have h8 : 8 * Real.log n ≤ n * Real.log n := mul_le_mul_of_nonneg_right hN (by linarith)
    have h3 : n * Real.log n * 3 ≤ n * Real.log n * Real.pi :=
      mul_le_mul_of_nonneg_left hpi.le (by positivity)
    linarith

/-- Lemma 2.3 for `c = 0`, `δ = 1/5`: `Pr[‖b‖ ≥ √n σ] ≤ (3/2)·2^{−n}`. -/
lemma tail_le {σ : ℝ} (hn8 : 8 ≤ n) (hσ : 0 < σ) (hσn : Real.sqrt (n * Real.log n) ≤ σ) :
    (dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure {b | ¬ l2 b < Real.sqrt n * σ}
      ≤ ENNReal.ofReal (3 / 2 * (1 / 2) ^ n) := by
  classical
  have h := lemma2_3_dgauss hσ (by norm_num : (1 / 5 : ℝ) < 1) (dualTail_Z_le hn8 hσ hσn) 0
  have hc : (1 + 1 / 5 : ℝ) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hc] at h
  refine le_trans (le_of_eq ?_) h
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun b => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero]
  congr 1
  rw [not_lt, l2, Real.le_sqrt (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

/-! ### Norm estimates -/

lemma l2_add_le (a b : Fin n → ℤ) : l2 (a + b) ≤ l2 a + l2 b := by
  rw [← norm_toE, ← norm_toE, ← norm_toE]
  have : toE (a + b) = toE a + toE b := by
    refine PiLp.ext fun j => ?_; simp [toE]
  rw [this]; exact norm_add_le _ _

lemma l2_oneVec : l2 (oneVec : Fin n → ℤ) = 1 := by
  rw [l2, Finset.sum_eq_single 0]
  · simp [oneVec]
  · intro i _ hi; simp [oneVec, hi]
  · simp

lemma one_le_l2 {p : Fin n → ℤ} (hp : p ≠ 0) : 1 ≤ l2 p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  rw [l2, Real.one_le_sqrt]
  calc (1 : ℝ) ≤ ((p i : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ |p i| := Int.one_le_abs hi
        have h' : (1 : ℝ) ≤ |((p i : ℤ) : ℝ)| := by exact_mod_cast this
        nlinarith [sq_abs ((p i : ℤ) : ℝ)]
    _ ≤ ∑ j, ((p j : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((p j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)

/-- `‖p·f′ + 1‖ ≤ ‖p‖₁·‖f′‖ + 1`. -/
lemma l2_keyF_le (p f' : Fin n → ℤ) :
    l2 (keyF p f') ≤ (∑ i, |((p i : ℤ) : ℝ)|) * l2 f' + 1 := by
  rw [keyF]
  refine (l2_add_le _ _).trans ?_
  rw [l2_oneVec]
  exact add_le_add (l2_negConv_le p f') le_rfl

/-! ### Lemma 3.6 -/

lemma ne_zero_of_isUnit_redHom {p : Fin n → ℤ} (hp : IsUnit (redHom q n p)) : p ≠ 0 := by
  rintro rfl
  rw [map_zero] at hp
  obtain ⟨u, hu⟩ := hp
  have h : redHom q n 0 = redHom q n oneVec := by
    have h10 : (1 : Rq q n) = 0 := by rw [← u.mul_inv, hu, zero_mul]
    rw [map_zero, redHom_oneVec]; exact h10.symm
  have h1 := congrArg (fun x => coeff x 0) h
  simp only [coeff_redHom, oneVec, Pi.zero_apply, Pi.single_eq_same, Int.cast_zero,
    Int.cast_one] at h1
  exact zero_ne_one h1

/-- The probability bound of [SS11, Lemma 3.6] for any "good" event on `(f, g)` that holds when
`‖f′‖, ‖g‖ < √n σ`. -/
theorem keyGen_bad_le (hirr : Irreducible (negacyclicPoly ℚ n)) (hn8 : 8 ≤ n) (hq : 8 * n ≤ q)
    {σ : ℝ} (hσ : 0 < σ)
    (hσB : Real.sqrt (n * Real.log n) * (q : ℝ) ^ (1 / (F.k : ℝ)) ≤ σ)
    (p : Fin n → ℤ) (hp : IsUnit (redHom q n p))
    (Good : (Fin n → ℤ) × (Fin n → ℤ) → Prop)
    (hGood : ∀ f' g, l2 f' < Real.sqrt n * σ → l2 g < Real.sqrt n * σ → Good (keyF p f', g)) :
    (keyGenFG hσ q p).toOuterMeasure {fg | ¬ Good fg}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 3)) := by
  classical
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hq1 := one_lt_q (q := q)
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hqk : 1 ≤ (q : ℝ) ^ (1 / (F.k : ℝ)) := Real.one_le_rpow hq1.le (by positivity)
  have hσn : Real.sqrt (n * Real.log n) ≤ σ :=
    le_trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hqk) hσB
  -- Lemma 3.5 with `δ = 2/n²`
  set δ : ℝ := 2 / (n : ℝ) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hσB' : Real.sqrt (n * Real.log (2 * (n : ℝ) * (1 + 1 / δ)) / Real.pi) *
      (q : ℝ) ^ (1 / (F.k : ℝ)) ≤ σ := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)) hσB
    rw [div_le_iff₀ Real.pi_pos]
    have := mul_le_mul_of_nonneg_left (log_le_pi_log hN) hn0.le
    rw [← hδdef] at this
    linarith
  have hrej : F.k * ((q : ℝ) ^ (-((n : ℝ) / F.k)) + 2 * δ) ≤ 5 / 8 := by
    refine (lemma3_5_le_n F hδ.le).trans ?_
    have hqn : (8 : ℝ) * n ≤ q := by exact_mod_cast hq
    have h1 : (n : ℝ) * (q : ℝ) ^ (-1 : ℝ) ≤ 1 / 8 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
    have h2 : (n : ℝ) * (2 * δ) ≤ 1 / 2 := by
      rw [hδdef]; field_simp; nlinarith
    nlinarith
  have hrej0 : 0 ≤ F.k * ((q : ℝ) ^ (-((n : ℝ) / F.k)) + 2 * δ) := by positivity
  -- acceptance probabilities `≥ 3/8`
  have haccF : ENNReal.ofReal (3 / 8) ≤ (dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure (accF q p) := by
    have h := lemma3_5 F hirr hσ hδ hδ2 hσB' 0 1 (redHom q n p) hp
    have hset : {f | ¬ IsUnit (redHom q n p * redHom q n f + 1)} = (accF q p)ᶜ := by
      ext f; simp [accF, redHom_keyF]
    rw [hset] at h
    have := le_toOuterMeasure_of_compl _ _ (by norm_num)
      (h.trans (ENNReal.ofReal_le_ofReal hrej))
    norm_num at this ⊢; exact this
  have haccG : ENNReal.ofReal (3 / 8) ≤ (dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure (accG q n) := by
    have h := lemma3_5 F hirr hσ hδ hδ2 hσB' 0 0 1 isUnit_one
    have hset : {f | ¬ IsUnit (1 * redHom q n f + 0)} = (accG q n)ᶜ := by
      ext f; simp [accG]
    rw [hset] at h
    have := le_toOuterMeasure_of_compl _ _ (by norm_num)
      (h.trans (ENNReal.ofReal_le_ofReal hrej))
    norm_num at this ⊢; exact this
  -- tails under rejection
  set E := {b : Fin n → ℤ | ¬ l2 b < Real.sqrt n * σ}
  have htail := tail_le hn8 hσ hσn
  have hcond : ∀ (A : Set (Fin n → ℤ)) (hA : ∃ a ∈ A, a ∈ (dgauss hσ 0).support),
      ENNReal.ofReal (3 / 8) ≤ (dgauss hσ (0 : Fin n → ℝ)).toOuterMeasure A →
      ((dgauss hσ 0).filter A hA).toOuterMeasure E ≤ ENNReal.ofReal (4 * (1 / 2) ^ n) := by
    intro A hA hacc
    refine (toOuterMeasure_filter_le _ A hA E).trans ?_
    refine (ENNReal.div_le_div htail hacc).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; ring
  have hF := hcond _ (accF_nonempty hσ p) haccF
  have hG := hcond _ (accG_nonempty hσ) haccG
  -- union bound over the two samples
  set P := (dgauss hσ (0 : Fin n → ℝ)).filter (accF q p) (accF_nonempty hσ p)
  set Q := (dgauss hσ (0 : Fin n → ℝ)).filter (accG q n) (accG_nonempty hσ)
  have hinner : ∀ f', (Q.map fun g => (keyF p f', g)).toOuterMeasure {fg | ¬ Good fg}
      ≤ E.indicator 1 f' + Q.toOuterMeasure E := by
    intro f'
    by_cases hf : f' ∈ E
    · rw [Set.indicator_of_mem hf, Pi.one_apply]
      refine le_trans ?_ le_self_add
      rw [← PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ |>.mpr (Set.subset_univ _)]
      exact PMF.toOuterMeasure_mono _ Set.inter_subset_left |>.trans (le_of_eq rfl) |>.trans
        (by exact (PMF.toOuterMeasure _).mono (Set.subset_univ _))
    · rw [Set.indicator_of_notMem hf, zero_add, PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure _).mono fun g hg => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hg
      by_contra hgE
      simp only [E, Set.mem_ofPred_eq, not_not] at hf hgE
      exact hg (hGood f' g hf hgE)
  have hbind : (keyGenFG hσ q p).toOuterMeasure {fg | ¬ Good fg}
      ≤ P.toOuterMeasure E + Q.toOuterMeasure E := by
    rw [keyGenFG, PMF.toOuterMeasure_bind_apply]
    calc ∑' f', P f' * (Q.map fun g => (keyF p f', g)).toOuterMeasure {fg | ¬ Good fg}
        ≤ ∑' f', P f' * (E.indicator 1 f' + Q.toOuterMeasure E) :=
          tsum_le_tsum fun f' => by gcongr; exact hinner f'
      _ = P.toOuterMeasure E + Q.toOuterMeasure E := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
  refine hbind.trans ((add_le_add hF hG).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div_pow]
  norm_num
  ring

/-- **Lemma 3.6** ([SS11]). With probability `≥ 1 − 2^{−n+3}` over [SS11, Fig. 1],
`‖f‖ ≤ 2n‖p‖σ` and `‖g‖ ≤ √n σ`. -/
theorem lemma3_6 (hirr : Irreducible (negacyclicPoly ℚ n)) (hn8 : 8 ≤ n) (hq : 8 * n ≤ q)
    {σ : ℝ} (hσ : 0 < σ)
    (hσB : Real.sqrt (n * Real.log n) * (q : ℝ) ^ (1 / (F.k : ℝ)) ≤ σ)
    (p : Fin n → ℤ) (hp : IsUnit (redHom q n p)) :
    (keyGenFG hσ q p).toOuterMeasure
        {fg | ¬ (l2 fg.1 ≤ 2 * n * l2 p * σ ∧ l2 fg.2 ≤ Real.sqrt n * σ)}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 3)) := by
  refine keyGen_bad_le F hirr hn8 hq hσ hσB p hp _ fun f' g hf hg => ⟨?_, hg.le⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp0 : p ≠ 0 := ne_zero_of_isUnit_redHom hp
  have hq1 := one_lt_q (q := q)
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hσ1 : 1 ≤ σ := by
    refine le_trans ?_ hσB
    have h1 : 1 ≤ Real.sqrt (n * Real.log n) := by
      rw [Real.one_le_sqrt]
      have : 2 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have h1 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h3 := Real.exp_pos 1
        have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
        nlinarith
      nlinarith
    have h2 : 1 ≤ (q : ℝ) ^ (1 / (F.k : ℝ)) := Real.one_le_rpow hq1.le (by positivity)
    nlinarith
  have hl1 := one_le_l2 hp0
  have hsn := Real.sqrt_nonneg (n : ℝ)
  calc l2 (keyF p f') ≤ (∑ i, |((p i : ℤ) : ℝ)|) * l2 f' + 1 := l2_keyF_le p f'
    _ ≤ (Real.sqrt n * l2 p) * (Real.sqrt n * σ) + 1 := by
        have := mul_le_mul (sum_abs_le_sqrt_mul_l2 p) hf.le (l2_nonneg _) (by positivity)
        linarith
    _ = n * l2 p * σ + 1 := by
        rw [show Real.sqrt n * l2 p * (Real.sqrt n * σ) = Real.sqrt n * Real.sqrt n * l2 p * σ by
          ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ 2 * n * l2 p * σ := by
        have h1 := mul_le_mul hn1 hl1 zero_le_one (by linarith)
        have h2 := mul_le_mul h1 hσ1 zero_le_one (by positivity)
        norm_num at h2
        linarith

/-- **Lemma 3.6, `deg p ≤ 1`** ([SS11]). With probability `≥ 1 − 2^{−n+3}`, `‖f‖ ≤ 4√n‖p‖σ`. -/
theorem lemma3_6_deg_le_one (hirr : Irreducible (negacyclicPoly ℚ n)) (hn8 : 8 ≤ n)
    (hq : 8 * n ≤ q) {σ : ℝ} (hσ : 0 < σ)
    (hσB : Real.sqrt (n * Real.log n) * (q : ℝ) ^ (1 / (F.k : ℝ)) ≤ σ)
    (p : Fin n → ℤ) (hp : IsUnit (redHom q n p)) (hdeg : ∀ i : Fin n, 2 ≤ (i : ℕ) → p i = 0) :
    (keyGenFG hσ q p).toOuterMeasure {fg | ¬ (l2 fg.1 ≤ 4 * Real.sqrt n * l2 p * σ)}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ) + 3)) := by
  refine keyGen_bad_le F hirr hn8 hq hσ hσB p hp _ fun f' g hf _ => ?_
  have hp0 : p ≠ 0 := ne_zero_of_isUnit_redHom hp
  have hq1 := one_lt_q (q := q)
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hσ1 : 1 ≤ σ := by
    refine le_trans ?_ hσB
    have h1 : 1 ≤ Real.sqrt (n * Real.log n) := by
      rw [Real.one_le_sqrt]
      have : 2 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have h1 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h3 := Real.exp_pos 1
        nlinarith
      nlinarith
    have h2 : 1 ≤ (q : ℝ) ^ (1 / (F.k : ℝ)) := Real.one_le_rpow hq1.le (by positivity)
    nlinarith
  have hl1 := one_le_l2 hp0
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hx : 1 ≤ Real.sqrt n * l2 p * σ := by
    have := mul_le_mul hsn1 hl1 zero_le_one (by linarith)
    have := mul_le_mul this hσ1 zero_le_one (by positivity)
    linarith
  calc l2 (keyF p f') ≤ (∑ i, |((p i : ℤ) : ℝ)|) * l2 f' + 1 := l2_keyF_le p f'
    _ ≤ (Real.sqrt 2 * l2 p) * (Real.sqrt n * σ) + 1 := by
        have := mul_le_mul (sum_abs_le_sqrt_two_mul_l2 p hdeg) hf.le (l2_nonneg _) (by positivity)
        linarith
    _ ≤ 4 * Real.sqrt n * l2 p * σ := by
        have hpos : 0 ≤ Real.sqrt n * l2 p * σ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hs2 hpos]

end FheSchemes.NTRU.Regularity
