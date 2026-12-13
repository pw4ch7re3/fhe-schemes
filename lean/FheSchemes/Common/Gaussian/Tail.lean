/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.SmoothingBound

/-!
# The Euclidean tail of a lattice Gaussian ([SS11, Lemma 2.3])

**[SS11, Lemma 2.3]** ([MR04, Lemma 4.4]). "For any full-rank lattice `L ⊆ ℝⁿ`, `c ∈ ℝⁿ`,
`δ ∈ (0, 1)` and `σ ≥ η_δ(L)`, we have `Pr_{b ← D_{L,σ,c}}[‖b‖ ≥ σ√n] ≤ (1+δ)/(1−δ)·2^{−n}`."

**Finding.** As written (`‖b‖`) the statement is false for centers far from the origin:
[MR04, Lemma 4.4] bounds `Pr[‖b − c‖ > σ√n]`. `lemma2_3` proves the corrected statement
(`‖b − c‖ ≥ σ√n`) for `q`-ary lattices, and `lemma2_3_as_stated_false` refutes the stated one for
`L = ℤ²`, `σ = 1`, `δ = 1/4`, `c = (3, 0)`: there `σ ≥ η_δ(ℤ²)`, the stated bound is `5/12`,
and `Pr[‖b‖ ≥ √2] ≥ 7/12`. The uses in [SS11] (Lemma 3.6, §4) take `c = 0`, where the two
statements agree.

The proof is Banaszczyk's ([Ban93, Lemma 1.5], as in [MR04]) with the scaling factor `t = 2`:
`ρ_σ(x) ≤ e^{−3πn/4}·ρ_{2σ}(x)` when `‖x‖ ≥ σ√n`, and `ρ_{2σ}(L + v) ≤ 2ⁿ·ρ_σ(L)`
(`cosetLatSum_scale_le`, by Poisson summation); `4e^{−3π/4} ≤ 1`. The last step is
`ρ_σ(L) ≤ (1+δ)/(1−δ)·ρ_σ(L − c)` ([SS11, Lemma 2.2]).
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real

variable {q N : ℕ} [NeZero q]

lemma rho_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : Fin N → ℝ) : rho s x ≤ rho t x := by
  rw [rho, rho, Real.exp_le_exp]
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hs.le hst 2)

open Classical in
/-- **Lemma** ([Ban93, Lemma 1.5]; scaling): for `t ≥ 1`, `ρ_{tσ}(L_H + v) ≤ tⁿ·ρ_σ(L_H)`. -/
theorem cosetLatSum_scale_le {σ t : ℝ} (hσ : 0 < σ) (ht : 1 ≤ t)
    (H : AddSubgroup (Fin N → ZMod q)) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    cosetLatSum (t * σ) H g u ≤ t ^ N * cosetLatSum σ H 0 0 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have htσ : 0 < t * σ := by positivity
  refine (cosetLatSum_le_series htσ H g u).trans ?_
  rw [cosetLatSum_zero_eq hσ H, mul_div_assoc, mul_pow]
  have hsum : ∀ s : ℝ, 0 < s → Summable fun w : Fin N → ℤ =>
      if modq w ∈ perp H then rho (q / s) (fun i => (w i : ℝ)) else 0 := fun s hs =>
    (summable_rho_qs (q := q) (N := N) hs).of_nonneg_of_le
      (fun w => by split_ifs <;> simp [(rho_pos _ _).le])
      (fun w => by split_ifs <;> simp [(rho_pos _ _).le])
  have hsig : (∑' w : Fin N → ℤ, if modq w ∈ perp H then rho (q / (t * σ)) (fun i => (w i : ℝ))
      else 0) ≤ ∑' w : Fin N → ℤ, if modq w ∈ perp H then rho (q / σ) (fun i => (w i : ℝ))
      else 0 := by
    refine Summable.tsum_le_tsum (fun w => ?_) (hsum _ htσ) (hsum _ hσ)
    split_ifs
    · exact rho_mono (div_pos hq htσ)
        (div_le_div_of_nonneg_left hq.le hσ (le_mul_of_one_le_left hσ.le ht)) _
    · exact le_rfl
  have hk : (0 : ℝ) ≤ t ^ N * (σ / q) ^ N * Nat.card H := by
    have : (0 : ℝ) ≤ t := by linarith
    positivity
  calc t ^ N * (σ / q) ^ N * Nat.card H * _ ≤ t ^ N * (σ / q) ^ N * Nat.card H * _ :=
        mul_le_mul_of_nonneg_left hsig hk
    _ = _ := by ring

/-- `ρ_σ(x) ≤ e^{−3πN/4}·ρ_{2σ}(x)` when `‖x‖² ≥ σ²N`. -/
lemma rho_le_of_norm_ge {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (hx : σ ^ 2 * N ≤ ∑ i, x i ^ 2) :
    rho σ x ≤ Real.exp (-(3 * π * N / 4)) * rho (2 * σ) x := by
  rw [rho, rho, ← Real.exp_add, Real.exp_le_exp]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have : (∑ i, x i ^ 2) / σ ^ 2 ≥ N := by rw [ge_iff_le, le_div_iff₀ hσ2]; linarith
  have e1 : -π * (∑ i, x i ^ 2) / σ ^ 2 = -π * ((∑ i, x i ^ 2) / σ ^ 2) := by ring
  have e2 : -π * (∑ i, x i ^ 2) / (2 * σ) ^ 2 = -π * ((∑ i, x i ^ 2) / σ ^ 2) / 4 := by
    field_simp; ring
  rw [e1, e2]
  nlinarith [Real.pi_pos]

/-- `4·e^{−3π/4} ≤ 1`, hence `e^{−3πN/4}·2^N ≤ 2^{−N}`. -/
lemma exp_mul_two_pow_le (N : ℕ) :
    Real.exp (-(3 * π * N / 4)) * 2 ^ N ≤ (1 / 2) ^ N := by
  have h4 : 4 ≤ Real.exp (3 * π / 4) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 3 * π / 4) (by positivity)
    nlinarith [Real.pi_gt_three]
  have hN : Real.exp (-(3 * π * N / 4)) = (Real.exp (3 * π / 4))⁻¹ ^ N := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [hN, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

open Classical in
/-- **Lemma** ([SS11, Lemma 2.3] corrected = [MR04, Lemma 4.4], for `q`-ary lattices):
`ρ_σ({x ∈ L_H : ‖x − c‖ ≥ σ√N} − c) ≤ (1+δ)/(1−δ)·2^{−N}·ρ_σ(L_H − c)` for `σ ≥ η_δ(L_H)`,
i.e. `Pr_{b ← D_{L_H,σ,c}}[‖b − c‖ ≥ σ√N] ≤ (1+δ)/(1−δ)·2^{−N}`. -/
theorem lemma2_3 {σ δ : ℝ} (hσ : 0 < σ) (hδ1 : δ < 1) (H : AddSubgroup (Fin N → ZMod q))
    (hδ : dualTail σ H ≤ δ) (c : Fin N → ℝ) :
    ∑' x, (if modq x ∈ H ∧ σ ^ 2 * N ≤ ∑ i, ((x i : ℝ) - c i) ^ 2 then gw σ c x else 0)
      ≤ (1 + δ) / (1 - δ) * (1 / 2) ^ N * ∑' x, (if modq x ∈ H then gw σ c x else 0) := by
  have hδ0 : 0 ≤ δ := (dualTail_nonneg σ H).trans hδ
  set E := Real.exp (-(3 * π * N / 4))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h2σ : 0 < 2 * σ := by positivity
  have hpt : ∀ x : Fin N → ℤ,
      (if modq x ∈ H ∧ σ ^ 2 * N ≤ ∑ i, ((x i : ℝ) - c i) ^ 2 then gw σ c x else 0)
        ≤ E * (if modq x ∈ H then gw (2 * σ) c x else 0) := by
    intro x
    by_cases h : modq x ∈ H ∧ σ ^ 2 * N ≤ ∑ i, ((x i : ℝ) - c i) ^ 2
    · simp only [eq_true h.1, eq_true h.2, and_self, ite_true, gw]
      exact rho_le_of_norm_ge hσ _ h.2
    · simp only [h, ↓reduceIte]
      split_ifs <;> simp [mul_nonneg hE (gw_pos _ c x).le]
  have hR := (lemma2_2_ratio hσ H hδ 0 (fun i => -c i)).1
  have h0 := cosetLatSum_pos hσ H 0 0
  have hc := cosetLatSum_pos hσ H 0 (fun i => -c i)
  have hR' : cosetLatSum σ H 0 0 ≤ (1 + δ) / (1 - δ) * cosetLatSum σ H 0 (fun i => -c i) := by
    rw [le_div_iff₀ h0, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hR
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  calc _ ≤ ∑' x, E * (if modq x ∈ H then gw (2 * σ) c x else 0) :=
        Summable.tsum_le_tsum hpt (summable_lat hσ _ c) ((summable_lat h2σ _ c).mul_left E)
    _ = E * cosetLatSum (2 * σ) H 0 (fun i => -c i) := by
        rw [tsum_mul_left, tsum_lat_eq h2σ]
    _ ≤ E * (2 ^ N * cosetLatSum σ H 0 0) :=
        mul_le_mul_of_nonneg_left (cosetLatSum_scale_le hσ (by norm_num) H 0 _) hE
    _ ≤ E * (2 ^ N * ((1 + δ) / (1 - δ) * cosetLatSum σ H 0 (fun i => -c i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (by positivity)) hE
    _ = (E * 2 ^ N) * ((1 + δ) / (1 - δ)) * cosetLatSum σ H 0 (fun i => -c i) := by ring
    _ ≤ (1 / 2) ^ N * ((1 + δ) / (1 - δ)) * cosetLatSum σ H 0 (fun i => -c i) := by
        have hk : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (exp_mul_two_pow_le N) hk) hc.le
    _ = _ := by rw [tsum_lat_eq hσ]; ring

open Classical in
/-- **Lemma** ([SS11, Lemma 2.3] corrected, for `D_{ℤ^N,σ,c}`). With `ℤ^N = L_⊤` for `q = 1`,
`σ ≥ η_δ(ℤ^N)` is `dualTail (q := 1) σ ⊤ ≤ δ`, and
`Pr_{b ← D_{ℤ^N,σ,c}}[‖b − c‖ ≥ σ√N] ≤ (1+δ)/(1−δ)·2^{−N}`. -/
theorem lemma2_3_dgauss {σ δ : ℝ} (hσ : 0 < σ) (hδ1 : δ < 1)
    (hδ : dualTail (q := 1) (N := N) σ ⊤ ≤ δ) (c : Fin N → ℝ) :
    ∑' b, (if σ ^ 2 * N ≤ ∑ i, ((b i : ℝ) - c i) ^ 2 then dgauss hσ c b else 0)
      ≤ ENNReal.ofReal ((1 + δ) / (1 - δ) * (1 / 2) ^ N) := by
  have h := lemma2_3 (q := 1) hσ hδ1 ⊤ hδ c
  simp only [AddSubgroup.mem_top, true_and, ↓reduceIte] at h
  have hZ := gwTotal_pos hσ c
  have hterm : ∀ b : Fin N → ℤ,
      (if σ ^ 2 * N ≤ ∑ i, ((b i : ℝ) - c i) ^ 2 then dgauss hσ c b else 0)
        = ENNReal.ofReal ((if σ ^ 2 * N ≤ ∑ i, ((b i : ℝ) - c i) ^ 2 then gw σ c b else 0)
          / gwTotal σ c) := fun b => by
    split_ifs <;> simp [dgauss_apply]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    rw [tsum_div_const, div_le_iff₀ hZ]
    exact h
  · intro b; split_ifs <;> simp [div_nonneg (gw_pos σ c b).le hZ.le]
  · exact ((summable_lat hσ (fun b => σ ^ 2 * N ≤ ∑ i, ((b i : ℝ) - c i) ^ 2) c).div_const
      _)

/-- `η_{1/4}(ℤ²) ≤ 1`: `ρ_1(ℤ² \ 0) ≤ 1/4` (by [SS11, Lemma 2.1], `λ₁^∞(ℤ²) = 1`,
`ln 20 ≤ π`). -/
lemma dualTail_Z2 : dualTail (q := 1) (N := 2) 1 ⊤ ≤ 1 / 4 := by
  refine lemma2_1_dual (q := 1) one_pos (by norm_num) one_pos ⊤ (fun w _ hw => ?_) ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine ⟨i, ?_⟩
    have : (1 : ℤ) ≤ |w i| := Int.one_le_abs hi
    push_cast; simpa using (show ((1 : ℤ) : ℝ) ≤ ((|w i| : ℤ) : ℝ) by exact_mod_cast this)
  · rw [div_one, Real.sqrt_le_one]
    have h20 : (20 : ℝ) ≤ Real.exp π := by
      have h1 := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := pow_lt_pow_left₀ h1 (by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
      have : (20 : ℝ) ≤ Real.exp 3 := by rw [h3]; norm_num at h4; linarith
      exact this.trans (Real.exp_le_exp.mpr Real.pi_gt_three.le)
    rw [div_le_one Real.pi_pos]
    have : Real.log (2 * (2 : ℕ) * (1 + 1 / (1 / 4))) = Real.log 20 := by norm_num
    rw [this, ← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h20

open Classical in
/-- **Counterexample** to [SS11, Lemma 2.3] as stated (`‖b‖` instead of `‖b − c‖`):
`L = ℤ²`, `σ = 1 ≥ η_{1/4}(ℤ²)`, `c = (3, 0)`. The stated bound is `(1+δ)/(1−δ)·2^{−2} = 5/12`,
but `Pr[‖b‖ ≥ σ√2] > 5/12`. -/
theorem lemma2_3_as_stated_false :
    ENNReal.ofReal ((1 + 1 / 4) / (1 - 1 / 4) * (1 / 2) ^ 2)
      < ∑' b : Fin 2 → ℤ, (if (1 : ℝ) ^ 2 * 2 ≤ ∑ i, ((b i : ℝ)) ^ 2
          then dgauss one_pos ![3, 0] b else 0) := by
  set D := dgauss (N := 2) one_pos ![3, 0]
  set P : (Fin 2 → ℤ) → Prop := fun b => (1 : ℝ) ^ 2 * 2 ≤ ∑ i, ((b i : ℝ)) ^ 2
  -- the complement event lies in the corrected tail event
  have hcorr := lemma2_3_dgauss (N := 2) one_pos (by norm_num) dualTail_Z2 ![3, 0]
  have hsub : ∑' b, (if ¬ P b then D b else 0)
      ≤ ∑' b, (if (1 : ℝ) ^ 2 * (2 : ℕ) ≤ ∑ i, ((b i : ℝ) - (![3, 0] : Fin 2 → ℝ) i) ^ 2
          then D b else 0) := by
    refine tsum_le_tsum fun b => ?_
    by_cases hb : P b
    · simp [hb]
    · have this : (2 : ℝ) ≤ ((b 0 : ℝ) - 3) ^ 2 + (b 1 : ℝ) ^ 2 := by
        simp only [P, Fin.sum_univ_two, not_le] at hb
        have h0 : ((b 0 : ℝ)) ^ 2 < 2 := by nlinarith [sq_nonneg ((b 1 : ℝ))]
        have h0' : (b 0) ^ 2 < 2 := by exact_mod_cast h0
        have hb0 : b 0 ≤ 1 := by nlinarith
        have hb0m : -1 ≤ b 0 := by nlinarith
        have hb0' : ((b 0 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hb0
        have hb0m' : (-1 : ℝ) ≤ ((b 0 : ℤ) : ℝ) := by exact_mod_cast hb0m
        nlinarith [sq_nonneg ((b 1 : ℝ))]
      simp [hb, this]
  have htot : ∑' b, (if P b then D b else 0) + ∑' b, (if ¬ P b then D b else 0) = 1 := by
    rw [← tsum_add, ← D.tsum_coe]
    exact tsum_congr fun b => by by_cases hb : P b <;> simp [hb]
  have hA : ∑' b, (if ¬ P b then D b else 0) ≤ ENNReal.ofReal (5 / 12) := by
    refine hsub.trans (hcorr.trans (le_of_eq ?_)); norm_num
  have hlhs : ENNReal.ofReal ((1 + 1 / 4) / (1 - 1 / 4) * (1 / 2) ^ 2) = ENNReal.ofReal (5 / 12) := by
    norm_num
  rw [hlhs]
  by_contra hcon
  push Not at hcon
  have : (1 : ENNReal) ≤ ENNReal.ofReal (5 / 12) + ENNReal.ofReal (5 / 12) := by
    rw [← htot]; exact add_le_add hcon hA
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

end FheSchemes.Gaussian
