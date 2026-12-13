/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWEtoAGCD.Lemma2
import FheSchemes.Common.Probability.RoundGauss
import FheSchemes.Lattice.ApproxGCD.Decision

/-!
# From ZDLWE to AGCD ([CS15, §2.3, Lemma 3])

"Given an input sample `y` for `ZDLWE_{D≤β}`, the reduction produces an input sample `x` for
`AGCD_{D_ℤ,≤α}`, as follows: Set `x = [⌊Xy⌉]_X`." ([CS15, proof of Lemma 3])

With `y ∈ 𝕋` lifted to `(0, 1]`, `lemma3Map X y = ⌊X·y⌉ mod X ∈ ℤ ∩ [0, X)`.

* `lemma3_unif`: `U(𝕋)` is sent exactly to `U(ℤ ∩ [0, X))`.
* `lemma3_close`: for `y ← A^{ZDLWE}_{D_τ}(n)` (`n ≥ 1`) the output is close to
  `A^{AGCD}_{X,⌊D_{Xτ/n}⌉}(p)` with `p = ⌊X/n⌉`, up to `n²/(2Xτ)` (the drift `k(X/n − p)` of the
  rounding, via `abs_integral_gaussD_shift_le`), the boundary term `3/n + τ²/(2π(1 − n/X)²)`, and
  `n/(2X) + 1/n` (the number of quotients).

## The boundary gap

An AGCD sample `qp + r` with `q = 0` and `r < 0` is negative, which happens with probability
about `1/(2⌈X/p⌉) ≈ 1/(2n)`, while the reduction's output always lies in `[0, X)`
(`agcd_neg_gap`). The paper's bound `O(B²/(Xβ)) + O(B/X)` therefore misses a term `Θ(1/n)`, and
the corrected lemma needs `δB ≥ Ω(m/ε₁)`. The noise must also satisfy `τ ≤ O(√(ε₁/m))` so that
`|r| < p` (the paper's "`α, β ∈ (0, 1)`").
-/

namespace FheSchemes.LWEtoAGCD

open MeasureTheory Set

lemma liftT_modOne_eq (t : ℝ) : ∃ j : ℤ, liftT (modOne t) = t + j := by
  have h := modOne_liftT (modOne t)
  unfold modOne at h ⊢
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  push_cast; linarith

/-- **Definition** (the per-sample map of [CS15, Lemma 3]): `y ↦ ⌊X·y⌉ mod X`, `y ∈ (0, 1]`. -/
noncomputable def lemma3Map (X : ℕ) (y : Torus) : ℤ := round ((X : ℝ) * liftT y) % (X : ℤ)

lemma measurable_lemma3Map (X : ℕ) : Measurable (lemma3Map X) :=
  (measurable_of_countable (fun z : ℤ => z % (X : ℤ))).comp
    (measurable_round.comp (measurable_const.mul measurable_liftT))

lemma lemma3Map_modOne (X : ℕ) (t : ℝ) : lemma3Map X (modOne t) = round ((X : ℝ) * t) % (X : ℤ) := by
  obtain ⟨j, hj⟩ := liftT_modOne_eq t
  rw [lemma3Map, hj, mul_add, show (X : ℝ) * j = ((X * j : ℤ) : ℝ) by push_cast; ring,
    round_add_intCast, Int.add_mul_emod_self_left]

/-- **Theorem** ([CS15, proof of Lemma 3]: "If `y` is uniformly distributed over `𝕋`, then so is
`x` over `ℤ ∩ [0, X)`"). -/
theorem lemma3_unif (X : ℕ) [NeZero X] : (volume : Measure Torus).map (lemma3Map X) = unifZ X := by
  have : IsProbabilityMeasure ((volume : Measure Torus).map (lemma3Map X)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lemma3Map X).aemeasurable).2 inferInstance
  have hX0 : (X : ℝ) ≠ 0 := by simp [NeZero.ne X]
  refine measure_eq_of_integral fun g hg hg1 => ?_
  rw [integral_map (measurable_lemma3Map X).aemeasurable hg.aestronglyMeasurable, integral_torus,
    integral_unifZ]
  simp_rw [lemma3Map_modOne]
  set G : ℝ → ℝ := fun t => g (round t % (X : ℤ)) with hG
  have h1 := intervalIntegral.integral_comp_mul_left G hX0 (a := 0) (b := 1)
  simp only [hG, mul_zero, mul_one] at h1
  rw [h1]
  have hGm : Measurable G :=
    hg.comp ((measurable_of_countable (fun z : ℤ => z % (X : ℤ))).comp measurable_round)
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => by
    have h : ∀ S : Set ℝ, volume S ≠ ⊤ → IntegrableOn G S := fun S hS =>
      Measure.integrableOn_of_bounded hS hGm.aestronglyMeasurable (M := 1)
        (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hg1 _)
    exact ⟨h _ (by simp), h _ (by simp)⟩
  have hper : Function.Periodic G X := fun t => by
    simp only [hG]
    rw [show t + (X : ℝ) = t + ((X : ℤ) : ℝ) by push_cast; ring, round_add_intCast]
    simp
  have h2 := hper.intervalIntegral_add_eq 0 (-1 / 2)
  rw [zero_add] at h2
  rw [show (fun t => g (round t % (X : ℤ))) = G from rfl, h2]
  have hsplit : ∫ t in (-1 / 2 : ℝ)..(-1 / 2 + X), G t =
      ∑ k ∈ Finset.range X, ∫ t in ((k : ℝ) - 1 / 2)..(((k + 1 : ℕ) : ℝ) - 1 / 2), G t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) - 1 / 2)
      (fun k _ => hGi _ _)]
    congr 1 <;> push_cast <;> ring
  rw [hsplit, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inv_mul_eq_div]
  congr 1
  have h3 := intervalIntegral.integral_comp_add_right G (a := -1 / 2) (b := 1 / 2) (k : ℝ)
  rw [show (-1 / 2 : ℝ) + k = k - 1 / 2 by ring,
    show (1 / 2 : ℝ) + k = ((k + 1 : ℕ) : ℝ) - 1 / 2 by push_cast; ring] at h3
  rw [← h3]
  have hae : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ uIoc (-1 / 2 : ℝ) (1 / 2) →
      G (v + k) = g (k : ℤ) := by
    have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 1 / 2 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with v hv hvI
    rw [uIoc_of_le (by norm_num)] at hvI
    have hlt : v < 1 / 2 := lt_of_le_of_ne hvI.2 hv
    simp only [hG]
    have hr : round v = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      exact ⟨by linarith [hvI.1], by linarith⟩
    rw [show v + (k : ℝ) = v + ((k : ℤ) : ℝ) by simp, round_add_intCast, hr, zero_add,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hk)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
  norm_num

/-! ### The AGCD side -/

/-- **Definition** (`A^{AGCD}_{X,ρ}(p)` of [CS15, Definition 1], as a measure: `q·p + r` with
`q ← ℤ ∩ [0, X/p)`, `r ← ρ`). -/
noncomputable def agcdM (X p : ℕ) (ρ : Measure ℤ) : Measure ℤ :=
  ((unifZ (ApproxGCD.quotCount X p)).prod ρ).map fun qr => qr.1 * p + qr.2

lemma measurable_agcdMap (p : ℕ) : Measurable fun qr : ℤ × ℤ => qr.1 * p + qr.2 :=
  measurable_of_countable _

instance (X p : ℕ) (ρ : Measure ℤ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (agcdM X p ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_agcdMap p).aemeasurable).2 inferInstance

lemma integral_agcdM (X p : ℕ) (σ : ℝ) {f : ℤ → ℝ} (hf : IsTest f) :
    ∫ x, f x ∂(agcdM X p (roundG σ)) =
      (∑ q ∈ Finset.range (ApproxGCD.quotCount X p),
        ∫ e, f (q * p + round e) ∂(gaussD σ)) / ApproxGCD.quotCount X p := by
  rw [agcdM, integral_map (measurable_agcdMap p).aemeasurable hf.1.aestronglyMeasurable,
    integral_prod (fun qr : ℤ × ℤ => f (qr.1 * p + qr.2))
      ((hf.comp (measurable_agcdMap p)).integrable _), integral_unifZ]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [roundG, integral_map (f := fun r : ℤ => f ((q : ℤ) * p + r)) measurable_round.aemeasurable
    (hf.comp (measurable_of_countable (fun r : ℤ => (q : ℤ) * p + r))).1.aestronglyMeasurable]

/-- **Definition** (`p = ⌊X/n⌉`). -/
noncomputable def pOf (X n : ℕ) : ℕ := (round ((X : ℝ) / n)).toNat

lemma pOf_cast (X n : ℕ) : ((pOf X n : ℕ) : ℝ) = (round ((X : ℝ) / n) : ℝ) := by
  have h0 : 0 ≤ round ((X : ℝ) / n) := by
    rw [round_eq]; exact Int.floor_nonneg.2 (by positivity)
  unfold pOf
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]

lemma abs_sub_pOf (X n : ℕ) : |(X : ℝ) / n - pOf X n| ≤ 1 / 2 := by
  rw [pOf_cast]; exact abs_sub_round _

lemma one_le_pOf {X n : ℕ} (hn : 0 < n) (hnX : n ≤ X) : 1 ≤ pOf X n := by
  have h1 : (1 : ℝ) ≤ (X : ℝ) / n := by
    rw [le_div_iff₀ (by exact_mod_cast hn)]; simpa using (show (n : ℝ) ≤ X by exact_mod_cast hnX)
  have : (1 : ℤ) ≤ round ((X : ℝ) / n) := by
    rw [round_eq, Int.le_floor]; push_cast; linarith
  have h2 : (1 : ℝ) ≤ pOf X n := by rw [pOf_cast]; exact_mod_cast this
  exact_mod_cast h2

/-! ### The ZDLWE side -/

/-- **Theorem** (the reduction on ZDLWE samples). With `p = ⌊X/n⌉`, `θ = X/n − p` and
`α' = Xτ/n`, the image of `A^{ZDLWE}_{D_τ}(n)` under `y ↦ ⌊Xy⌉ mod X` is the law of
`(kp + ⌊kθ + e'⌉) mod X` with `k ← ℤ ∩ [0, n)`, `e' ← D_{α'}`. -/
theorem integral_red {X n : ℕ} (hn : 0 < n) (hX : 0 < X) {τ : ℝ} {f : ℤ → ℝ} (hf : IsTest f) :
    ∫ x, f x ∂((zdlweDist (gaussD τ) n).map (lemma3Map X)) =
      (∑ k ∈ Finset.range n, ∫ e, f ((k * pOf X n + round (k * ((X : ℝ) / n - pOf X n) + e)) %
        (X : ℤ)) ∂(gaussD ((X : ℝ) / n * τ))) / n := by
  have hz : Measurable fun p : ℝ × ℝ => modOne ((p.1 + p.2) / ((n : ℤ) : ℝ)) := by fun_prop
  have hc : 0 < (X : ℝ) / n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [integral_map (measurable_lemma3Map X).aemeasurable hf.1.aestronglyMeasurable, zdlweDist,
    integral_map (f := fun y => f (lemma3Map X y)) hz.aemeasurable
      (hf.comp (measurable_lemma3Map X)).1.aestronglyMeasurable,
    integral_prod (fun q : ℝ × ℝ => f (lemma3Map X (modOne ((q.1 + q.2) / ((n : ℤ) : ℝ)))))
      (((hf.comp (measurable_lemma3Map X)).comp hz).integrable _),
    integral_unifRange]
  simp only [Int.natAbs_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm : Measurable fun e : ℝ =>
      f ((k * pOf X n + round (k * ((X : ℝ) / n - pOf X n) + e)) % (X : ℤ)) :=
    hf.1.comp ((measurable_of_countable (fun r : ℤ => (k * pOf X n + r) % (X : ℤ))).comp
      (measurable_round.comp (measurable_const.add measurable_id)))
  rw [← gaussD_map_mul hc τ, integral_map (by fun_prop) hm.aestronglyMeasurable]
  congr 1
  funext e
  simp only [Int.cast_natCast]
  rw [lemma3Map_modOne, show (X : ℝ) * ((k + e) / n) =
      ((k * pOf X n : ℤ) : ℝ) + (k * ((X : ℝ) / n - pOf X n) + (X : ℝ) / n * e) by
      push_cast; field_simp; ring, round_intCast_add]

/-- **Definition.** The tail `Pr_{e ← D_s}[|e| ≥ p − 1/2]` (it bounds `Pr[|⌊e⌉| ≥ p]`). -/
noncomputable def gTail (s : ℝ) (p : ℕ) : ℝ := ((gaussD s) {e | (p : ℝ) - 1 / 2 ≤ |e|}).toReal

lemma gTail_nonneg (s : ℝ) (p : ℕ) : 0 ≤ gTail s p := ENNReal.toReal_nonneg

/-- **Theorem** (the number of quotients). `|n − ⌈X/p⌉| ≤ n/(2p) + 1` for `p = ⌊X/n⌉ ≥ 1`. -/
lemma abs_n_sub_quotCount {X n : ℕ} (hn : 0 < n) (hp : 1 ≤ pOf X n) (hX : 1 ≤ X) :
    |(n : ℝ) - ApproxGCD.quotCount X (pOf X n)| ≤ n / (2 * pOf X n) + 1 := by
  set p := pOf X n
  set Q := ApproxGCD.quotCount X p
  have hp0 : 0 < p := hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hQ1 : X ≤ Q * p := by
    by_contra h; push_neg at h
    exact lt_irrefl Q ((ApproxGCD.lt_quotCount_iff hX hp0 Q).2 h)
  have hQ2 : (Q - 1) * p < X := (ApproxGCD.lt_quotCount_iff hX hp0 (Q - 1)).1
    (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne Q)) one_pos)
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have r1 : (X : ℝ) ≤ Q * p := by exact_mod_cast hQ1
  have r2 : ((Q : ℝ) - 1) * p < X := by
    have := hQ2; rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_sub hQpos] at this
    simpa using this
  have hθ := abs_sub_pOf X n
  rw [abs_le] at hθ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (X : ℝ) = (X : ℝ) / n * n := by field_simp
  rw [abs_le]
  constructor
  · -- `Q − n ≤ n/(2p) + 1`
    have : ((Q : ℝ) - 1) * p < (p + 1 / 2) * n := by
      calc ((Q : ℝ) - 1) * p < X := r2
        _ = (X : ℝ) / n * n := e1
        _ ≤ (p + 1 / 2) * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
    have h2 : (Q : ℝ) * p ≤ (n / (2 * p) + 1 + n) * p := by
      have : ((n : ℝ) / (2 * p) + 1 + n) * p = n / 2 + p + n * p := by field_simp <;> ring
      rw [this]; nlinarith
    have := le_of_mul_le_mul_right h2 hp'
    linarith
  · -- `n − Q ≤ n/(2p)`
    have : ((p : ℝ) - 1 / 2) * n ≤ Q * p := by
      calc ((p : ℝ) - 1 / 2) * n ≤ (X : ℝ) / n * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
        _ = X := e1.symm
        _ ≤ Q * p := r1
    have h2 : ((n : ℝ) - n / (2 * p)) * p ≤ Q * p := by
      have e3 : ((n : ℝ) - n / (2 * p)) * p = (p - 1 / 2) * n := by field_simp <;> ring
      rw [e3]; exact this
    have := le_of_mul_le_mul_right h2 hp'
    linarith

/-- **Theorem** ([CS15, Lemma 3], per sample, corrected). For `n ≥ 1` with `n² ≤ X`, `τ > 0`,
`p = ⌊X/n⌉` and `α' = Xτ/n`, the reduction's output on `A^{ZDLWE}_{D_τ}(n)` is within statistical
distance `n/(2α') + 3/n + Pr_{D_{α'}}[|e| ≥ p − 1/2] + 1/(2p)` of `A^{AGCD}_{X,⌊D_{α'}⌉}(p)`. -/
theorem lemma3_close {X n : ℕ} (hn : 0 < n) (hnX : n * n ≤ X) {τ : ℝ} (hτ : 0 < τ) :
    SDClose ((zdlweDist (gaussD τ) n).map (lemma3Map X))
      (agcdM X (pOf X n) (roundG ((X : ℝ) / n * τ)))
      (n / (2 * ((X : ℝ) / n * τ)) + 3 / n + gTail ((X : ℝ) / n * τ) (pOf X n) +
        1 / (2 * pOf X n)) := by
  intro f hf
  have hnX' : n ≤ X := le_trans (Nat.le_mul_self n) hnX
  have hX : 1 ≤ X := le_trans hn hnX'
  have hX0 : 0 < X := hX
  set p := pOf X n with hpdef
  have hp1 : 1 ≤ p := one_le_pOf hn hnX'
  set α' : ℝ := (X : ℝ) / n * τ with hα'
  set θ : ℝ := (X : ℝ) / n - p with hθdef
  set Q := ApproxGCD.quotCount X p
  set tl := gTail α' p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hα0 : 0 < α' := by positivity
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp1
  have hθ : |θ| ≤ 1 / 2 := abs_sub_pOf X n
  rw [integral_red hn hX0 hf, integral_agcdM X p α' hf]
  -- the three families of averages
  set F : ℕ → ℝ → ℝ := fun k e => f ((k * p + round e) % (X : ℤ)) with hF
  set G : ℕ → ℝ → ℝ := fun k e => f (k * p + round e) with hG
  have hFt : ∀ k, IsTest (F k) := fun k =>
    hf.comp ((measurable_of_countable (fun r : ℤ => (k * p + r) % (X : ℤ))).comp measurable_round)
  have hGt : ∀ k, IsTest (G k) := fun k =>
    hf.comp ((measurable_of_countable (fun r : ℤ => (k : ℤ) * p + r)).comp measurable_round)
  set A : ℕ → ℝ := fun k => ∫ e, f ((k * p + round (k * θ + e)) % (X : ℤ)) ∂(gaussD α')
  set B : ℕ → ℝ := fun k => ∫ e, F k e ∂(gaussD α')
  set C : ℕ → ℝ := fun k => ∫ e, G k e ∂(gaussD α')
  change |(∑ k ∈ Finset.range n, A k) / n - (∑ q ∈ Finset.range Q, C q) / Q| ≤ _
  -- drift
  have hAB : ∀ k ∈ Finset.range n, |A k - B k| ≤ n / (2 * α') := by
    intro k hk
    have hk : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
    have h := abs_integral_gaussD_shift_le hα0 (k * θ) (hFt k)
    have e : A k = ∫ e, F k (e + k * θ) ∂(gaussD α') := by
      simp only [A, hF]; congr 1; funext e; rw [add_comm (k * θ)]
    rw [e]
    refine h.trans ?_
    rw [abs_mul, Nat.abs_cast, div_le_div_iff₀ hα0 (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkθ : (k : ℝ) * |θ| ≤ n / 2 := by nlinarith [abs_nonneg θ]
    nlinarith
  -- boundary
  have hBC1 : ∀ k, |B k - C k| ≤ 1 := fun k => by
    have h1 := (hFt k).integral_mem (gaussD α')
    have h2 := (hGt k).integral_mem (gaussD α')
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcond : ((n : ℝ) - 1) * p ≤ X := by
    have hnX'' : (n : ℝ) * n ≤ X := by exact_mod_cast hnX
    rw [abs_le] at hθ
    have hpx : (p : ℝ) ≤ X / n + 1 / 2 := by linarith
    have : ((n : ℝ) - 1) * p ≤ ((n : ℝ) - 1) * (X / n + 1 / 2) :=
      mul_le_mul_of_nonneg_left hpx (sub_nonneg.2 (Nat.one_le_cast.2 hn))
    have e2 : ((n : ℝ) - 1) * (X / n + 1 / 2) = X - X / n + (n - 1) / 2 := by
      field_simp <;> ring
    have : (n : ℝ) - 1 ≤ 2 * (X / n) := by
      rw [mul_div_assoc', le_div_iff₀ hn']; nlinarith
    linarith
  have hBCmid : ∀ k, 1 ≤ k → k + 2 ≤ n → |B k - C k| ≤ tl := by
    intro k hk1 hk2
    have hT : MeasurableSet {e : ℝ | (p : ℝ) - 1 / 2 ≤ |e|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hpt : ∀ e, |F k e - G k e| ≤ {e : ℝ | (p : ℝ) - 1 / 2 ≤ |e|}.indicator 1 e := by
      intro e
      by_cases he : (p : ℝ) - 1 / 2 ≤ |e|
      · rw [Set.indicator_of_mem (show e ∈ {e : ℝ | (p : ℝ) - 1 / 2 ≤ |e|} from he), Pi.one_apply]
        have := (hFt k).2 e; have := (hGt k).2 e
        rw [abs_le]; constructor <;> linarith
      · rw [Set.indicator_of_notMem (show e ∉ {e : ℝ | (p : ℝ) - 1 / 2 ≤ |e|} from he)]
        push_neg at he
        have hr : |((round e : ℤ) : ℝ)| < p := by
          have := abs_sub_round e
          calc |((round e : ℤ) : ℝ)| ≤ |e| + |e - round e| := by
                have := abs_sub_abs_le_abs_sub (round e : ℝ) e
                rw [abs_sub_comm] at this
                linarith [abs_sub_comm e (round e : ℝ)]
            _ < p := by linarith
        rw [abs_lt] at hr
        have hr1 : -(p : ℤ) < round e := by exact_mod_cast hr.1
        have hr2 : round e < (p : ℤ) := by exact_mod_cast hr.2
        have hk1' : (p : ℤ) ≤ k * p := by
          have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
          nlinarith
        have hk2' : (k : ℤ) * p + p ≤ X := by
          have : ((k : ℝ) + 1) * p ≤ ((n : ℝ) - 1) * p :=
            mul_le_mul_of_nonneg_right (by
              have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk2
              push_cast at this; linarith) hp'.le
          have : ((k : ℝ) * p + p) ≤ X := by linarith
          exact_mod_cast this
        simp only [hF, hG]
        rw [Int.emod_eq_of_lt (by linarith) (by linarith), sub_self, abs_zero]
    have hFi := (hFt k).integrable (gaussD α')
    have hGi := (hGt k).integrable (gaussD α')
    calc |B k - C k| = |∫ e, (F k e - G k e) ∂(gaussD α')| := by
          simp only [B, C]; rw [integral_sub hFi hGi]
      _ ≤ ∫ e, |F k e - G k e| ∂(gaussD α') := abs_integral_le_integral_abs
      _ ≤ ∫ e, {e : ℝ | (p : ℝ) - 1 / 2 ≤ |e|}.indicator 1 e ∂(gaussD α') :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((integrable_const (1 : ℝ)).indicator hT) (Filter.Eventually.of_forall hpt)
      _ = tl := by rw [integral_indicator_one hT, measureReal_def]; rfl
  have hBC : ∀ k ∈ Finset.range n, |B k - C k| ≤
      tl + ((if k = 0 then 1 else 0) + (if k = n - 1 then 1 else 0)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have htl : 0 ≤ tl := gTail_nonneg _ _
    by_cases h0 : k = 0
    · rw [if_pos h0]; have := hBC1 k; split_ifs <;> linarith
    · by_cases h1 : k = n - 1
      · rw [if_pos h1]; have := hBC1 k; split_ifs <;> linarith
      · rw [if_neg h0, if_neg h1]
        have := hBCmid k (Nat.one_le_iff_ne_zero.2 h0) (by omega)
        linarith
  -- counting
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hCC := abs_avg_sub_avg_le C (fun k => (hGt k).integral_mem (gaussD α')) hn hQ0
  have hcount := abs_n_sub_quotCount hn hp1 hX
  have hmax : |(n : ℝ) - Q| / max (n : ℝ) Q ≤ 1 / (2 * p) + 1 / n := by
    calc |(n : ℝ) - Q| / max (n : ℝ) Q ≤ |(n : ℝ) - Q| / n :=
          div_le_div_of_nonneg_left (abs_nonneg _) hn' (le_max_left _ _)
      _ ≤ (n / (2 * p) + 1) / n := div_le_div_of_nonneg_right hcount hn'.le
      _ = 1 / (2 * p) + 1 / n := by field_simp
  -- drift and boundary sums
  have hsumAB : |(∑ k ∈ Finset.range n, A k) / n - (∑ k ∈ Finset.range n, B k) / n| ≤
      n / (2 * α') := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k ∈ Finset.range n, (A k - B k)| ≤ ∑ k ∈ Finset.range n, |A k - B k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, n / (2 * α') := Finset.sum_le_sum hAB
      _ = n / (2 * α') * n := by simp [mul_comm]
  have hsumBC : |(∑ k ∈ Finset.range n, B k) / n - (∑ k ∈ Finset.range n, C k) / n| ≤
      tl + 2 / n := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k ∈ Finset.range n, (B k - C k)| ≤ ∑ k ∈ Finset.range n, |B k - C k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, (tl + ((if k = 0 then 1 else 0) + (if k = n - 1 then 1 else 0))) :=
          Finset.sum_le_sum hBC
      _ = tl * n + 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hn),
            if_pos (Finset.mem_range.2 (Nat.sub_lt hn one_pos))]
          simp <;> ring
      _ = (tl + 2 / n) * n := by field_simp
  calc |(∑ k ∈ Finset.range n, A k) / n - (∑ q ∈ Finset.range Q, C q) / Q|
      ≤ |(∑ k ∈ Finset.range n, A k) / n - (∑ k ∈ Finset.range n, B k) / n| +
        |(∑ k ∈ Finset.range n, B k) / n - (∑ k ∈ Finset.range n, C k) / n| +
        |(∑ k ∈ Finset.range n, C k) / n - (∑ q ∈ Finset.range Q, C q) / Q| := by
        have := abs_sub_le ((∑ k ∈ Finset.range n, A k) / n) ((∑ k ∈ Finset.range n, B k) / n)
          ((∑ q ∈ Finset.range Q, C q) / Q)
        have := abs_sub_le ((∑ k ∈ Finset.range n, B k) / n) ((∑ k ∈ Finset.range n, C k) / n)
          ((∑ q ∈ Finset.range Q, C q) / Q)
        linarith
    _ ≤ n / (2 * α') + (tl + 2 / n) + (1 / (2 * p) + 1 / n) := by
        gcongr
        exact hCC.trans hmax
    _ = n / (2 * α') + 3 / n + tl + 1 / (2 * p) := by ring

/-! ### Negative secrets -/

lemma natAbs_div_eq_int {s : ℤ} (hs : s ≠ 0) : ∃ j : ℤ, (s.natAbs : ℝ) / s = j := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine ⟨-1, ?_⟩
    have : (s.natAbs : ℝ) = -s := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
    rw [this, neg_div, div_self (by exact_mod_cast hs)]; simp
  · refine ⟨1, ?_⟩
    have : (s.natAbs : ℝ) = s := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h)]
    rw [this, div_self (by exact_mod_cast hs)]; simp

lemma integral_zdlweDist (φ : Measure ℝ) [IsProbabilityMeasure φ] (s : ℤ) {g : Torus → ℝ}
    (hg : IsTest g) :
    ∫ y, g y ∂(zdlweDist φ s) =
      (∑ k ∈ Finset.range s.natAbs, ∫ e, g (modOne ((k + e) / s)) ∂φ) / s.natAbs := by
  have hz : Measurable fun p : ℝ × ℝ => modOne ((p.1 + p.2) / s) := by fun_prop
  rw [zdlweDist, integral_map hz.aemeasurable hg.1.aestronglyMeasurable,
    integral_prod (fun q : ℝ × ℝ => g (modOne ((q.1 + q.2) / s))) ((hg.comp hz).integrable _),
    integral_unifRange]

/-- **Theorem.** For a symmetric noise `D_τ`, `A^{ZDLWE}_{D_τ}(−s) = A^{ZDLWE}_{D_τ}(s)`; hence
the paper's `ℤ ∩ [0, s)` may be read as `ℤ ∩ [0, |s|)` without loss. -/
theorem zdlweDist_neg (τ : ℝ) {s : ℤ} (hs : s ≠ 0) :
    zdlweDist (gaussD τ) (-s) = zdlweDist (gaussD τ) s := by
  have : IsProbabilityMeasure (zdlweDist (gaussD τ) (-s)) :=
    isProbabilityMeasure_zdlweDist _ (neg_ne_zero.2 hs)
  have : IsProbabilityMeasure (zdlweDist (gaussD τ) s) := isProbabilityMeasure_zdlweDist _ hs
  refine measure_eq_of_integral fun g hg hg1 => ?_
  have hgt : IsTest (fun y => (g y + 1) / 2) := ⟨(hg.add_const 1).div_const 2, fun y => by
    have := abs_le.1 (hg1 y); constructor <;> linarith⟩
  -- reduce to tests
  have key : ∫ y, (g y + 1) / 2 ∂(zdlweDist (gaussD τ) (-s)) =
      ∫ y, (g y + 1) / 2 ∂(zdlweDist (gaussD τ) s) := by
    rw [integral_zdlweDist _ _ hgt, integral_zdlweDist _ _ hgt, Int.natAbs_neg]
    congr 1
    set N := s.natAbs
    set T : ℕ → ℝ := fun j => ∫ e, (g (modOne ((j + e) / s)) + 1) / 2 ∂(gaussD τ) with hT
    obtain ⟨j0, hj0⟩ := natAbs_div_eq_int hs
    have hterm : ∀ k ∈ Finset.range N,
        ∫ e, (g (modOne ((k + e) / ((-s : ℤ) : ℝ))) + 1) / 2 ∂(gaussD τ) = T (N - k) := by
      intro k hk
      have hkN : k ≤ N := (Finset.mem_range.1 hk).le
      have hm : Measurable fun e : ℝ => (g (modOne ((k + e) / ((-s : ℤ) : ℝ))) + 1) / 2 :=
        hgt.1.comp (by fun_prop)
      rw [← gaussD_map_neg τ, integral_map measurable_neg.aemeasurable
        (hm.aestronglyMeasurable)]
      simp only [hT]
      congr 1; funext e
      congr 3
      rw [show ((N - k : ℕ) : ℝ) = N - k by rw [Nat.cast_sub hkN],
        show (((N : ℝ) - k + e) / s) = (k + -e) / ((-s : ℤ) : ℝ) + ((j0 : ℤ) : ℝ) by
          rw [← hj0]; push_cast; field_simp; ring, modOne_add_int]
    rw [Finset.sum_congr rfl hterm]
    have hTN : T N = T 0 := by
      simp only [hT]; congr 1; funext e
      rw [show ((N : ℝ) + e) / s = ((0 : ℕ) + e) / s + ((j0 : ℤ) : ℝ) by
        rw [← hj0]; push_cast; ring, modOne_add_int]
    have hrefl := Finset.sum_range_reflect (fun j => T (j + 1)) N
    have e1 : ∑ k ∈ Finset.range N, T (N - k) = ∑ k ∈ Finset.range N, T (k + 1) := by
      rw [← hrefl]
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1; have := Finset.mem_range.1 hk; omega
    rw [e1]
    have h1 := Finset.sum_range_succ' T N
    have h2 := Finset.sum_range_succ T N
    linarith
  have hgi : ∀ μ : Measure Torus, IsProbabilityMeasure μ → Integrable g μ := fun μ _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hg1 y)
  have e : ∀ μ : Measure Torus, IsProbabilityMeasure μ →
      ∫ y, (g y + 1) / 2 ∂μ = ((∫ y, g y ∂μ) + 1) / 2 := fun μ hμ => by
    rw [integral_div, integral_add (hgi μ hμ) (integrable_const _)]; simp
  rw [e _ inferInstance, e _ inferInstance] at key
  linarith

/-! ### The corrected Lemma 3 -/

/-- Running `A` on samples mapped by `f` is running it on `f(P)`. -/
theorem advM_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    {A : (Fin m → β) → ℝ} (hA : IsTest A) {f : α → β} (hf : Measurable f) (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    advM m (fun ys => A fun i => f (ys i)) P Q = advM m A (P.map f) (Q.map f) := by
  have h : ∀ (R : Measure α) [IsProbabilityMeasure R],
      ∫ xs, A xs ∂(Measure.pi fun _ : Fin m => R.map f) =
        ∫ ys, A (fun i => f (ys i)) ∂(Measure.pi fun _ : Fin m => R) := by
    intro R _
    rw [← Measure.pi_map_pi (fun _ => hf.aemeasurable)]
    exact integral_map (φ := fun x : Fin m → α => fun i => f (x i))
      (measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)).aemeasurable
      hA.1.aestronglyMeasurable
  unfold advM; rw [h P, h Q]

/-- **Theorem** ([CS15, Lemma 3], corrected). Let `A` be an `(ε₁, ε₂)`-distinguisher for
`AGCD^m_{X,⌊D≤α⌉}(⌊X/|D|⌉)`, `D` be `(B, δ, ε₂/2)`-contained with `δB > 0`, `B² ≤ X`, `2B ≤ X`
and `Xβ/(δB) ≤ α`. Then `y ↦ ⌊Xy⌉ mod X` turns `A` into an
`(ε₁ − m(B²/(2Xβ_lo) + 3/(δB) + 2β²/π + B/X), ε₂/2)`-distinguisher for `ZDLWE^m_{D_σ}(D)`, for
every ZDLWE parameter `σ ∈ [β_lo, β]`, `β_lo > 0`.

Compared with the paper's `O(B²/(Xβ)) + O(B/X)`: the term `3/(δB)` is the boundary gap (see the
module docstring), and `2β²/π` bounds `Pr[|r| ≥ p]` (Chebyshev), which is small only for `β ≪ 1`
(the paper's "`β ∈ (0, 1)`"). -/
theorem lemma_3 {X : ℕ} [NeZero X] {α β βlo B δ : ℝ} (hβlo : 0 < βlo) (hδB : 0 < δ * B)
    (hBB : B * B ≤ X) (h2B : 2 * B ≤ X) (hα : X * β / (δ * B) ≤ α) {Γ : Type*} {D : PMF ℤ}
    {C : PMF Γ} {m : ℕ} {A : Γ → (Fin m → ℤ) → ℝ} {ε₁ ε₂ : ℝ}
    (hA : IsDistC D C (fun s a => agcdM X (pOf X s.natAbs) (roundG a)) (unifZ X) 0 α m A ε₁ ε₂)
    (hD : IsContained D B δ (ε₂ / 2)) :
    IsDistC D C (fun s σ => zdlweDist (gaussD σ) s) volume βlo β m
      (fun c ys => A c fun i => lemma3Map X (ys i))
      (ε₁ - m * (B ^ 2 / (2 * X * βlo) + 3 / (δ * B) + 2 * β ^ 2 / Real.pi + B / X))
      (ε₂ / 2) := by
  have hL := measurable_lemma3Map X
  refine ⟨fun c => (hA.1 c).comp (measurable_pi_iff.2 fun i => hL.comp (measurable_pi_apply i)),
    ?_⟩
  have := prob_joint_ge D C hA.2 hD (F := {sc | ∀ σ, 0 < σ → βlo ≤ σ → σ ≤ β →
      ε₁ - m * (B ^ 2 / (2 * X * βlo) + 3 / (δ * B) + 2 * β ^ 2 / Real.pi + B / X) ≤
        advM m (fun ys => A sc.2 fun i => lemma3Map X (ys i)) (zdlweDist (gaussD σ) sc.1)
          volume}) ?_
  · have e : ε₂ / 2 = ε₂ - ε₂ / 2 := by ring
    rw [e]; exact this
  rintro ⟨s, c⟩ hsc hT σ hσ hloσ hσβ
  simp only [Set.mem_ofPred_eq] at hsc hT ⊢
  set n := s.natAbs with hndef
  have hsn : |(s : ℝ)| = n := by rw [hndef, Nat.cast_natAbs, Int.cast_abs]
  rw [hsn] at hT
  obtain ⟨hT1, hT2⟩ := hT
  have hn' : (0 : ℝ) < n := hδB.trans_le hT1
  have hn : 0 < n := by exact_mod_cast hn'
  have hX' : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne X)
  have hB : 0 < B := hn'.trans_le hT2
  have hnn : n * n ≤ X := by
    have : (n : ℝ) * n ≤ X := le_trans (mul_le_mul hT2 hT2 hn'.le hB.le) hBB
    exact_mod_cast this
  -- the secret's sign does not matter
  have hzd : zdlweDist (gaussD σ) s = zdlweDist (gaussD σ) (n : ℤ) := by
    rcases le_or_gt 0 s with h | h
    · rw [hndef, Int.natAbs_of_nonneg h]
    · rw [← zdlweDist_neg σ (by omega : (n : ℤ) ≠ 0), hndef, Int.ofNat_natAbs_of_nonpos h.le,
        neg_neg]
  rw [hzd]
  set α' : ℝ := (X : ℝ) / n * σ with hα'
  have hα'0 : 0 < α' := by positivity
  have hα'α : α' ≤ α := by
    refine le_trans ?_ hα
    rw [hα', div_mul_eq_mul_div, div_le_div_iff₀ hn' hδB]
    have hβ0 : 0 ≤ β := hσ.le.trans hσβ
    have h1 : (X : ℝ) * σ * (δ * B) ≤ X * β * (δ * B) := by gcongr
    have h2 : (X : ℝ) * β * (δ * B) ≤ X * β * n := by gcongr
    linarith
  have hadv := hsc α' hα'0 hα'0.le hα'α
  have : IsProbabilityMeasure (zdlweDist (gaussD σ) (n : ℤ)) :=
    isProbabilityMeasure_zdlweDist _ (by omega)
  have : IsProbabilityMeasure ((zdlweDist (gaussD σ) (n : ℤ)).map (lemma3Map X)) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have hcl := lemma3_close hn hnn hσ
  set p := pOf X n with hpdef
  have hp1 : 1 ≤ p := one_le_pOf hn (le_trans (Nat.le_mul_self n) hnn)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  set εs := n / (2 * α') + 3 / n + gTail α' p + 1 / (2 * p)
  have hεs0 : 0 ≤ εs := by
    have := gTail_nonneg α' p; positivity
  have key := advM_ge_of_sdClose (hA.1 c) hεs0 le_rfl hcl (SDClose.refl le_rfl (unifZ X))
  rw [advM_map (hA.1 c) hL, lemma3_unif X]
  -- bounding the per-sample distance
  have hθ := abs_sub_pOf X n
  rw [abs_le] at hθ
  have hXn : 2 ≤ (X : ℝ) / n := by
    rw [le_div_iff₀ hn']; linarith
  have hp2 : (X : ℝ) / (2 * n) ≤ p - 1 / 2 := by
    have : (X : ℝ) / (2 * n) = (X : ℝ) / n / 2 := by field_simp
    rw [← hpdef] at hθ; linarith
  have hc0 : 0 < (X : ℝ) / (2 * n) := by positivity
  have b1 : (n : ℝ) / (2 * α') ≤ B ^ 2 / (2 * X * βlo) := by
    rw [hα', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hn'.le hT2 2
    have h2 : (n : ℝ) * (2 * X * βlo) * n ≤ B ^ 2 * (2 * X * σ) := by
      have := mul_le_mul h1 (show 2 * (X : ℝ) * βlo ≤ 2 * X * σ by gcongr) (by positivity)
        (by positivity)
      nlinarith
    have e : (n : ℝ) * (2 * X * βlo) = B ^ 2 * (2 * ((X : ℝ) / n * σ)) * 0 +
        n * (2 * X * βlo) := by ring
    rw [show B ^ 2 * (2 * ((X : ℝ) / n * σ)) = B ^ 2 * (2 * X * σ) / n by field_simp]
    rw [le_div_iff₀ hn']; nlinarith
  have b2 : 3 / (n : ℝ) ≤ 3 / (δ * B) := div_le_div_of_nonneg_left (by norm_num) hδB hT1
  have b3 : gTail α' p ≤ 2 * β ^ 2 / Real.pi := by
    have hc : 0 < (p : ℝ) - 1 / 2 := hc0.trans_le hp2
    refine (gaussD_tail_le α' hc).trans ?_
    have hratio : α' ^ 2 ≤ 4 * β ^ 2 * ((p : ℝ) - 1 / 2) ^ 2 := by
      have h1 : α' ≤ 2 * β * ((p : ℝ) - 1 / 2) := by
        calc α' = 2 * σ * ((X : ℝ) / (2 * n)) := by rw [hα']; field_simp
          _ ≤ 2 * β * ((p : ℝ) - 1 / 2) :=
            mul_le_mul (by linarith) hp2 hc0.le (by linarith)
      nlinarith [hα'0.le]
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [Real.pi_pos]
  have b4 : 1 / (2 * (p : ℝ)) ≤ B / X := by
    rw [div_le_div_iff₀ (by positivity) hX']
    have : (X : ℝ) / n ≤ 2 * p := by
      have : (X : ℝ) / (2 * n) = (X : ℝ) / n / 2 := by field_simp
      linarith
    rw [div_le_iff₀ hn'] at this
    have h3 := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ 2 * p)
    linarith
  have hεs : εs = n / (2 * α') + 3 / n + gTail α' p + 1 / (2 * p) := rfl
  have hsum : εs ≤ B ^ 2 / (2 * X * βlo) + 3 / (δ * B) + 2 * β ^ 2 / Real.pi + B / X := by
    rw [hεs]; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [add_zero] at key
  linarith [mul_le_mul_of_nonneg_left hsum hm]

/-! ### The boundary gap -/

/-- **Theorem** (the boundary gap in [CS15, Lemma 3]). The test `1{x < 0}` separates
`A^{AGCD}_{X,ρ}(p)` from `U(ℤ ∩ [0, X))` by at least `Pr_ρ[r < 0]/⌈X/p⌉`; for
`ρ = ⌊D_{α'}⌉` and `⌈X/p⌉ ≈ n` this is `≈ 1/(2n)`, so no bound of the form
`O(B²/(Xβ)) + O(B/X)` (independent of `δB`) can hold. -/
theorem agcd_neg_gap (X p : ℕ) (ρ : Measure ℤ) [IsProbabilityMeasure ρ] :
    (ρ {r | r < 0}).toReal / ApproxGCD.quotCount X p ≤
      |∫ x, {x : ℤ | x < 0}.indicator 1 x ∂(agcdM X p ρ) -
        ∫ x, {x : ℤ | x < 0}.indicator 1 x ∂(unifZ X)| := by
  set f : ℤ → ℝ := {x : ℤ | x < 0}.indicator 1 with hf
  have hfm : Measurable f := measurable_of_countable _
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    simp only [hf, Set.indicator_apply]; split_ifs <;> simp
  have hft : IsTest f := ⟨hfm, hf01⟩
  have hU : ∫ x, f x ∂(unifZ X) = 0 := by
    rw [integral_unifZ]
    have : ∀ k ∈ Finset.range X, f (k : ℤ) = 0 := fun k _ => by
      simp only [hf, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero this, zero_div]
  set Q := ApproxGCD.quotCount X p
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hA : ∫ x, f x ∂(agcdM X p ρ) =
      (∑ q ∈ Finset.range Q, ∫ r, f (q * p + r) ∂ρ) / Q := by
    rw [agcdM, integral_map (measurable_agcdMap p).aemeasurable hfm.aestronglyMeasurable,
      integral_prod (fun qr : ℤ × ℤ => f (qr.1 * p + qr.2))
        ((hft.comp (measurable_agcdMap p)).integrable _), integral_unifZ]
  have h0 : ∫ r, f ((0 : ℕ) * p + r) ∂ρ = (ρ {r | r < 0}).toReal := by
    simp only [Nat.cast_zero, zero_mul, zero_add, hf]
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def]
  rw [hU, sub_zero, hA, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun q _ =>
    integral_nonneg fun r => (hf01 _).1) hQ.le)]
  refine div_le_div_of_nonneg_right ?_ hQ.le
  rw [← h0]
  exact Finset.single_le_sum (f := fun q : ℕ => ∫ r, f (q * p + r) ∂ρ)
    (fun q _ => integral_nonneg fun r => (hf01 _).1)
    (Finset.mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q)))

end FheSchemes.LWEtoAGCD
