/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Torus
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Smoothing a fine grid with a Gaussian

This file proves the analytic core shared by [CS15, Lemma 1] and [CS15, Lemma 12]
(Regev's [Reg09, Cor. 3.10], in the one-dimensional coset form that is actually used):
for `j ← ℤ ∩ [0, q)`, `f ← D_r`, `e ← D_β` and a real `z`,

  `((j/q + f) mod 1, e − f·z)` is within statistical distance `θ(q·r')/2` of `U(𝕋) ⊗ D_{β'}`,

with `β' = √(β² + r²z²)` and `r' = rβ/β'`.

## Main results

* `gRho_mul_gRho`: `ρ_r(u)·ρ_β(v + uz) = ρ_{β'}(v)·ρ_{r'}(u + c)`.
* `sum_tsum_sub_eq_tsum`: `Σ_{j<q} Σ_k g(kq − j) = Σ_m g(m)`.
* `abs_smoothDens_sub_le`: the density of the pair is `ρ_{β'}(w)/β'·(1 + δ)`, `|δ| ≤ θ(qr')`.
-/

namespace FheSchemes

open MeasureTheory Real Set

/-- **Definition.** `U(ℤ ∩ [0, N))` as a measure on `ℝ`. -/
noncomputable def unifRange (N : ℕ) : Measure ℝ :=
  (N : ENNReal)⁻¹ • ∑ k ∈ Finset.range N, Measure.dirac (k : ℝ)

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unifRange N) := by
  constructor
  simp [unifRange]
  exact ENNReal.inv_mul_cancel (by simp [NeZero.ne N]) (by simp)

instance (N : ℕ) : IsFiniteMeasure (unifRange N) := by
  constructor
  simp only [unifRange, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [ENNReal.inv_mul_cancel (by simp; omega) (by simp)]; simp

lemma integral_unifRange (N : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(unifRange N) = (∑ k ∈ Finset.range N, f k) / N := by
  rw [unifRange, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    ring
  · intro k _; exact (integrable_dirac (by simp))

/-! ### The Gaussian product identity -/

/-- **Theorem.** With `β'² = β² + r²z²`, `r' = rβ/β'` and `c = v z r²/β'²`,
`ρ_r(u)·ρ_β(v + uz) = ρ_{β'}(v)·ρ_{r'}(u + c)`. -/
theorem gRho_mul_gRho {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z u v : ℝ) :
    gRho r u * gRho β (v + u * z) =
      gRho (√(β ^ 2 + r ^ 2 * z ^ 2)) v *
        gRho (r * β / √(β ^ 2 + r ^ 2 * z ^ 2)) (u + v * z * r ^ 2 / (β ^ 2 + r ^ 2 * z ^ 2)) := by
  have hB : 0 < β ^ 2 + r ^ 2 * z ^ 2 := by positivity
  have hs : √(β ^ 2 + r ^ 2 * z ^ 2) ^ 2 = β ^ 2 + r ^ 2 * z ^ 2 := Real.sq_sqrt hB.le
  unfold gRho
  rw [← exp_add, ← exp_add, div_pow, hs]
  congr 1
  field_simp
  ring

lemma gRho_div (s t : ℝ) {q : ℝ} (hq : q ≠ 0) : gRho s (t / q) = gRho (q * s) t := by
  unfold gRho; congr 1; field_simp

/-! ### Reindexing `ℤ × [0, q)` -/

/-- `(k, j) ↦ kq − j` is a bijection `ℤ × Fin q ≃ ℤ`. -/
def mulSubEquiv (q : ℕ) [NeZero q] : ℤ × Fin q ≃ ℤ :=
  ((Equiv.neg ℤ).prodCongr (Equiv.refl _)).trans ((Int.divModEquiv q).symm.trans (Equiv.neg ℤ))

lemma mulSubEquiv_apply (q : ℕ) [NeZero q] (k : ℤ) (j : Fin q) :
    mulSubEquiv q (k, j) = k * q - j := by
  simp [mulSubEquiv, Int.divModEquiv]; ring

/-- **Theorem.** For summable `g : ℤ → ℝ`, `Σ_{j<q} Σ_k g(kq − j) = Σ_m g(m)`. -/
theorem sum_tsum_sub_eq_tsum (q : ℕ) [NeZero q] {g : ℤ → ℝ} (hg : Summable g) :
    ∑ j : Fin q, ∑' k : ℤ, g (k * q - j) = ∑' m : ℤ, g m := by
  have h1 : Summable fun p : ℤ × Fin q => g (mulSubEquiv q p) := (mulSubEquiv q).summable_iff.2 hg
  have hk : ∀ j : Fin q, Summable fun k : ℤ => g (k * q - j) := fun j => by
    have := h1.comp_injective (i := fun k : ℤ => (k, j)) (fun a b h => by simpa using h)
    refine this.congr fun k => ?_
    simp [mulSubEquiv_apply]
  have h2 : ∑' m, g m = ∑' p : ℤ × Fin q, g (mulSubEquiv q p) := ((mulSubEquiv q).tsum_eq g).symm
  have h3 : ∑' p : ℤ × Fin q, g (mulSubEquiv q p) = ∑' k : ℤ, ∑' j : Fin q, g (mulSubEquiv q (k, j)) :=
    h1.tsum_prod' fun k => (Summable.of_finite)
  rw [h2, h3]
  simp only [tsum_fintype, mulSubEquiv_apply]
  exact (Summable.tsum_finsetSum fun j _ => hk j).symm

/-! ### The density of the smoothed pair -/

/-- `β' = √(β² + r²z²)`. -/
noncomputable def bPrime (r β z : ℝ) : ℝ := √(β ^ 2 + r ^ 2 * z ^ 2)

/-- `r' = rβ/β'`. -/
noncomputable def rPrime (r β z : ℝ) : ℝ := r * β / bPrime r β z

lemma bPrime_pos {r β : ℝ} (hβ : 0 < β) (z : ℝ) : 0 < bPrime r β z :=
  Real.sqrt_pos.2 (by positivity)

lemma rPrime_pos {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ) : 0 < rPrime r β z :=
  div_pos (mul_pos hr hβ) (bPrime_pos hβ z)

lemma gRho_mul_gRho' {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z u v : ℝ) :
    gRho r u * gRho β (v + u * z) = gRho (bPrime r β z) v *
      gRho (rPrime r β z) (u + v * z * r ^ 2 / (β ^ 2 + r ^ 2 * z ^ 2)) :=
  gRho_mul_gRho hr hβ z u v

/-- The joint density of `(f, e − f z)` for `f ← D_r`, `e ← D_β`. -/
noncomputable def pairDens (r β z u w : ℝ) : ℝ := gRho r u * gRho β (w + u * z) / (r * β)

lemma summable_pairDens {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z x w : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable fun m : ℤ => pairDens r β z (x + m / q) w := by
  have hrp := rPrime_pos hr hβ z
  set c := w * z * r ^ 2 / (β ^ 2 + r ^ 2 * z ^ 2)
  have := (summable_gRho_shift (mul_pos hq hrp) (q * (x + c))).mul_left
    (gRho (bPrime r β z) w / (r * β))
  refine this.congr fun m => ?_
  have harg : x + m / q + c = (q * (x + c) + m) / q := by field_simp; ring
  rw [pairDens, gRho_mul_gRho' hr hβ, harg, gRho_div _ _ hq.ne']
  ring

/-- **Theorem.** `(1/q)·Σ_m pairDens(x + m/q, w) = ρ_{β'}(w)/β'·(1 + δ)` with `|δ| ≤ θ(q r')`. -/
theorem abs_smoothDens_sub_le {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z x w : ℝ) {q : ℝ}
    (hq : 0 < q) :
    |(∑' m : ℤ, pairDens r β z (x + m / q) w) / q - gRho (bPrime r β z) w / bPrime r β z| ≤
      gTheta (q * rPrime r β z) * (gRho (bPrime r β z) w / bPrime r β z) := by
  have hrp := rPrime_pos hr hβ z
  have hbp := bPrime_pos hβ z (r := r)
  set c := w * z * r ^ 2 / (β ^ 2 + r ^ 2 * z ^ 2)
  have hsum : ∑' m : ℤ, pairDens r β z (x + m / q) w =
      gRho (bPrime r β z) w / (r * β) * ∑' m : ℤ, gRho (q * rPrime r β z) (q * (x + c) + m) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have harg : x + m / q + c = (q * (x + c) + m) / q := by field_simp; ring
    rw [pairDens, gRho_mul_gRho' hr hβ, harg, gRho_div _ _ hq.ne']
    ring
  have hP := abs_tsum_gRho_sub_le (mul_pos hq hrp) (q * (x + c))
  set S := ∑' m : ℤ, gRho (q * rPrime r β z) (q * (x + c) + m)
  have hrb : rPrime r β z / (r * β) = 1 / bPrime r β z := by
    rw [rPrime]; field_simp
  have key : (∑' m : ℤ, pairDens r β z (x + m / q) w) / q - gRho (bPrime r β z) w / bPrime r β z =
      gRho (bPrime r β z) w / (r * β) / q * (S - q * rPrime r β z) := by
    rw [hsum]
    have : gRho (bPrime r β z) w / bPrime r β z =
        gRho (bPrime r β z) w / (r * β) / q * (q * rPrime r β z) := by
      rw [show gRho (bPrime r β z) w / (r * β) / q * (q * rPrime r β z) =
        gRho (bPrime r β z) w * (rPrime r β z / (r * β)) by field_simp, hrb]
      ring
    rw [this]; ring
  rw [key, abs_mul, abs_of_nonneg (by have := gRho_pos (bPrime r β z) w; positivity)]
  calc gRho (bPrime r β z) w / (r * β) / q * |S - q * rPrime r β z|
      ≤ gRho (bPrime r β z) w / (r * β) / q * (q * rPrime r β z * gTheta (q * rPrime r β z)) :=
        mul_le_mul_of_nonneg_left hP (by have := gRho_pos (bPrime r β z) w; positivity)
    _ = gTheta (q * rPrime r β z) * (gRho (bPrime r β z) w * (rPrime r β z / (r * β))) := by
        field_simp
    _ = _ := by rw [hrb]; ring

/-! ### Integrability -/

lemma continuous_gRho (s : ℝ) : Continuous (gRho s) := by unfold gRho; fun_prop

theorem integral_gRho {s : ℝ} (hs : 0 < s) : ∫ x, gRho s x = s := by
  have h := integral_gaussian (π / s ^ 2)
  have e : (fun x => gRho s x) = fun x => exp (-(π / s ^ 2) * x ^ 2) := by
    ext x; simp only [gRho]; congr 1; ring
  rw [e, h, show π / (π / s ^ 2) = s ^ 2 by field_simp, Real.sqrt_sq hs.le]

lemma integrable_gRho {s : ℝ} (hs : 0 < s) : Integrable (gRho s) := by
  have := (integrable_gRho_div hs).const_mul s
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only; field_simp

lemma pairDens_nonneg (r β z u w : ℝ) (hr : 0 < r) (hβ : 0 < β) : 0 ≤ pairDens r β z u w := by
  unfold pairDens; have := gRho_pos r u; have := gRho_pos β (w + u * z); positivity

lemma continuous_pairDens (r β z : ℝ) : Continuous fun p : ℝ × ℝ => pairDens r β z p.1 p.2 := by
  unfold pairDens; have := continuous_gRho r; have := continuous_gRho β; fun_prop

lemma integrable_pairDens_snd {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z u : ℝ) :
    Integrable fun w => pairDens r β z u w := by
  have := ((integrable_gRho hβ).comp_add_right (u * z)).const_mul (gRho r u / (r * β))
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [pairDens]; ring

lemma integral_pairDens_snd {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z u : ℝ) :
    ∫ w, pairDens r β z u w = gRho r u / r := by
  have e : (fun w => pairDens r β z u w) = fun w => gRho r u / (r * β) * gRho β (w + u * z) := by
    ext w; simp only [pairDens]; ring
  rw [e, integral_const_mul, integral_add_right_eq_self (fun w => gRho β w), integral_gRho hβ]
  field_simp

lemma integrable_pairDens_fst {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z w c : ℝ) :
    Integrable fun x => pairDens r β z (x + c) w := by
  refine ((integrable_gRho hr).comp_add_right c |>.div_const (r * β)).mono
    ((continuous_pairDens r β z).comp (by fun_prop : Continuous fun x : ℝ => (x + c, w))
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pairDens_nonneg _ _ _ _ _ hr hβ),
    abs_of_nonneg (by have := gRho_pos r (x + c); positivity)]
  simp only [pairDens]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (gRho_pos _ _).le (gRho_le_one _ _))
    (by positivity)

lemma integrable_pairDens {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ) :
    Integrable (fun p : ℝ × ℝ => pairDens r β z p.1 p.2) (volume.prod volume) := by
  rw [integrable_prod_iff (continuous_pairDens r β z).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u => integrable_pairDens_snd hr hβ z u, ?_⟩
  refine ((integrable_gRho hr).div_const r).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [← integral_pairDens_snd hr hβ z u]
  congr 1; ext w; rw [abs_of_nonneg (pairDens_nonneg _ _ _ _ _ hr hβ)]

lemma integrable_mul_pairDens {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ) {G : ℝ × ℝ → ℝ}
    (hG : Measurable G) {C : ℝ} (hGC : ∀ p, |G p| ≤ C) :
    Integrable (fun p : ℝ × ℝ => G p * pairDens r β z p.1 p.2) (volume.prod volume) :=
  (integrable_pairDens hr hβ z).bdd_mul hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGC p)

/-! ### The smoothed pair -/

/-- **Definition.** The law of `((j/q + f) mod 1, e − f z)` for `j ← ℤ ∩ [0, q)`, `f ← D_r`,
`e ← D_β`. -/
noncomputable def smoothLaw (q : ℕ) (r β z : ℝ) : Measure (Torus × ℝ) :=
  (((unifRange q).prod (gaussD r)).prod (gaussD β)).map
    fun p => (modOne (p.1.1 / q + p.1.2), p.2 - p.1.2 * z)

lemma measurable_smoothMap (q : ℕ) (z : ℝ) :
    Measurable fun p : (ℝ × ℝ) × ℝ => (modOne (p.1.1 / q + p.1.2), p.2 - p.1.2 * z) :=
  (measurable_modOne.comp (by fun_prop)).prodMk (by fun_prop)

/-- **Definition.** `P(x, w) = (1/q)·Σ_m pairDens(x + m/q, w)`. -/
noncomputable def smoothP (q : ℕ) (r β z x w : ℝ) : ℝ :=
  (∑' m : ℤ, pairDens r β z (x + m / q) w) / q


lemma integral_smooth_j (q : ℕ) {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ)
    {F : Torus × ℝ → ℝ} (hFm : Measurable F) {C : ℝ} (hF : ∀ y, |F y| ≤ C) (j : ℝ) :
    ∫ f, ∫ e, F (modOne (j / q + f), e - f * z) ∂(gaussD β) ∂(gaussD r) =
      ∫ w, ∫ x, F (modOne x, w) * pairDens r β z (x - j / q) w := by
  have h1 : ∀ f, ∫ e, F (modOne (j / q + f), e - f * z) ∂(gaussD β) =
      ∫ w, F (modOne (j / q + f), w) * (gRho β (w + f * z) / β) := by
    intro f
    rw [integral_gaussD hβ, ← integral_add_right_eq_self
      (fun e => gRho β e / β * F (modOne (j / q + f), e - f * z)) (f * z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [add_sub_cancel_right]; ring
  simp_rw [h1]
  rw [integral_gaussD hr]
  have h2 : ∀ f, gRho r f / r * ∫ w, F (modOne (j / q + f), w) * (gRho β (w + f * z) / β) =
      ∫ w, F (modOne (j / q + f), w) * pairDens r β z f w := by
    intro f
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [pairDens]; field_simp
  simp_rw [h2]
  have hG : Measurable fun p : ℝ × ℝ => F (modOne (j / q + p.1), p.2) :=
    hFm.comp ((measurable_modOne.comp (by fun_prop)).prodMk measurable_snd)
  rw [integral_integral_swap (f := fun f w => F (modOne (j / q + f), w) * pairDens r β z f w)
    (integrable_mul_pairDens hr hβ z hG (fun p => hF _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← integral_sub_right_eq_self (fun f => F (modOne (j / q + f), w) * pairDens r β z f w)
    (j / q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [add_sub_cancel]

/-- **Theorem.** For a bounded measurable `F`,
`E[F((j/q + f) mod 1, e − f z)] = ∫_w ∫_{(0,1]} F(x mod 1, w)·P(x, w) dx dw`. -/
theorem integral_smoothLaw (q : ℕ) [NeZero q] {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ)
    {F : Torus × ℝ → ℝ} (hFm : Measurable F) {C : ℝ} (hF : ∀ y, |F y| ≤ C) :
    ∫ y, F y ∂(smoothLaw q r β z) =
      ∫ w, ∫ x in Ioc 0 1, F (modOne x, w) * smoothP q r β z x w := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hFb : ∀ y, ‖F y‖ ≤ C := fun y => by rw [Real.norm_eq_abs]; exact hF y
  have hT := measurable_smoothMap q z
  -- unfold the law
  rw [smoothLaw, integral_map hT.aemeasurable hFm.aestronglyMeasurable]
  have hint1 : Integrable (fun p : (ℝ × ℝ) × ℝ => F (modOne (p.1.1 / q + p.1.2), p.2 - p.1.2 * z))
      (((unifRange q).prod (gaussD r)).prod (gaussD β)) :=
    Integrable.of_bound (hFm.comp hT).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hFb _)
  rw [integral_prod _ hint1]
  have hint2 : Integrable (fun jf : ℝ × ℝ => ∫ e, F (modOne (jf.1 / q + jf.2), e - jf.2 * z)
      ∂(gaussD β)) ((unifRange q).prod (gaussD r)) := hint1.integral_prod_left
  rw [integral_prod _ hint2, integral_unifRange]
  have hj := fun j => integral_smooth_j q hr hβ z hFm hF j
  simp_rw [hj]
  -- sum over `j`
  have hGw : ∀ (j : ℝ), Integrable (fun w => ∫ x, F (modOne x, w) * pairDens r β z (x - j / q) w) :=
    fun j => by
      have hG : Measurable fun p : ℝ × ℝ => F (modOne (p.1 + j / q), p.2) :=
        hFm.comp ((measurable_modOne.comp (by fun_prop)).prodMk measurable_snd)
      have := (integrable_mul_pairDens hr hβ z hG (fun p => hF _)).swap.integral_prod_left
      refine this.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]
      rw [← integral_sub_right_eq_self (fun f => F (modOne (f + j / q), w) * pairDens r β z f w)
        (j / q)]
      congr 1; ext x; simp
  rw [← integral_finsetSum (Finset.range q)
    (f := fun (j : ℕ) w => ∫ x, F (modOne x, w) * pairDens r β z (x - (j : ℝ) / q) w)
    (fun j _ => hGw j), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hxi : ∀ j : ℝ, Integrable fun x => F (modOne x, w) * pairDens r β z (x - j / q) w :=
    fun j => (integrable_pairDens_fst hr hβ z w (-(j / q))).bdd_mul
      (hFm.comp (measurable_modOne.prodMk (measurable_const (a := w)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hFb _) |>.congr
      (Filter.Eventually.of_forall fun x => by simp [sub_eq_add_neg])
  rw [← integral_finsetSum (Finset.range q)
    (f := fun (j : ℕ) x => F (modOne x, w) * pairDens r β z (x - (j : ℝ) / q) w)
    (fun j _ => hxi j)]
  simp_rw [← Finset.mul_sum]
  -- periodize
  have hHi : Integrable fun x => ∑ j ∈ Finset.range q, pairDens r β z (x - j / q) w :=
    integrable_finsetSum _ fun j _ => (integrable_pairDens_fst hr hβ z w (-(j / q))).congr
      (Filter.Eventually.of_forall fun x => by simp [sub_eq_add_neg])
  rw [integral_comp_modOne hHi (F := fun t => F (t, w))
    (hFm.comp (measurable_id.prodMk measurable_const)) (C := C) (fun y => hF _), ← integral_div]
  congr 1; ext x
  rw [smoothP, mul_div_assoc]
  congr 2
  -- `Σ_k Σ_{j<q} pairDens(x + k − j/q) = Σ_m pairDens(x + m/q)`
  have hsk : ∀ j : ℕ, Summable fun k : ℤ => pairDens r β z (x + k - j / q) w := fun j => by
    have := summable_pairDens hr hβ z (x - j / q) w one_pos
    refine this.congr fun k => ?_
    simp only [div_one]; ring_nf
  rw [Summable.tsum_finsetSum fun j _ => hsk j]
  have := sum_tsum_sub_eq_tsum q (g := fun m => pairDens r β z (x + m / q) w)
    (summable_pairDens hr hβ z x w hq)
  rw [← this, Finset.sum_range (fun j => ∑' k : ℤ, pairDens r β z (x + k - j / q) w)]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun k => ?_
  congr 1
  push_cast
  field_simp
  ring

instance (q : ℕ) [NeZero q] (r β z : ℝ) : IsProbabilityMeasure (smoothLaw q r β z) := by
  unfold smoothLaw; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_smoothMap q z).aemeasurable).2 inferInstance

lemma measurable_smoothP (q : ℕ) (r β z : ℝ) :
    Measurable fun p : ℝ × ℝ => smoothP q r β z p.2 p.1 := by
  unfold smoothP
  refine (Measurable.tsum fun m => ?_).div_const _
  exact ((continuous_pairDens r β z).comp ((continuous_snd.add continuous_const).prodMk
    continuous_fst)).measurable

/-- **Theorem** (smoothing; the core of [CS15, Lemmas 1 and 12]). For `j ← ℤ ∩ [0, q)`,
`f ← D_r`, `e ← D_β`, the pair `((j/q + f) mod 1, e − f z)` is within statistical distance
`θ(q r')/2` of `U(𝕋) ⊗ D_{β'}`, where `β' = √(β² + r²z²)` and `r' = rβ/β'`. -/
theorem sdClose_smoothLaw (q : ℕ) [NeZero q] {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (z : ℝ) :
    SDClose (smoothLaw q r β z) ((volume : Measure Torus).prod (gaussD (bPrime r β z)))
      (gTheta (q * rPrime r β z) / 2) := by
  intro F hF
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hFb : ∀ y, |F y| ≤ 1 := fun y => by rw [abs_of_nonneg (hF.2 y).1]; exact (hF.2 y).2
  have hbp := bPrime_pos hβ z (r := r)
  set b' := bPrime r β z
  set θ := gTheta (q * rPrime r β z)
  set μ : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc (0 : ℝ) 1))
  set c : ℝ × ℝ → ℝ := fun p => F (modOne p.2, p.1)
  set P : ℝ × ℝ → ℝ := fun p => smoothP q r β z p.2 p.1
  set Q : ℝ × ℝ → ℝ := fun p => gRho b' p.1 / b'
  have hcm : Measurable c := hF.1.comp ((measurable_modOne.comp measurable_snd).prodMk measurable_fst)
  have hPm : Measurable P := measurable_smoothP q r β z
  have hQi : Integrable Q μ := by
    have := (integrable_gRho_div hbp).mul_prod (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)))
    exact this.congr (Filter.Eventually.of_forall fun p => by simp [Q])
  have hPQ : ∀ p, |P p - Q p| ≤ θ * Q p := fun p =>
    abs_smoothDens_sub_le hr hβ z p.2 p.1 hq
  have hPi : Integrable P μ := by
    refine ((hQi.const_mul (1 + θ))).mono hPm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have h1 := hPQ p
    have hQ0 : 0 ≤ Q p := by simp only [Q]; have := gRho_pos b' p.1; positivity
    have hθ : 0 ≤ θ := gTheta_nonneg (mul_pos hq (rPrime_pos hr hβ z))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hQ0)]
    have := abs_sub_abs_le_abs_sub (P p) (Q p)
    rw [abs_of_nonneg hQ0] at this
    nlinarith
  have hcb : ∀ᵐ p ∂μ, ‖c p‖ ≤ 1 := Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact hFb _
  have hcP : Integrable (fun p => c p * P p) μ := hPi.bdd_mul hcm.aestronglyMeasurable hcb
  have hcQ : Integrable (fun p => c p * Q p) μ := hQi.bdd_mul hcm.aestronglyMeasurable hcb
  -- the law side
  have hL : ∀ {G : Torus × ℝ → ℝ}, Measurable G → (∀ y, |G y| ≤ 1) →
      ∫ y, G y ∂(smoothLaw q r β z) = ∫ p, G (modOne p.2, p.1) * P p ∂μ := by
    intro G hGm hG
    rw [integral_smoothLaw q hr hβ z hGm hG, integral_prod]
    exact (hPi.bdd_mul (hGm.comp ((measurable_modOne.comp measurable_snd).prodMk
      measurable_fst)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hG _))
  -- the target side
  have hR : ∫ y, F y ∂((volume : Measure Torus).prod (gaussD b')) = ∫ p, c p * Q p ∂μ := by
    rw [integral_prod _ (Integrable.of_bound hF.1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hFb _))]
    simp_rw [integral_gaussD hbp]
    rw [← UnitAddCircle.integral_preimage 0, zero_add, integral_prod _ hcQ]
    have hsw : Integrable (Function.uncurry fun (x w : ℝ) => gRho b' w / b' * F (modOne x, w))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have := hcQ.swap
      refine this.congr (Filter.Eventually.of_forall fun p => ?_)
      simp [c, Q, Function.uncurry, mul_comm]
    show ∫ x in Ioc (0 : ℝ) 1, ∫ w, gRho b' w / b' * F (modOne x, w) = _
    rw [integral_integral_swap hsw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [c, Q]; ring
  have hpq : ∫ p, P p ∂μ = ∫ p, Q p ∂μ := by
    have h1 := hL (G := fun _ => (1 : ℝ)) measurable_const (fun _ => by simp)
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
    have h2 : ∫ p, Q p ∂μ = 1 := by
      rw [integral_prod _ hQi]
      simp [Q, integral_div, integral_gRho hbp, hbp.ne']
    rw [h2, ← h1]; simp
  rw [hL hF.1 hFb, hR]
  have := abs_integral_mul_sub_le hcm (fun p => hF.2 _) hPi hQi hpq hPQ
  have h2 : ∫ p, Q p ∂μ = 1 := by
    rw [integral_prod _ hQi]
    simp [Q, integral_div, integral_gRho hbp, hbp.ne']
  rwa [h2, mul_one] at this

end FheSchemes
