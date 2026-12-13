/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Torus

/-!
# Lifting torus elements to `ℝ` and dividing by a real number

An element `b ∈ 𝕋 = ℝ/ℤ` has no canonical real value, so an expression such as `b / s'` (for a
real `s'`) is only defined after choosing a lift. We use the lift `liftT : 𝕋 → (0, 1]`.

The main result, `integral_torus_sub_lift`, computes the law of `a − lift(s·a + e)/s' mod 1` for
`a ← U(𝕋)`, a fixed real `e` and an integer `s ≠ 0`: writing `s·a + e = lift(s·a + e) + M`
(`M ∈ ℤ`), one gets `s·(a − lift(…)/s') = M − e + (1 − s/s')·lift(…)`, and `M mod s` is uniform and
independent of the uniform lift. Hence the law is that of `(k + (1 − s/s')·v − e)/s mod 1` with
`k ← ℤ ∩ [0, |s|)` and `v ← U(0, 1]` independent.
-/

namespace FheSchemes

open MeasureTheory Set

/-- **Definition.** The lift `𝕋 → (0, 1]`. -/
noncomputable def liftT (u : Torus) : ℝ := (AddCircle.measurableEquivIoc 1 0 u : ℝ)

lemma measurable_liftT : Measurable liftT :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma liftT_mem (u : Torus) : liftT u ∈ Ioc (0 : ℝ) 1 := by
  have := (AddCircle.measurableEquivIoc 1 0 u).2
  unfold liftT; simpa using this

lemma abs_liftT_le (u : Torus) : |liftT u| ≤ 1 := by
  have := liftT_mem u
  rw [abs_of_pos this.1]; exact this.2

lemma modOne_liftT (u : Torus) : modOne (liftT u) = u := by
  unfold liftT modOne
  exact (AddCircle.measurableEquivIoc 1 0).symm_apply_apply u

lemma liftT_modOne {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : liftT (modOne x) = x := by
  unfold liftT modOne
  have := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) (by simpa using hx)
  exact congrArg Subtype.val this

lemma zsmul_modOne (s : ℤ) (x : ℝ) : s • modOne x = modOne (s * x) := by
  unfold modOne; rw [← AddCircle.coe_zsmul]; simp

lemma modOne_sub (x y : ℝ) : modOne x - modOne y = modOne (x - y) := by
  unfold modOne; rw [AddCircle.coe_sub]

lemma modOne_add (x y : ℝ) : modOne x + modOne y = modOne (x + y) := by
  unfold modOne; rw [AddCircle.coe_add]

/-- `∫_𝕋 F = ∫_0^1 F(x mod 1) dx`. -/
lemma integral_torus (F : Torus → ℝ) : ∫ u, F u = ∫ x in (0 : ℝ)..1, F (modOne x) := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0 F, zero_add]; rfl

/-- `∫_𝕋 h(lift u) du = ∫_0^1 h`. -/
lemma integral_torus_liftT (h : ℝ → ℝ) : ∫ u, h (liftT u) = ∫ x in (0 : ℝ)..1, h x := by
  rw [integral_torus, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [liftT_modOne hx]

/-- **Theorem** (dividing a lifted torus sample by a real number). For an integer `s ≠ 0`, a real
`s' ≠ 0`, a real `e` and a bounded measurable `g` on `𝕋`,
`∫_𝕋 g(a − lift(s·a + e)/s') da = (1/|s|) Σ_{k < |s|} ∫_𝕋 g((k + (1 − s/s')·lift(u) − e)/s) du`. -/
theorem integral_torus_sub_lift {g : Torus → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) {s : ℤ} (hs : s ≠ 0) {s' : ℝ} (hs' : s' ≠ 0) (e : ℝ) :
    ∫ a, g (a - modOne (liftT (s • a + modOne e) / s')) =
      (∑ k ∈ Finset.range s.natAbs,
        ∫ u, g (modOne ((k + ((1 - s / s') * liftT u - e)) / s))) / s.natAbs := by
  set N := s.natAbs with hNdef
  set G : ℝ → ℝ := fun t => g (modOne ((t - e) / s - liftT (modOne t) / s')) with hGdef
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hN0 : (N : ℝ) ≠ 0 := by simp [N, hs]
  have hGm : Measurable G :=
    hg.comp (measurable_modOne.comp (((measurable_id.sub_const e).div_const _).sub
      ((measurable_liftT.comp measurable_modOne).div_const _)))
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => by
    have h : ∀ S : Set ℝ, volume S ≠ ⊤ → IntegrableOn G S := fun S hS =>
      Measure.integrableOn_of_bounded hS hGm.aestronglyMeasurable (M := C)
        (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hC _)
    exact ⟨h _ (by simp), h _ (by simp)⟩
  have hper : Function.Periodic G s := fun t => by
    simp only [G]
    have h1 : modOne (t + s) = modOne t := modOne_add_int t s
    have h2 : (t + s - e) / s - liftT (modOne t) / s' =
        ((t - e) / s - liftT (modOne t) / s') + ((1 : ℤ) : ℝ) := by
      field_simp; ring
    rw [h1, h2, modOne_add_int]
  have hperN : Function.Periodic G N := by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have : (N : ℝ) = -s := by
        simp only [N, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (show (s : ℝ) < 0 by
          exact_mod_cast hneg)]
      rw [this]; exact hper.neg
    · have : (N : ℝ) = s := by
        simp only [N, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (show (0 : ℝ) < s by
          exact_mod_cast hpos)]
      rw [this]; exact hper
  -- the left side is `s⁻¹ ∫_e^{s+e} G`
  have hL : ∀ x : ℝ, g (modOne x - modOne (liftT (s • modOne x + modOne e) / s')) =
      G (s * x + e) := by
    intro x
    simp only [G]
    rw [zsmul_modOne, modOne_add, modOne_sub]
    congr 3
    field_simp; ring
  rw [integral_torus]
  simp_rw [hL]
  rw [intervalIntegral.integral_comp_mul_add G hsR e]
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
  have key : (s : ℝ)⁻¹ * ∫ t in e..s + e, G t = (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..N, G t := by
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hN : (N : ℝ) = -s := by
        simp only [N, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (show (s : ℝ) < 0 by
          exact_mod_cast hneg)]
      have h1 := hperN.intervalIntegral_add_eq (s + e) 0
      rw [show (s : ℝ) + e + N = e by rw [hN]; ring, zero_add] at h1
      rw [intervalIntegral.integral_symm, h1, show (s : ℝ) = -N by rw [hN]; ring, inv_neg]
      ring
    · have hN : (N : ℝ) = s := by
        simp only [N, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (show (0 : ℝ) < s by
          exact_mod_cast hpos)]
      have h1 := hperN.intervalIntegral_add_eq e 0
      rw [zero_add, show e + (N : ℝ) = s + e by rw [hN]; ring] at h1
      rw [h1, hN]
  rw [key]
  -- split `[0, N]` into unit intervals
  have hsplit : ∫ t in (0 : ℝ)..N, G t = ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), G t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
      (fun k _ => hGi _ _)]
    simp
  rw [hsplit, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := intervalIntegral.integral_comp_add_right G (a := 0) (b := 1) (k : ℝ)
  rw [zero_add, show (1 : ℝ) + k = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at h1
  have h2 := integral_torus_liftT (fun v => g (modOne ((k + ((1 - s / s') * v - e)) / s)))
  rw [← h1, h2, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp only [G]
  rw [show v + (k : ℝ) = v + ((k : ℤ) : ℝ) by simp, modOne_add_int, liftT_modOne hv]
  congr 2
  field_simp
  push_cast
  ring

end FheSchemes
