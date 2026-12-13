/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage
import FheSchemes.Common.Probability.Subgaussian

/-!
# Restarting until success: conditioning a `PMF` on an event

An algorithm that "restarts" until its coins `c ← C` satisfy `c ∈ s` outputs `k(c)` with `c`
distributed as `C` conditioned on `s`, i.e. `(C.filter s h).map k`.

* `probTrue_filter_map_bind`: `Pr[F(k(c)) = true] = E[1_s·Pr[F(k(c))]] / Pr[s]`.
* `tsum_indicator_bind_mul`, `tsum_indicator_map_mul`: the numerator over a two-stage sample.
-/

namespace FheSchemes

open PMF

variable {α β γ : Type*}

theorem probTrue_filter_map_bind (C : PMF α) (s : Set α) (h : ∃ a ∈ s, a ∈ C.support)
    (k : α → β) (F : β → PMF Bool) :
    probTrue (((C.filter s h).map k).bind F)
      = (∑' a, s.indicator C a * F (k a) true).toReal / (∑' a, s.indicator C a).toReal := by
  unfold probTrue
  rw [bind_map, bind_apply]
  simp only [Function.comp, filter_apply]
  rw [show (∑' a, s.indicator C a * (∑' a', s.indicator C a')⁻¹ * F (k a) true)
      = (∑' a, s.indicator C a * F (k a) true) * (∑' a', s.indicator C a')⁻¹ by
    rw [← ENNReal.tsum_mul_right]; congr 1; funext a; ring]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

/-- The indicator of an event under a two-stage sample. -/
theorem tsum_indicator_bind_mul (P : PMF α) (K : α → PMF β) (s : Set β) (g : β → ENNReal) :
    ∑' b, s.indicator (P.bind K) b * g b = ∑' a, P a * ∑' b, s.indicator (K a) b * g b := by
  have : ∀ b, s.indicator (P.bind K) b * g b = (P.bind K) b * (s.indicator g b) := by
    intro b; by_cases hb : b ∈ s <;> simp [hb]
  simp_rw [this, tsum_bind_mul]
  congr 1; funext a; congr 1; congr 1; funext b
  by_cases hb : b ∈ s <;> simp [hb]

theorem tsum_indicator_map_mul (P : PMF α) (f : α → β) (s : Set β) (g : β → ENNReal) :
    ∑' b, s.indicator (P.map f) b * g b = ∑' a, P a * s.indicator g (f a) := by
  rw [← bind_pure_comp, tsum_indicator_bind_mul]
  congr 1; funext a; congr 1
  have : ∀ b, s.indicator ((pure ∘ f) a) b * g b = (PMF.pure (f a)) b * s.indicator g b := by
    intro b; by_cases hb : b ∈ s <;> simp [hb]
  simp_rw [this, tsum_pure_mul]

end FheSchemes
