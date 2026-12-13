/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Relative primality passes to the fraction field (Gauss's lemma)

For a GCD domain `R` with fraction field `K`, polynomials `f, g ∈ R[X]` without a common
non-unit factor stay coprime in `K[X]`. Used in the plane Bézout bound (proof of
[CM06, Lemma 2.2]) to show that the resultant of two relatively prime bivariate polynomials
is nonzero.
-/

namespace FheSchemes.LangWeil

open Polynomial IsLocalization
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem isCoprime_map_of_isRelPrime {f g : R[X]} (h : IsRelPrime f g) (h0 : f ≠ 0 ∨ g ≠ 0) :
    IsCoprime (f.map (algebraMap R K)) (g.map (algebraMap R K)) := by
  rw [← isRelPrime_iff_isCoprime]
  intro p hpf hpg
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hp0 : p ≠ 0 := by
    rintro rfl
    rcases h0 with hf | hg
    · exact hf (map_injective _ hinj (by simpa using zero_dvd_iff.mp hpf))
    · exact hg (map_injective _ hinj (by simpa using zero_dvd_iff.mp hpg))
  set P := (integerNormalization R⁰ p).primPart
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec R⁰ p
  have hb0 : algebraMap R K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  -- `P.map ∣ p`
  have hPp : P.map (algebraMap R K) ∣ p := by
    have h1 : P.map (algebraMap R K) ∣ (integerNormalization R⁰ p).map (algebraMap R K) :=
      Polynomial.map_dvd _ (primPart_dvd _)
    rw [hbp, Algebra.smul_def, Polynomial.algebraMap_apply] at h1
    obtain ⟨r, hr⟩ := h1
    refine ⟨C (algebraMap R K b)⁻¹ * r, ?_⟩
    calc p = C (algebraMap R K b)⁻¹ * (C (algebraMap R K b) * p) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0, C_1, one_mul]
      _ = _ := by rw [hr]; ring
  have hPf : P ∣ f := (isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map
    (hPp.trans hpf)
  have hPg : P ∣ g := (isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map
    (hPp.trans hpg)
  exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hp0 (h hPf hPg)

end FheSchemes.LangWeil
