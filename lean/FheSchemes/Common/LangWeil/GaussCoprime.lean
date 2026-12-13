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

namespace FheSchemes.LangWeil

open Polynomial

section Resultant

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- The resultant with formal degrees `(a, b)` versus the default degrees, when `F` has
degree exactly `a`. -/
lemma resultant_eq_pow_mul {F G : R[X]} {a b : ℕ} (hFa : F.natDegree = a)
    (hGb : G.natDegree ≤ b) :
    resultant F G a b = F.coeff a ^ (b - G.natDegree) * resultant F G := by
  obtain ⟨k, rfl⟩ : ∃ k, b = G.natDegree + k := ⟨b - G.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ k le_rfl, ← hFa]
  simp

/-- **A nonzero resultant forces relative primality** (when `F` has a unit leading
coefficient in degree `a`). -/
theorem isRelPrime_of_resultant_ne_zero {F G : R[X]} {a b : ℕ}
    (hFa : F.natDegree = a) (hu : IsUnit (F.coeff a)) (hGb : G.natDegree ≤ b)
    (hres : resultant F G a b ≠ 0) : IsRelPrime F G := by
  intro h hF hG
  set K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  by_cases hd : h.natDegree = 0
  · rw [natDegree_eq_zero] at hd
    obtain ⟨h0, rfl⟩ := hd
    have : h0 ∣ F.coeff a := (C_dvd_iff_dvd_coeff _ _).mp hF a
    exact isUnit_C.mpr (isUnit_of_dvd_unit this hu)
  · exfalso
    apply hres
    have hF0 : F ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hu; exact not_isUnit_zero hu
    have hnc : ¬ IsCoprime (F.map (algebraMap R K)) (G.map (algebraMap R K)) := by
      intro hc
      have hu' := hc.isUnit_of_dvd' (Polynomial.map_dvd _ hF) (Polynomial.map_dvd _ hG)
      have := natDegree_eq_zero_of_isUnit hu'
      rw [natDegree_map_eq_of_injective hinj] at this
      exact hd this
    have hz := (resultant_eq_zero_iff (f := F.map (algebraMap R K))
      (g := G.map (algebraMap R K))).mpr ⟨Or.inl (by
        intro h0; exact hF0 (map_injective _ hinj (by simpa using h0))), hnc⟩
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map] at hz
    have hz' : resultant F G = 0 := hinj (by rw [hz, map_zero])
    rw [resultant_eq_pow_mul hFa hGb, hz', mul_zero]

/-- **Relatively prime polynomials have a nonzero resultant** (over a GCD domain, `F` of
degree exactly `a` with nonzero leading coefficient). -/
theorem resultant_ne_zero_of_isRelPrime [NormalizedGCDMonoid R] {F G : R[X]} {a b : ℕ}
    (hFa : F.natDegree = a) (hc : F.coeff a ≠ 0) (hGb : G.natDegree ≤ b)
    (hrel : IsRelPrime F G) : resultant F G a b ≠ 0 := by
  set K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hF0 : F ≠ 0 := by intro h0; rw [h0, coeff_zero] at hc; exact hc rfl
  have hcop := isCoprime_map_of_isRelPrime (K := K) hrel (Or.inl hF0)
  have hres := (resultant_eq_zero_iff (f := F.map (algebraMap R K))
    (g := G.map (algebraMap R K))).not.mpr (fun h ↦ h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  rw [resultant_eq_pow_mul hFa hGb]
  exact mul_ne_zero (pow_ne_zero _ hc) (fun h ↦ hres (by rw [h, map_zero]))

end Resultant

end FheSchemes.LangWeil
