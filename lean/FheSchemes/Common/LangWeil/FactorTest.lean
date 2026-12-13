/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.TruncRoot
import FheSchemes.Common.LangWeil.WeightedDet
import FheSchemes.Common.LangWeil.GaussCoprime

/-!
# The linear system (8) of [CM06, §3.1] and [CM06, Lemma 3.1]

Let `α ∈ S[Y]` be a truncated root of `χ ∈ S[Y][X]` (`χ(α, Y) ≡ 0 mod Y^{ℓ+1}`). Step L of the
algorithm of [CM06, §3.1] looks for a polynomial
`g = X^D + Σ_{µ < D} h_µ(Y) X^µ`, `deg h_µ ≤ D − µ` (so `deg g ≤ D`) with
`g(α, Y) ≡ 0 mod Y^{ℓ+1}`; writing `h_µ = Σ_η u_{µ,η} Y^η` this is the linear system (8)
in the `(D+1)(D+2)/2 − 1` unknowns `u_{µ,η}`, one equation per power `Y^k`, `0 ≤ k ≤ ℓ`.

[CM06, Lemma 3.1] states that `χ` has a factor of degree `≤ D` iff (8) is solvable. We use the
two halves separately:
* `no_solution_of_irreducible` (the "if" half, with denominators cleared): if `χ` is
  irreducible of degree `δ > D` with unit leading coefficient and `ℓ ≥ Dδ`, then
  `A u = c·b` forces `c = 0` (via `Res_X(χ, g) ≡ 0 mod Y^{ℓ+1}` and `deg Res ≤ Dδ`);
* `solution_of_factor` (the "only if" half): a factor `g` of degree `m ≤ D` vanishing at the
  root gives the solution `X^{D−m}·g`.

We take the order of approximation `ℓ` as a parameter; the paper's `ℓ_max = 2Dδ` is one
admissible choice (`ℓ ≥ Dδ` suffices, since `deg_Y Res_X(χ, g) ≤ Dδ`).
-/

namespace FheSchemes.LangWeil

open Polynomial

/-- Unknowns of (8): pairs `(µ, η)` with `µ < D`, `µ + η ≤ D`. -/
abbrev Idx (D : ℕ) : Type := {p : Fin D × Fin (D + 1) // (p.1 : ℕ) + p.2 ≤ D}

instance (D : ℕ) : Fintype (Idx D) := Subtype.fintype _
instance (D : ℕ) : DecidableEq (Idx D) := inferInstanceAs (DecidableEq (Subtype _))

variable {S : Type*} [CommRing S]

/-- The candidate `g = c·X^D + Σ u_{µ,η} Y^η X^µ` of (8) (with `c = 1` in the paper). -/
noncomputable def gpoly (D : ℕ) (c : S) (u : Idx D → S) : Polynomial (Polynomial S) :=
  C (C c) * X ^ D + ∑ p : Idx D, C (C (u p) * X ^ (p.1.2 : ℕ)) * X ^ (p.1.1 : ℕ)

/-- Coefficient matrix of (8): `A_{k,(µ,η)} = [Y^k] Y^η α^µ`. -/
noncomputable def sysA (D ℓ : ℕ) (α : Polynomial S) : Fin (ℓ + 1) → Idx D → S :=
  fun k p ↦ (X ^ (p.1.2 : ℕ) * α ^ (p.1.1 : ℕ)).coeff k

/-- Right-hand side of (8): `b_k = −[Y^k] α^D`. -/
noncomputable def sysB (D ℓ : ℕ) (α : Polynomial S) : Fin (ℓ + 1) → S :=
  fun k ↦ -(α ^ D).coeff k

lemma eval_gpoly (D : ℕ) (c : S) (u : Idx D → S) (α : Polynomial S) :
    (gpoly D c u).eval α = C c * α ^ D + ∑ p : Idx D, C (u p) * (X ^ (p.1.2 : ℕ) *
      α ^ (p.1.1 : ℕ)) := by
  simp only [gpoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- (8) with right-hand side scaled by `c` holds iff `Y^{ℓ+1} ∣ g(α)`. -/
theorem sys_iff (D ℓ : ℕ) (c : S) (u : Idx D → S) (α : Polynomial S) :
    (∀ k, ∑ p, sysA D ℓ α k p * u p = c * sysB D ℓ α k) ↔
      X ^ (ℓ + 1) ∣ (gpoly D c u).eval α := by
  rw [X_pow_dvd_iff, eval_gpoly]
  constructor
  · intro h d hd
    have := h ⟨d, hd⟩
    simp only [sysA, sysB] at this
    rw [coeff_add, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul]
    rw [Finset.sum_congr rfl fun p _ ↦ mul_comm _ _, this]
    ring
  · intro h k
    have := h k k.isLt
    rw [coeff_add, coeff_C_mul, finsetSum_coeff] at this
    simp only [coeff_C_mul] at this
    simp only [sysA, sysB]
    rw [Finset.sum_congr rfl fun p _ ↦ mul_comm _ _]
    linear_combination this

/-- Shape of `g`: the `X^j`-coefficient has `Y`-degree at most `D − j`. -/
lemma gpoly_shape (D : ℕ) (c : S) (u : Idx D → S) (j : ℕ)
    (hj : (gpoly D c u).coeff j ≠ 0) : ((gpoly D c u).coeff j).natDegree + j ≤ D := by
  classical
  have hcoef : (gpoly D c u).coeff j = (if j = D then C c else 0) +
      ∑ p : Idx D, if (p.1.1 : ℕ) = j then C (u p) * X ^ (p.1.2 : ℕ) else 0 := by
    simp only [gpoly, coeff_add, coeff_C_mul_X_pow, finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> first | rfl | (exfalso; omega)
  have hjD : j ≤ D := by
    by_contra hjD
    apply hj
    rw [hcoef, if_neg (by omega), zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [if_neg]; have := p.1.1.isLt; omega
  rw [hcoef] at hj ⊢
  have : (((if j = D then C c else 0) + ∑ p : Idx D,
      if (p.1.1 : ℕ) = j then C (u p) * X ^ (p.1.2 : ℕ) else 0 : Polynomial S)).natDegree ≤
      D - j := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
      split_ifs with h
      · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := p.2; omega
      · simp
  omega

lemma natDegree_gpoly_le (D : ℕ) (c : S) (u : Idx D → S) : (gpoly D c u).natDegree ≤ D := by
  refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact p.1.1.isLt.le

lemma coeff_gpoly_D (D : ℕ) (c : S) (u : Idx D → S) : (gpoly D c u).coeff D = C c := by
  rw [gpoly, coeff_add, coeff_C_mul_X_pow, if_pos rfl, finsetSum_coeff,
    Finset.sum_eq_zero fun p _ ↦ ?_, add_zero]
  rw [coeff_C_mul_X_pow, if_neg]; have := p.1.1.isLt; omega

/-- **"If" half of [CM06, Lemma 3.1]**, denominators cleared. Let `χ ∈ S[Y][X]` (`S` a
domain with `S[Y]` a UFD) be irreducible, of `X`-degree `δ` with unit leading coefficient and
`deg_Y [X^j]χ ≤ δ − j`; let `Y^{ℓ+1} ∣ χ(α)`, `D < δ`, `Dδ ≤ ℓ`. If `A u = c·b`, then `c = 0`. -/
theorem no_solution_of_irreducible [IsDomain S] [UniqueFactorizationMonoid (Polynomial S)]
    {χ : Polynomial (Polynomial S)} (hirr : Irreducible χ) {δ : ℕ} (hdeg : χ.natDegree = δ)
    (hlead : IsUnit (χ.coeff δ)) (hshape : ∀ j, χ.coeff j ≠ 0 → (χ.coeff j).natDegree + j ≤ δ)
    {α : Polynomial S} {ℓ D : ℕ} (hα : X ^ (ℓ + 1) ∣ χ.eval α) (hD : D < δ) (hℓ : D * δ ≤ ℓ)
    {c : S} {u : Idx D → S} (hsys : ∀ k, ∑ p, sysA D ℓ α k p * u p = c * sysB D ℓ α k) :
    c = 0 := by
  classical
  let _ : StrongNormalizationMonoid (Polynomial S) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid (Polynomial S) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  by_contra hc
  set g := gpoly D c u
  have hgα : X ^ (ℓ + 1) ∣ g.eval α := (sys_iff D ℓ c u α).mp hsys
  have hgD : g.coeff D = C c := coeff_gpoly_D D c u
  have hg0 : g ≠ 0 := by
    intro h; rw [h, coeff_zero] at hgD; exact hc (C_eq_zero.mp hgD.symm)
  -- `χ` and `g` are relatively prime
  have hrel : IsRelPrime χ g := by
    intro d hdχ hdg
    obtain ⟨e, he⟩ := hdχ
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · exact hu
    · exfalso
      have hχg : χ ∣ g := by
        obtain ⟨v, hv⟩ := hu
        exact (Associated.dvd ⟨v, by rw [he, ← hv]⟩ : d ∣ χ) |> fun _ ↦
          (⟨↑v⁻¹ * (hdg.choose), by
            have := hdg.choose_spec
            rw [he, ← hv]
            calc g = d * hdg.choose := this
              _ = d * ↑v * (↑v⁻¹ * hdg.choose) := by
                rw [mul_assoc, ← mul_assoc (↑v : Polynomial (Polynomial S)),
                  Units.mul_inv, one_mul]⟩)
      obtain ⟨q, hq⟩ := hχg
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hg0 hq
      have hχ0 : χ ≠ 0 := hirr.ne_zero
      have := natDegree_mul hχ0 hq0
      rw [← hq, hdeg] at this
      have hgle : g.natDegree ≤ D := natDegree_gpoly_le D c u
      omega
  have hres := resultant_ne_zero_of_isRelPrime (a := δ) (b := D) hdeg
    (hlead.ne_zero) (natDegree_gpoly_le D c u) hrel
  apply hres
  -- `Res ≡ 0 mod Y^{ℓ+1}` and `deg Res ≤ Dδ ≤ ℓ`
  have hδ : δ ≠ 0 := by omega
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant χ g hdeg.le
    (natDegree_gpoly_le D c u) (Or.inl hδ)
  have hdvd : X ^ (ℓ + 1) ∣ resultant χ g δ D := by
    have := congrArg (eval α) hpq
    rw [eval_C, eval_add, eval_mul, eval_mul] at this
    rw [← this]
    exact dvd_add (dvd_mul_of_dvd_left hα _) (dvd_mul_of_dvd_left hgα _)
  have hdegR : (resultant χ g δ D).natDegree ≤ δ * D :=
    natDegree_resultant_le χ g δ D hshape (gpoly_shape D c u)
  by_contra hR
  have := natDegree_le_of_dvd hdvd hR
  rw [natDegree_X_pow] at this
  rw [mul_comm] at hdegR
  omega

/-- The unknowns read off a polynomial of `X`-degree `≤ D`. -/
noncomputable def coeffsOf (D : ℕ) (g : Polynomial (Polynomial S)) : Idx D → S :=
  fun p ↦ (g.coeff p.1.1).coeff p.1.2

/-- A polynomial with `X^D`-coefficient `1` and `deg_Y [X^j]g ≤ D − j` is `gpoly D 1 (coeffsOf g)`. -/
lemma gpoly_coeffsOf {D : ℕ} {g : Polynomial (Polynomial S)} (hdeg : g.natDegree ≤ D)
    (hlead : g.coeff D = 1) (hshape : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ D) :
    gpoly D 1 (coeffsOf D g) = g := by
  classical
  ext1; ext j : 1
  rw [gpoly, coeff_add, coeff_C_mul_X_pow, finsetSum_coeff, map_one]
  rcases lt_trichotomy j D with hjlt | rfl | hjgt
  · rw [if_neg (by omega), zero_add]
    have hsum : ∑ p : Idx D, (C (C (coeffsOf D g p) * X ^ (p.1.2 : ℕ)) *
        X ^ (p.1.1 : ℕ)).coeff j = ∑ η ∈ Finset.range (D - j + 1),
          C ((g.coeff j).coeff η) * X ^ η := by
      rw [Finset.sum_congr rfl fun p _ ↦ coeff_C_mul_X_pow _ _ _, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun p ↦ (p.1.2 : ℕ))
        (fun η ↦ ⟨(⟨j, hjlt⟩, ⟨min η (D - j), by omega⟩), by simp only; omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_range]; have := p.2; omega
      · intro η _; simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; simp only; omega
        · apply Fin.ext; simp only; have := p.2; omega
      · intro η hη
        simp only [Finset.mem_range] at hη
        simp only; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        subst hp
        rfl
    rw [hsum]
    refine (as_sum_range_C_mul_X_pow' _ ?_).symm
    by_cases h0 : g.coeff j = 0
    · rw [h0, natDegree_zero]; omega
    · have := hshape j h0; omega
  · rw [if_pos rfl, hlead, Finset.sum_eq_zero fun p _ ↦ ?_, add_zero]
    rw [coeff_C_mul_X_pow, if_neg]; have := p.1.1.isLt; omega
  · rw [if_neg (by omega), zero_add, Finset.sum_eq_zero fun p _ ↦ ?_,
      coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [coeff_C_mul_X_pow, if_neg]; have := p.1.1.isLt; omega

/-- **"Only if" half of [CM06, Lemma 3.1].** Let `χ = g·h` where `g` has `X`-degree `m ≤ D`,
`X^m`-coefficient `1` and `deg_Y [X^j]g ≤ m − j`, let `Y^{ℓ+1} ∣ χ(α)` and let `h(α)` have a
unit constant term. Then the coefficients of `X^{D−m}·g` solve (8). -/
theorem solution_of_factor {χ g h : Polynomial (Polynomial S)} (hfac : χ = g * h)
    {α : Polynomial S} {ℓ : ℕ} (hα : X ^ (ℓ + 1) ∣ χ.eval α)
    (hh : IsUnit ((h.eval α).coeff 0)) {m D : ℕ} (hmD : m ≤ D) (hgdeg : g.natDegree ≤ m)
    (hglead : g.coeff m = 1) (hgshape : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ m) :
    ∀ k, ∑ p, sysA D ℓ α k p * coeffsOf D (X ^ (D - m) * g) p = 1 * sysB D ℓ α k := by
  set g' := X ^ (D - m) * g
  have hg'deg : g'.natDegree ≤ D :=
    (natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := Polynomial S) (D - m); omega)
  have hg'lead : g'.coeff D = 1 := by
    rw [coeff_X_pow_mul', if_pos (by omega), show D - (D - m) = m by omega, hglead]
  have hg'shape : ∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ D := by
    intro j hj
    rw [coeff_X_pow_mul'] at hj ⊢
    split_ifs at hj ⊢ with hjm
    · have := hgshape _ hj; omega
    · exact absurd rfl hj
  rw [sys_iff, gpoly_coeffsOf hg'deg hg'lead hg'shape]
  have hgα := X_pow_dvd_eval_of_factor hfac hα hh
  rw [eval_mul]
  exact dvd_mul_of_dvd_right hgα _

/-- Specializing the coefficients commutes with forming (8). -/
lemma sysA_map {S' : Type*} [CommRing S'] (φ : S →+* S') (D ℓ : ℕ) (α : Polynomial S) (k p) :
    sysA D ℓ (α.map φ) k p = φ (sysA D ℓ α k p) := by
  simp only [sysA, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]

lemma sysB_map {S' : Type*} [CommRing S'] (φ : S →+* S') (D ℓ : ℕ) (α : Polynomial S) (k) :
    sysB D ℓ (α.map φ) k = φ (sysB D ℓ α k) := by
  simp only [sysB, map_neg, ← coeff_map, Polynomial.map_pow]

end FheSchemes.LangWeil
