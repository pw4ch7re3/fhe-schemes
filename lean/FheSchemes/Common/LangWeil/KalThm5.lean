/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.KalLemma5

/-!
# [Kal95, Theorem 5] and [CM06, Theorem 3.3]

Let `L` be algebraically closed, `f ∈ L[X₁,…,X_n]` irreducible of degree `δ`, and let
`ν, ω` satisfy condition (9) of [CM06] ((33) of [Kal95]): the line restriction
`λ = f(X + ν₁, ω₂X + ν₂, …)` has degree `δ` (nonzero leading coefficient) and is separable.

* **[Kal95, Theorem 5]** (`kal95_theorem_5`): there is a nonzero `Ψ ∈ L[Z₂,…,Z_n]` with
  `deg Ψ ≤ Σ_{j=0}^{N} (2(δ−1)δ − j)`, `N + 1 = δ(δ+1)/2`, such that `f_L = χ(X, Y, η)` is
  (absolutely) irreducible whenever `Ψ(η) ≠ 0`.
* **[CM06, Theorem 3.3]** (`cm06_theorem_3_3`): for `1 ≤ D ≤ δ − 1` there is a nonzero
  `Ψ_D` with `deg Ψ_D ≤ δ · Σ_{j=0}^{N} (2Dδ − j)`, `N + 1 = (D+1)(D+2)/2`, such that
  `χ(X, Y, η)` has no factor of degree in `[1, D]` whenever `Ψ_D(η) ≠ 0`.

Our `N` is the number of unknowns `(D+1)(D+2)/2 − 1` of the system (8) of [CM06] (total-degree
constraint `deg h_µ ≤ D − µ`). For [Kal95, Theorem 5] this is smaller than Kaltofen's
`d² − 1` unknowns, so our bound is at most his `3δ⁴/2 − 2δ³ + δ²/2`
(the arithmetic comparison is in `KalBounds`). For [CM06, Theorem 3.3] the bound is exactly the
paper's `Dδ²(D+1)(D+2) − (D²+3D)(D²+3D+2)δ/8`.

Both follow from `bertini_core` applied at the roots `ζ` of `λ`: a factor `g` of `f_L` of
degree `m ≤ D` (normalized by `exists_normal_factor` to be monic of `X`-degree `m`) has
`g(ζ, 0) = 0` for some root `ζ` of `λ`, while `bertini_core` forces the cofactor to vanish at
`(ζ, 0)` too, contradicting the simplicity of `ζ`.
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

lemma totalDegree_aeval_le_of_linear {ι : Type*} [Fintype ι] {n : ℕ}
    (g : ι → MvPolynomial (Fin n) L) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (f : MvPolynomial ι L) : (MvPolynomial.aeval g f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (g i ^ s i).totalDegree ≤ ∑ i, s i := Finset.sum_le_sum fun i _ ↦
        (MvPolynomial.totalDegree_pow _ _).trans (by have := hg i; nlinarith)
    _ ≤ f.totalDegree := by
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma totalDegree_planePoly_le (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω η : Fin r → L) : (planePoly f ν ω η).totalDegree ≤ f.totalDegree := by
  refine totalDegree_aeval_le_of_linear _ (fun i ↦ ?_) f
  have hCX : ∀ (a : L) (k : Fin 2), (MvPolynomial.C a * MvPolynomial.X k :
      MvPolynomial (Fin 2) L).totalDegree ≤ 1 := fun a k ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X k).le)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [planeGen, Fin.cases_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X _).le
      (by rw [MvPolynomial.totalDegree_C]; omega))
  · simp only [planeGen, Fin.cases_succ]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by
      rw [MvPolynomial.totalDegree_C]; omega))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hCX _ _) (hCX _ _))

/-- `χ(X, 0, η) = λ` (the line restriction does not see `η`). -/
lemma specZ_map_constantCoeff (f : MvPolynomial (Fin (r + 1)) L) (ν : Fin (r + 1) → L)
    (ω η : Fin r → L) : (specZ η (chi f ν ω)).map constantCoeff = linePoly f ν ω := by
  have hmap := map_constantCoeff_eq (shape_chi f ν ω).goodY
  rw [lineRestr_chi] at hmap
  have hcomp : (constantCoeff.comp (Polynomial.mapRingHom (MvPolynomial.eval η)) :
      Polynomial (MvPolynomial (Fin r) L) →+* L) =
      (MvPolynomial.eval η).comp constantCoeff := by
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, constantCoeff_apply, coeff_map, coe_mapRingHom]
  rw [specZ, Polynomial.map_map, hcomp, ← Polynomial.map_map, hmap, Polynomial.map_map]
  have : (MvPolynomial.eval η).comp (MvPolynomial.C : L →+* MvPolynomial (Fin r) L) =
      RingHom.id L := by ext; simp
  rw [this, Polynomial.map_id]

/-- **Normalizing a factor** of `P` (with `deg_X toBiv P = δ ≥ deg P`) to be monic of `X`-degree
`deg g` with `deg_Y [X^j] ≤ deg g − j`. -/
lemma exists_normal_factor {P g h : MvPolynomial (Fin 2) L} (hP : P = g * h) {δ : ℕ}
    (hnat : (toBiv P).natDegree = δ) (hδP : P.totalDegree ≤ δ) (hP0 : P ≠ 0) :
    ∃ g' h' : Polynomial (Polynomial L), toBiv P = g' * h' ∧
      g'.natDegree ≤ g.totalDegree ∧ g'.coeff g.totalDegree = 1 ∧
      (∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ g.totalDegree) ∧
      ∃ c : L, c ≠ 0 ∧ g' = C (C c) * toBiv g := by
  classical
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hP; exact hP0 hP
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hP; exact hP0 hP
  have hg1 : (toBiv g) ≠ 0 := fun h0 ↦ hg0 (toBiv.injective (by rw [h0, map_zero]))
  have hh1 : (toBiv h) ≠ 0 := fun h0 ↦ hh0 (toBiv.injective (by rw [h0, map_zero]))
  have hle : ∀ (q : MvPolynomial (Fin 2) L), (toBiv q).natDegree ≤ q.totalDegree := fun q ↦
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      by_contra hne
      have := natDegree_coeff_toBiv_add_le q j hne
      omega
  have hsum : g.totalDegree + h.totalDegree = P.totalDegree := by
    rw [hP, MvPolynomial.totalDegree_mul_of_isDomain hg0 hh0]
  have hmul : toBiv P = (toBiv g) * (toBiv h) := by rw [hP, map_mul]
  have hnd : (toBiv g).natDegree + (toBiv h).natDegree = δ := by rw [← natDegree_mul hg1 hh1, ← hmul, hnat]
  have hga := hle g
  have hhb := hle h
  have hgdeg : (toBiv g).natDegree = g.totalDegree := by omega
  set c := g.coeff (Finsupp.single 0 g.totalDegree)
  have hlead : (toBiv g).coeff g.totalDegree = C c := coeff_toBiv_totalDegree g
  have hc : c ≠ 0 := by
    intro h0
    have : (toBiv g).leadingCoeff = 0 := by rw [leadingCoeff, hgdeg, hlead, h0, map_zero]
    exact hg1 (leadingCoeff_eq_zero.mp this)
  refine ⟨C (C c⁻¹) * (toBiv g), C (C c) * (toBiv h), ?_, ?_, ?_, ?_, c⁻¹, inv_ne_zero hc, rfl⟩
  · rw [hmul]
    have : (C (C c⁻¹) * C (C c) : Polynomial (Polynomial L)) = 1 := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    linear_combination ((toBiv g) * (toBiv h)) * this.symm
  · exact (natDegree_C_mul_le _ _).trans hgdeg.le
  · rw [coeff_C_mul, hlead, ← C_mul, inv_mul_cancel₀ hc, C_1]
  · intro j hj
    rw [coeff_C_mul] at hj ⊢
    have hj' : (toBiv g).coeff j ≠ 0 := fun h0 ↦ hj (by rw [h0, mul_zero])
    have := natDegree_coeff_toBiv_add_le g j hj'
    have h2 : (C c⁻¹ * (toBiv g).coeff j).natDegree ≤ ((toBiv g).coeff j).natDegree := natDegree_C_mul_le _ _
    omega

/-- The contradiction at a simple root `ζ` of `λ`: a factor `g` of `f_L` of degree in
`[1, D]` vanishing at `(ζ, 0)` cannot exist when `bertini_core`'s conclusion holds at `η`. -/
lemma false_of_factor_at_root {f : MvPolynomial (Fin (r + 1)) L} {ν : Fin (r + 1) → L}
    {ω η : Fin r → L} {ζ : L} {D : ℕ}
    (hcore : ∀ g h : Polynomial (Polynomial L), specZ η (chi f ν ω) = g * h →
      ∀ m ≤ D, g.natDegree ≤ m → g.coeff m = 1 →
        (∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ m) → (h.map constantCoeff).eval ζ = 0)
    (hsimple : (linePoly f ν ω).derivative.eval ζ ≠ 0)
    (hnat : (toBiv (planePoly f ν ω η)).natDegree = f.totalDegree)
    {g h : MvPolynomial (Fin 2) L} (hP : planePoly f ν ω η = g * h)
    (hgD : g.totalDegree ≤ D)
    (hζg : ((toBiv g).map constantCoeff).eval ζ = 0) : False := by
  have hP0 : planePoly f ν ω η ≠ 0 := by
    intro h0; apply hsimple
    rw [← specZ_map_constantCoeff f ν ω η, ← toBiv_planePoly, h0, map_zero,
      Polynomial.map_zero, derivative_zero, eval_zero]
  obtain ⟨g', h', hfac, hg'deg, hg'lead, hg'shape, c, hc, hg'⟩ :=
    exists_normal_factor hP hnat (totalDegree_planePoly_le f ν ω η) hP0
  have hfac' : specZ η (chi f ν ω) = g' * h' := by rw [← toBiv_planePoly, hfac]
  have hh := hcore g' h' hfac' g.totalDegree hgD hg'deg hg'lead hg'shape
  have hlin : linePoly f ν ω = g'.map constantCoeff * h'.map constantCoeff := by
    rw [← specZ_map_constantCoeff f ν ω η, hfac', Polynomial.map_mul]
  have hζg' : (g'.map constantCoeff).eval ζ = 0 := by
    rw [hg', Polynomial.map_mul, eval_mul, hζg, mul_zero]
  apply hsimple
  rw [hlin, derivative_mul, eval_add, eval_mul, eval_mul, hζg', hh, mul_zero, zero_mul, add_zero]

/-- `deg_X f_L = δ` under condition (9). -/
lemma natDegree_toBiv_planePoly {f : MvPolynomial (Fin (r + 1)) L} {ν : Fin (r + 1) → L}
    {ω : Fin r → L} (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) (η : Fin r → L) :
    (toBiv (planePoly f ν ω η)).natDegree = f.totalDegree := by
  rw [toBiv_planePoly]
  refine le_antisymm ?_ ?_
  · exact natDegree_map_le.trans (shape_chi f ν ω).natDegree_le
  · refine le_natDegree_of_ne_zero ?_
    rw [specZ, coeff_map, coeff_chi_top]
    simpa using hl

lemma natDegree_linePoly {f : MvPolynomial (Fin (r + 1)) L} {ν : Fin (r + 1) → L}
    {ω : Fin r → L} (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) :
    (linePoly f ν ω).natDegree = f.totalDegree := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hl)
  rw [← specZ_map_constantCoeff f ν ω 0]
  exact natDegree_map_le.trans (natDegree_map_le.trans (shape_chi f ν ω).natDegree_le)

lemma bertini_hyps {f : MvPolynomial (Fin (r + 1)) L}
    {ν : Fin (r + 1) → L} {ω : Fin r → L} (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) :
    (chi f ν ω).natDegree = f.totalDegree ∧ IsUnit ((chi f ν ω).coeff f.totalDegree) := by
  have hlunit : IsUnit ((chi f ν ω).coeff f.totalDegree) := by
    rw [coeff_chi_top]; exact (isUnit_iff_ne_zero.mpr hl).map (C.comp MvPolynomial.C)
  exact ⟨le_antisymm (shape_chi f ν ω).natDegree_le (le_natDegree_of_ne_zero hlunit.ne_zero),
    hlunit⟩

/-- `deg f ≥ 1` for irreducible `f`. -/
lemma totalDegree_pos_of_irreducible' {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f) :
    0 < f.totalDegree := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h | h
  · exfalso
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
    apply hf.not_isUnit
    rw [h]
    have hc : f.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact hf.ne_zero h
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  · exact h

/-- **[CM06, Theorem 3.3]**. -/
theorem cm06_theorem_3_3 [IsAlgClosed L] {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f)
    (ν : Fin (r + 1) → L) (ω : Fin r → L)
    (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) (hsep : (linePoly f ν ω).Separable)
    {D : ℕ} (hD : D < f.totalDegree) :
    ∃ Ψ : MvPolynomial (Fin r) L, Ψ ≠ 0 ∧
      Ψ.totalDegree ≤ f.totalDegree *
        ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (2 * D * f.totalDegree - j) ∧
      ∀ η : Fin r → L, MvPolynomial.eval η Ψ ≠ 0 →
        ∀ g h : MvPolynomial (Fin 2) L, planePoly f ν ω η = g * h →
          1 ≤ g.totalDegree → g.totalDegree ≤ D → False := by
  classical
  set δ := f.totalDegree
  obtain ⟨hdeg, hlead⟩ := bertini_hyps hl
  set R := (linePoly f ν ω).roots.toFinset
  have hcoreζ : ∀ ζ ∈ R, ∃ Ψ : MvPolynomial (Fin r) L, Ψ ≠ 0 ∧
      Ψ.totalDegree ≤ ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (2 * D * δ - j) ∧
      ∀ η : Fin r → L, MvPolynomial.eval η Ψ ≠ 0 →
        ∀ g h : Polynomial (Polynomial L), specZ η (chi f ν ω) = g * h →
          ∀ m ≤ D, g.natDegree ≤ m → g.coeff m = 1 →
            (∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ m) →
              (h.map constantCoeff).eval ζ = 0 := by
    intro ζ hζ
    have hroot : (linePoly f ν ω).eval ζ = 0 := by
      have hlin0 : (linePoly f ν ω) ≠ 0 := fun h0 ↦ hl (by rw [h0, coeff_zero])
      exact (mem_roots hlin0).mp (Multiset.mem_toFinset.mp hζ) |>.eq_zero
    have hsimple : (linePoly f ν ω).derivative.eval ζ ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := ζ) (by simpa using hroot)
      simpa using this
    have hl' : (lineRestr (chi f ν ω)).eval ζ = 0 := by rw [lineRestr_chi]; exact hroot
    have hu' : (lineRestr (chi f ν ω)).derivative.eval ζ ≠ 0 := by
      rw [lineRestr_chi]; exact hsimple
    exact bertini_core (shape_chi f ν ω).goodY hdeg hlead (shape_chi f ν ω).natDegree_coeff_add_le
      (irreducible_chi hf ν ω hl) hl' hu' hD (by nlinarith)
  choose! Ψζ hΨ0 hΨdeg hΨspec using hcoreζ
  refine ⟨∏ ζ ∈ R, Ψζ ζ, Finset.prod_ne_zero_iff.mpr hΨ0, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ ζ ∈ R, (Ψζ ζ).totalDegree
        ≤ ∑ ζ ∈ R, ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (2 * D * δ - j) :=
          Finset.sum_le_sum hΨdeg
      _ = R.card * ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (2 * D * δ - j) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ δ * ∑ j ∈ Finset.range (Fintype.card (Idx D) + 1), (2 * D * δ - j) := by
          refine Nat.mul_le_mul_right _ ?_
          calc R.card ≤ (linePoly f ν ω).roots.card := Multiset.toFinset_card_le _
            _ ≤ (linePoly f ν ω).natDegree := card_roots' _
            _ = δ := natDegree_linePoly hl
  · intro η hη g h hP hg1 hgD
    -- a root `ζ` of `g(X, 0)`
    have hnat := natDegree_toBiv_planePoly hl η
    have hP0 : planePoly f ν ω η ≠ 0 := by
      intro h0; rw [h0, map_zero, natDegree_zero] at hnat
      exact absurd hnat.symm (totalDegree_pos_of_irreducible' hf).ne'
    obtain ⟨g', h', hfac, hg'deg, hg'lead, -, c, hc, hg'⟩ :=
      exists_normal_factor hP hnat (totalDegree_planePoly_le f ν ω η) hP0
    have hg0deg : (g'.map constantCoeff).natDegree = g.totalDegree := by
      refine le_antisymm (natDegree_map_le.trans hg'deg) (le_natDegree_of_ne_zero ?_)
      rw [coeff_map, hg'lead]; simp
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (g'.map constantCoeff) (by
      rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hg0deg; omega), hg0deg]
      exact_mod_cast (by omega : g.totalDegree ≠ 0))
    have hlin : (linePoly f ν ω) = g'.map constantCoeff * h'.map constantCoeff := by
      rw [← specZ_map_constantCoeff f ν ω η, ← toBiv_planePoly, hfac, Polynomial.map_mul]
    have hζR : ζ ∈ R := by
      have hlin0 : (linePoly f ν ω) ≠ 0 := fun h0 ↦ hl (by rw [h0, coeff_zero])
      refine Multiset.mem_toFinset.mpr ((mem_roots hlin0).mpr ?_)
      rw [IsRoot, hlin, eval_mul, hζ.eq_zero, zero_mul]
    have hΨη : MvPolynomial.eval η (Ψζ ζ) ≠ 0 := by
      intro h0; apply hη
      rw [map_prod]; exact Finset.prod_eq_zero hζR h0
    have hsimple : (linePoly f ν ω).derivative.eval ζ ≠ 0 := by
      have hroot : (linePoly f ν ω).eval ζ = 0 := by rw [hlin, eval_mul, hζ.eq_zero, zero_mul]
      have := hsep.aeval_derivative_ne_zero (x := ζ) (by simpa using hroot)
      simpa using this
    refine false_of_factor_at_root (hΨspec ζ hζR η hΨη) hsimple hnat hP hgD ?_
    have : g'.map constantCoeff = C c * (toBiv g).map constantCoeff := by
      rw [hg', Polynomial.map_mul, Polynomial.map_C, Polynomial.constantCoeff_apply, coeff_C_zero]
    have h2 := hζ.eq_zero
    rw [this, eval_mul, eval_C] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc

/-- **[Kal95, Theorem 5]**. -/
theorem kal95_theorem_5 [IsAlgClosed L] {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f)
    (ν : Fin (r + 1) → L) (ω : Fin r → L)
    (hl : (linePoly f ν ω).coeff f.totalDegree ≠ 0) (hsep : (linePoly f ν ω).Separable) :
    ∃ Ψ : MvPolynomial (Fin r) L, Ψ ≠ 0 ∧
      Ψ.totalDegree ≤ ∑ j ∈ Finset.range (Fintype.card (Idx (f.totalDegree - 1)) + 1),
        (2 * (f.totalDegree - 1) * f.totalDegree - j) ∧
      ∀ η : Fin r → L, MvPolynomial.eval η Ψ ≠ 0 → Irreducible (planePoly f ν ω η) := by
  classical
  set δ := f.totalDegree
  have hδ := totalDegree_pos_of_irreducible' hf
  obtain ⟨hdeg, hlead⟩ := bertini_hyps hl
  have hlindeg : (linePoly f ν ω).natDegree = δ := natDegree_linePoly hl
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (linePoly f ν ω) (by
    rw [degree_eq_natDegree (fun h0 ↦ hl (by rw [h0, coeff_zero])), hlindeg]
    exact_mod_cast hδ.ne')
  have hsimple : (linePoly f ν ω).derivative.eval ζ ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := ζ) (by simpa using hζ.eq_zero)
    simpa using this
  have hl' : (lineRestr (chi f ν ω)).eval ζ = 0 := by rw [lineRestr_chi]; exact hζ.eq_zero
  have hu' : (lineRestr (chi f ν ω)).derivative.eval ζ ≠ 0 := by
    rw [lineRestr_chi]; exact hsimple
  obtain ⟨Ψ, hΨ0, hΨdeg, hΨspec⟩ := bertini_core (shape_chi f ν ω).goodY hdeg hlead
    (shape_chi f ν ω).natDegree_coeff_add_le (irreducible_chi hf ν ω hl) hl' hu'
    (D := δ - 1) (ℓ := 2 * (δ - 1) * δ) (by omega) (by nlinarith)
  refine ⟨Ψ, hΨ0, hΨdeg, fun η hη ↦ ?_⟩
  have hnat := natDegree_toBiv_planePoly hl η
  have hP0 : planePoly f ν ω η ≠ 0 := by
    intro h0; rw [h0, map_zero, natDegree_zero] at hnat; omega
  refine ⟨fun hu ↦ ?_, fun g h hP ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit (hu.map (toBiv : MvPolynomial (Fin 2) L ≃ₐ[L] _))
    omega
  · by_contra hnu
    push Not at hnu
    obtain ⟨hgu, hhu⟩ := hnu
    have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hP; exact hP0 hP
    have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hP; exact hP0 hP
    have hpos : ∀ q : MvPolynomial (Fin 2) L, q ≠ 0 → ¬IsUnit q → 1 ≤ q.totalDegree := by
      intro q hq hqu
      by_contra h0
      push Not at h0
      apply hqu
      have hq0 : q.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0]
      have : q.coeff 0 ≠ 0 := by
        intro hc0
        apply hq
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr this).map MvPolynomial.C
    have ha := hpos g hg0 hgu
    have hb := hpos h hh0 hhu
    have hsum : g.totalDegree + h.totalDegree ≤ δ := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hg0 hh0, ← hP]
      exact totalDegree_planePoly_le f ν ω η
    -- `(linePoly f ν ω)(ζ) = 0` so `ζ` is a root of `g(X, 0)` or of `h(X, 0)`
    have hlin : (linePoly f ν ω) = (toBiv g).map constantCoeff * (toBiv h).map constantCoeff := by
      rw [← specZ_map_constantCoeff f ν ω η, ← toBiv_planePoly, hP, map_mul, Polynomial.map_mul]
    have h0 := hζ.eq_zero
    rw [hlin, eval_mul] at h0
    rcases mul_eq_zero.mp h0 with hg | hh
    · exact false_of_factor_at_root (hΨspec η hη) hsimple hnat hP (D := δ - 1) (by omega) hg
    · exact false_of_factor_at_root (hΨspec η hη) hsimple hnat (hP.trans (mul_comm g h)) (D := δ - 1) (by omega) hh

end FheSchemes.LangWeil
