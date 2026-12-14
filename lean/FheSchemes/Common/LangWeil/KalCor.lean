import FheSchemes.Common.LangWeil.KalUpsilon
import FheSchemes.Common.LangWeil.KalBounds
import FheSchemes.Common.LangWeil.Basic
import FheSchemes.Common.LangWeil.FamilyBezout

/-!
# Counting bad planes over `𝔽_q`: [CM06, Corollaries 3.2 and 3.4]

For `f ∈ 𝔽_q[X₁, …, X_n]` absolutely irreducible of degree `δ`, the restriction
`f_L = f(X + ν₁, ω₂X + η₂Y + ν₂, …)` to the plane (10) of parameters
`(ν, ω, η) ∈ 𝔽_q^{3n−2}`:

* `cm06_corollary_3_2`: for at most `(3δ⁴/2 − 2δ³ + 5δ²/2) q^{3n−3}` parameters `f_L` is not
  absolutely irreducible;
* `cm06_corollary_3_4`: for at most
  `(D³δ² − D⁴δ/8 − 3D³δ/4 + 3D²δ² − 11D²δ/8 + 2Dδ² − 3Dδ/4 + 2δ²) q^{3n−3}` parameters `f_L`
  has a factor over `𝔽̄_q` of degree in `[1, D]`.

**Remark (finding).** [CM06, §3] forms `Ξ := Υ(V, W)·Ψ(Z)` and treats it as one polynomial in
`3n − 2` indeterminates. But `Ψ` (from [Kal95, Theorem 5] or Theorem 3.3) is constructed for
fixed `(ν, ω)`, so `Ξ` is not a polynomial in `(ν, ω, η)` as stated. The count is done here
fiberwise: at most `deg Υ · q^{2n−2}` pairs `(ν, ω)` have `Υ(ν, ω) = 0`, each giving at most
`q^{n−1}` parameters, and every other pair gives at most `deg Ψ · q^{n−2}` bad `η`
(Schwartz–Zippel); the total is the same `(deg Υ + deg Ψ) q^{3n−3}`.
-/

namespace FheSchemes.LangWeil

open Finset

/-- `map` commutes with substitution. -/
lemma map_aeval_mv {ι σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ι → MvPolynomial σ R) (f : MvPolynomial ι R) :
    MvPolynomial.map φ (MvPolynomial.aeval g f) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.map φ (g i)) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]

/-- The plane restriction commutes with extending scalars. -/
lemma map_planePoly {F K : Type*} [Field F] [Field K] [Algebra F K] {r : ℕ}
    (f : MvPolynomial (Fin (r + 1)) F) (ν : Fin (r + 1) → F) (ω η : Fin r → F) :
    MvPolynomial.map (algebraMap F K) (planePoly f ν ω η) =
      planePoly (MvPolynomial.map (algebraMap F K) f) (algebraMap F K ∘ ν)
        (algebraMap F K ∘ ω) (algebraMap F K ∘ η) := by
  rw [planePoly, planePoly, map_aeval_mv]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [planeGen]
  · simp [planeGen]

open Classical in
/-- **Schwartz–Zippel for `𝔽_q`-points of a polynomial over an extension**:
`#{x ∈ 𝔽_q^σ : p(x) = 0} · q ≤ deg p · q^{#σ}`. -/
theorem card_zeros_mul_le {σ F K : Type*} [Fintype σ] [DecidableEq σ] [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    #{x : σ → F | MvPolynomial.eval (fun i ↦ algebraMap F K (x i)) p = 0} * Fintype.card F ≤
      p.totalDegree * Fintype.card F ^ Fintype.card σ := by
  classical
  set N := Fintype.card σ
  set e := Fintype.equivFin σ
  set p' := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h0; apply hp
    exact MvPolynomial.rename_injective _ e.injective (by rw [map_zero]; exact h0)
  have hdeg : p'.totalDegree = p.totalDegree := MvPolynomial.totalDegree_renameEquiv e p
  set S : Finset K := univ.map ⟨algebraMap F K, (algebraMap F K).injective⟩
  have hS : #S = Fintype.card F := by simp [S]
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hp' S
  have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [hS, hdeg, div_le_div_iff₀ (by positivity) hq] at hSZ
  -- inject the zero set into the filtered `piFinset`
  have hcard : #{x : σ → F | MvPolynomial.eval (fun i ↦ algebraMap F K (x i)) p = 0} ≤
      #{y ∈ Fintype.piFinset fun _ ↦ S | MvPolynomial.eval y p' = 0} := by
    refine card_le_card_of_injOn (fun x j ↦ algebraMap F K (x (e.symm j))) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [coe_filter, Fintype.mem_piFinset, Set.mem_setOf_eq]
      refine ⟨fun j ↦ by simp [S], ?_⟩
      have hfun : ((fun j ↦ algebraMap F K (x (e.symm j))) ∘ e) = fun i ↦ algebraMap F K (x i) := by
        funext i; simp
      rw [MvPolynomial.eval_rename, hfun]; exact hx
    · intro x _ y _ hxy
      funext i
      have := congrFun hxy (e i)
      simpa using this
  have key : (#{x : σ → F | MvPolynomial.eval (fun i ↦ algebraMap F K (x i)) p = 0} : ℚ≥0) *
      Fintype.card F ≤ p.totalDegree * Fintype.card F ^ N := by
    calc _ ≤ (#{y ∈ Fintype.piFinset fun _ ↦ S | MvPolynomial.eval y p' = 0} : ℚ≥0) *
          Fintype.card F := by gcongr
      _ ≤ _ := by simpa [N, Fintype.card_fin] using hSZ
  exact_mod_cast key

section Count

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K] {r : ℕ}

open Classical in
/-- **Fiberwise count** ([CM06, §3], proof of Corollaries 3.2 and 3.4). If `Υ ≠ 0` and for every
`(ν, ω)` with `Υ(ν, ω) ≠ 0` some nonzero `Ψ` of degree `≤ B` rules out `Bad ν ω η` wherever
`Ψ(η) ≠ 0`, then at most `(deg Υ + B) q^{3r}` parameters are bad. -/
theorem card_bad_le (hr : 1 ≤ r)
    (Bad : (Fin (r + 1) → F) → (Fin r → F) → (Fin r → F) → Prop)
    [∀ a b c, Decidable (Bad a b c)]
    {Υ : MvPolynomial (GV r) K} (hΥ : Υ ≠ 0) (B : ℕ)
    (hgood : ∀ ν ω, MvPolynomial.eval (Sum.elim (algebraMap F K ∘ ν) (algebraMap F K ∘ ω)) Υ ≠ 0 →
      ∃ Ψ : MvPolynomial (Fin r) K, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ B ∧
        ∀ η, MvPolynomial.eval (algebraMap F K ∘ η) Ψ ≠ 0 → ¬ Bad ν ω η) :
    #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) | Bad t.1.1 t.1.2 t.2} ≤
      (Υ.totalDegree + B) * Fintype.card F ^ (3 * r) := by
  classical
  set q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  -- zeros of `Υ` among the pairs `(ν, ω)`
  set Z : Finset ((Fin (r + 1) → F) × (Fin r → F)) :=
    {p | MvPolynomial.eval (Sum.elim (algebraMap F K ∘ p.1) (algebraMap F K ∘ p.2)) Υ = 0}
  have hZ : #Z ≤ Υ.totalDegree * q ^ (2 * r) := by
    have hSZ := card_zeros_mul_le (F := F) hΥ
    have hcardσ : Fintype.card (GV r) = 2 * r + 1 := by
      simp [GV, Fintype.card_sum]; ring
    rw [hcardσ] at hSZ
    have hZx : #Z = #{x : GV r → F | MvPolynomial.eval (fun i ↦ algebraMap F K (x i)) Υ = 0} := by
      refine Finset.card_nbij' (fun p ↦ Sum.elim p.1 p.2) (fun x ↦ (x ∘ Sum.inl, x ∘ Sum.inr))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Z, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
        have hfun : (fun i ↦ algebraMap F K (Sum.elim p.1 p.2 i)) =
            Sum.elim (algebraMap F K ∘ p.1) (algebraMap F K ∘ p.2) := by
          funext i; cases i <;> rfl
        rw [hfun]; exact hp
      · intro x hx
        simp only [Z, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        have hfun : Sum.elim (algebraMap F K ∘ (x ∘ Sum.inl)) (algebraMap F K ∘ (x ∘ Sum.inr)) =
            (fun i ↦ algebraMap F K (x i)) := by
          funext i; cases i <;> rfl
        rw [hfun]; exact hx
      · intro p _; rfl
      · intro x _; funext i; cases i <;> rfl
    rw [← hZx, pow_succ, ← mul_assoc] at hSZ
    exact Nat.le_of_mul_le_mul_right hSZ hq
  -- fibers
  have hfib : ∀ p : (Fin (r + 1) → F) × (Fin r → F),
      #{η : Fin r → F | Bad p.1 p.2 η} ≤ (if p ∈ Z then q ^ r else 0) + B * q ^ (r - 1) := by
    intro p
    by_cases hp : p ∈ Z
    · rw [if_pos hp]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine (card_le_univ _).trans ?_
      simp [q]
    · rw [if_neg hp, zero_add]
      have hΥp : MvPolynomial.eval (Sum.elim (algebraMap F K ∘ p.1) (algebraMap F K ∘ p.2)) Υ ≠ 0 :=
        by simpa [Z] using hp
      obtain ⟨Ψ, hΨ0, hΨdeg, hΨ⟩ := hgood p.1 p.2 hΥp
      have hsub : #{η : Fin r → F | Bad p.1 p.2 η} ≤
          #{η : Fin r → F | MvPolynomial.eval (fun i ↦ algebraMap F K (η i)) Ψ = 0} := by
        refine card_le_card fun η hη ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hη ⊢
        by_contra h0
        exact hΨ η h0 hη
      have hSZ := card_zeros_mul_le (F := F) hΨ0
      rw [Fintype.card_fin] at hSZ
      have h2 : #{η : Fin r → F | MvPolynomial.eval (fun i ↦ algebraMap F K (η i)) Ψ = 0} * q ≤
          (B * q ^ (r - 1)) * q := by
        calc _ ≤ Ψ.totalDegree * q ^ r := hSZ
          _ ≤ B * q ^ r := Nat.mul_le_mul_right _ hΨdeg
          _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
      exact hsub.trans (Nat.le_of_mul_le_mul_right h2 hq)
  -- sum over the fibers
  have hsplit : #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) | Bad t.1.1 t.1.2 t.2} =
      ∑ p : (Fin (r + 1) → F) × (Fin r → F), #{η : Fin r → F | Bad p.1 p.2 η} := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [card_filter]
  rw [hsplit]
  calc ∑ p : (Fin (r + 1) → F) × (Fin r → F), #{η : Fin r → F | Bad p.1 p.2 η}
      ≤ ∑ p : (Fin (r + 1) → F) × (Fin r → F),
          ((if p ∈ Z then q ^ r else 0) + B * q ^ (r - 1)) := Finset.sum_le_sum fun p _ ↦ hfib p
    _ = #Z * q ^ r + q ^ (2 * r + 1) * (B * q ^ (r - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        congr 2
        · congr 1; ext; simp
        · rw [← pow_add]; show Fintype.card F ^ _ = Fintype.card F ^ _; congr 1; ring
    _ ≤ Υ.totalDegree * q ^ (2 * r) * q ^ r + q ^ (2 * r + 1) * (B * q ^ (r - 1)) := by
        gcongr
    _ = (Υ.totalDegree + B) * q ^ (3 * r) := by
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

end Count

section Corollaries

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

local notation "𝔽̄" => AlgebraicClosure F

open Classical in
/-- **[CM06, Corollary 3.2]**: for `f` absolutely irreducible of degree `δ` in `n = r + 1 ≥ 2`
variables, at most `(2δ² + ∑_{j=0}^{δ(δ+1)/2−1} (2(δ−1)δ − j)) q^{3n−3}` parameters
`(ν, ω, η) ∈ 𝔽_q^{3n−2}` give a plane restriction (10) that is not absolutely irreducible. -/
theorem cm06_corollary_3_2 (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F}
    (hf : AbsIrreducible f) :
    #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2)} ≤
      (2 * f.totalDegree ^ 2 + ∑ j ∈ range (Fintype.card (Idx (f.totalDegree - 1)) + 1),
        (2 * (f.totalDegree - 1) * f.totalDegree - j)) * Fintype.card F ^ (3 * r) := by
  set fb := MvPolynomial.map (algebraMap F 𝔽̄) f
  have hδ : fb.totalDegree = f.totalDegree := totalDegree_map_algebraMap f
  have hfb : Irreducible fb := hf
  refine (card_bad_le (K := 𝔽̄) hr (fun ν ω η ↦ ¬ AbsIrreducible (planePoly f ν ω η))
    (upsilon_ne_zero hfb) (∑ j ∈ range (Fintype.card (Idx (f.totalDegree - 1)) + 1),
        (2 * (f.totalDegree - 1) * f.totalDegree - j)) fun ν ω hΥ ↦ ?_).trans ?_
  · obtain ⟨hl, hsep⟩ := upsilon_spec _ _ hΥ
    obtain ⟨Ψ, hΨ0, hΨdeg, hΨ⟩ := kal95_theorem_5 hfb _ _ hl hsep
    rw [hδ] at hΨdeg
    refine ⟨Ψ, hΨ0, hΨdeg, fun η hη hbad ↦ hbad ?_⟩
    have := hΨ _ hη
    rw [AbsIrreducible, map_planePoly]
    exact this
  · have := totalDegree_upsilon_le fb
    rw [hδ] at this
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right this _)

open Classical in
/-- **[CM06, Corollary 3.2]** with the paper's constant:
`#bad ≤ (3δ⁴/2 − 2δ³ + 5δ²/2) q^{3n−3}` (stated multiplied by `2`). -/
theorem cm06_corollary_3_2' (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F}
    (hf : AbsIrreducible f) :
    2 * #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2)} +
        4 * f.totalDegree ^ 3 * Fintype.card F ^ (3 * r) ≤
      (3 * f.totalDegree ^ 4 + 5 * f.totalDegree ^ 2) * Fintype.card F ^ (3 * r) := by
  have h1 := cm06_corollary_3_2 hr hf
  have h2 := kal95_theorem_5_degree f.totalDegree
  set S := ∑ j ∈ range (Fintype.card (Idx (f.totalDegree - 1)) + 1),
    (2 * (f.totalDegree - 1) * f.totalDegree - j)
  set Q := Fintype.card F ^ (3 * r)
  calc 2 * _ + 4 * f.totalDegree ^ 3 * Q ≤
        2 * ((2 * f.totalDegree ^ 2 + S) * Q) + 4 * f.totalDegree ^ 3 * Q := by gcongr
    _ = (4 * f.totalDegree ^ 2 + (2 * S + 4 * f.totalDegree ^ 3)) * Q := by ring
    _ ≤ (4 * f.totalDegree ^ 2 + (3 * f.totalDegree ^ 4 + f.totalDegree ^ 2)) * Q := by gcongr
    _ = _ := by ring

open Classical in
/-- **[CM06, Corollary 3.4]**: for `1 ≤ D < δ`, at most
`(2δ² + δ ∑_{j=0}^{(D+1)(D+2)/2−1} (2Dδ − j)) q^{3n−3}` parameters give a plane restriction with
a factor over `𝔽̄_q` of degree in `[1, D]`. -/
theorem cm06_corollary_3_4 (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F}
    (hf : AbsIrreducible f) {D : ℕ} (hD : D < f.totalDegree) :
    #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        ∃ g h : MvPolynomial (Fin 2) 𝔽̄,
          MvPolynomial.map (algebraMap F 𝔽̄) (planePoly f t.1.1 t.1.2 t.2) = g * h ∧
          1 ≤ g.totalDegree ∧ g.totalDegree ≤ D} ≤
      (2 * f.totalDegree ^ 2 + f.totalDegree *
        ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * f.totalDegree - j)) *
        Fintype.card F ^ (3 * r) := by
  set fb := MvPolynomial.map (algebraMap F 𝔽̄) f
  have hδ : fb.totalDegree = f.totalDegree := totalDegree_map_algebraMap f
  have hfb : Irreducible fb := hf
  refine (card_bad_le (K := 𝔽̄) hr (fun ν ω η ↦ ∃ g h : MvPolynomial (Fin 2) 𝔽̄,
      MvPolynomial.map (algebraMap F 𝔽̄) (planePoly f ν ω η) = g * h ∧
      1 ≤ g.totalDegree ∧ g.totalDegree ≤ D)
    (upsilon_ne_zero hfb) (f.totalDegree *
      ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * f.totalDegree - j)) fun ν ω hΥ ↦ ?_).trans ?_
  · obtain ⟨hl, hsep⟩ := upsilon_spec _ _ hΥ
    obtain ⟨Ψ, hΨ0, hΨdeg, hΨ⟩ := cm06_theorem_3_3 hfb _ _ hl hsep (D := D) (by rw [hδ]; exact hD)
    rw [hδ] at hΨdeg
    refine ⟨Ψ, hΨ0, hΨdeg, fun η hη ⟨g, h, hgh, hg1, hgD⟩ ↦ ?_⟩
    rw [map_planePoly] at hgh
    exact hΨ _ hη g h hgh hg1 hgD
  · have := totalDegree_upsilon_le fb
    rw [hδ] at this
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right this _)

open Classical in
/-- **[CM06, Corollary 3.4]** with the paper's constant
`D³δ² − D⁴δ/8 − 3D³δ/4 + 3D²δ² − 11D²δ/8 + 2Dδ² − 3Dδ/4 + 2δ²` (stated multiplied by `8`). -/
theorem cm06_corollary_3_4' (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F}
    (hf : AbsIrreducible f) {D : ℕ} (hD : D < f.totalDegree) :
    8 * #{t : ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F) |
        ∃ g h : MvPolynomial (Fin 2) 𝔽̄,
          MvPolynomial.map (algebraMap F 𝔽̄) (planePoly f t.1.1 t.1.2 t.2) = g * h ∧
          1 ≤ g.totalDegree ∧ g.totalDegree ≤ D} +
        (D ^ 2 + 3 * D) * (D ^ 2 + 3 * D + 2) * f.totalDegree * Fintype.card F ^ (3 * r) ≤
      (16 * f.totalDegree ^ 2 + 8 * (D * f.totalDegree ^ 2 * (D + 1) * (D + 2))) *
        Fintype.card F ^ (3 * r) := by
  have h1 := cm06_corollary_3_4 hr hf hD
  have h2 := cm06_theorem_3_3_degree hD
  set S := f.totalDegree * ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * f.totalDegree - j)
  set Q := Fintype.card F ^ (3 * r)
  calc 8 * _ + (D ^ 2 + 3 * D) * (D ^ 2 + 3 * D + 2) * f.totalDegree * Q ≤
        8 * ((2 * f.totalDegree ^ 2 + S) * Q) +
          (D ^ 2 + 3 * D) * (D ^ 2 + 3 * D + 2) * f.totalDegree * Q := by gcongr
    _ = (16 * f.totalDegree ^ 2 +
          (8 * S + (D ^ 2 + 3 * D) * (D ^ 2 + 3 * D + 2) * f.totalDegree)) * Q := by ring
    _ = _ := by rw [h2]

end Corollaries

end FheSchemes.LangWeil
