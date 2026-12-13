/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# The obstruction polynomial of an unsolvable polynomial linear system

This is the linear-algebra step in the proofs of [Kal95, Theorem 5] and [CM06, Theorem 3.3]:
"the linear system (8) is unsolvable over `K(Z₂,…,Z_n)`, so the augmented matrix has larger
rank than the coefficient matrix; let `Ψ` be a maximal nonzero minor of the augmented matrix.
If `Ψ(η) ≠ 0`, the specialized system is unsolvable. Since row `k` has degree at most `k` in
the `Z`'s, `deg Ψ ≤ Σ_{j=0}^{N} (ℓ_max − j)`."

**Theorem** (`exists_obstruction`). Let `A u = b` be a linear system with `ℓ + 1` rows and `N`
unknowns over `R = L[Z]`, whose `k`-th row has entries of total degree at most `k`. If it has
no solution over the fraction field (equivalently: `A u = c·b` with `u ∈ Rᴺ`, `c ∈ R` forces
`c = 0`), there is a nonzero `Ψ ∈ R` with `deg Ψ ≤ Σ_{j=0}^{N} (ℓ − j)` such that the
specialized system `A(η) u = b(η)` has no solution in `Lᴺ` whenever `Ψ(η) ≠ 0`.

Proof. Pick columns `J` of `A` forming a basis of its column space over `Frac R`; then the
columns `J` and `b` are independent, so some rows `I` (`#I = #J + 1`) give an invertible
square submatrix `M = [A_{I,J} | b_I]`, and `Ψ := det M`. The `b`-row `y` of `adj M`
satisfies `yᵀ A_{I,J} = 0`, `yᵀ b_I = Ψ`, and also `yᵀ A_{I,j} = 0` for every column `j` (a
combination of the columns `J`). These polynomial identities specialize at `η`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Matrix

section SquareSub

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix with linearly independent columns has an invertible maximal square submatrix
(selecting rows). -/
lemma exists_isUnit_det_submatrix [DecidableEq n] (M : Matrix m n K)
    (hM : LinearIndependent K M.col) :
    ∃ r : n → m, Function.Injective r ∧ IsUnit (M.submatrix r id).det := by
  classical
  have hrank : M.rank = Fintype.card n := by
    rw [← rank_transpose]
    exact LinearIndependent.rank_matrix (M := Mᵀ) hM
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  have hfin : Finite κ := Finite.of_injective a ha
  have _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card n := by
    rw [← hrank, rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let e := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  exact hli.comp e.symm e.symm.injective

end SquareSub

section Degree

variable {L : Type*} [Field L] {σ : Type*}

/-- `deg det M ≤ Σᵢ wᵢ` when every entry of row `i` has degree at most `wᵢ`. -/
lemma totalDegree_det_le_rows {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ L)) (w : n → ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ w i) : M.det.totalDegree ≤ ∑ i, w i := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ ↦ ?_
  have hprod : (∏ i, M (τ i) i).totalDegree ≤ ∑ i, w i := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, w (τ i) := Finset.sum_le_sum fun i _ ↦ h _ _
      _ = ∑ i, w i := Equiv.sum_comp τ w
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul]; exact hprod
  · rw [hs, Units.neg_smul, one_smul, totalDegree_neg]; exact hprod

/-- A set of `t` naturals in `[0, ℓ]` has sum at most `ℓ + (ℓ − 1) + ⋯ + (ℓ − t + 1)`. -/
lemma sum_le_sum_top (ℓ : ℕ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range (ℓ + 1) → ∑ s ∈ S, s ≤ ∑ j ∈ Finset.range S.card, (ℓ - j) := by
  induction ℓ with
  | zero =>
    intro S hS
    have : ∑ s ∈ S, s = 0 := Finset.sum_eq_zero fun s hs ↦ by
      have := Finset.mem_range.mp (hS hs); omega
    rw [this]; exact Nat.zero_le _
  | succ ℓ ih =>
    intro S hS
    have hS' : S.erase (ℓ + 1) ⊆ Finset.range (ℓ + 1) := by
      intro s hs
      have h1 := Finset.ne_of_mem_erase hs
      have h2 := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase hs))
      exact Finset.mem_range.mpr (by omega)
    by_cases hmem : ℓ + 1 ∈ S
    · rw [← Finset.add_sum_erase S _ hmem, ← Finset.card_erase_add_one hmem,
        Finset.sum_range_succ']
      have := ih _ hS'
      simp only [Nat.sub_zero]
      have heq : ∑ j ∈ Finset.range (S.erase (ℓ + 1)).card, (ℓ + 1 - (j + 1)) =
          ∑ j ∈ Finset.range (S.erase (ℓ + 1)).card, (ℓ - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; omega
      omega
    · have hSS : S.erase (ℓ + 1) = S := Finset.erase_eq_of_notMem hmem
      have := ih S (hSS ▸ hS')
      refine this.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      omega

/-- For an injective `r : T → Fin (ℓ+1)`, `Σ_t r t ≤ Σ_{j < #T} (ℓ − j)`. -/
lemma sum_fin_le_sum_top {T : Type*} [Fintype T] {ℓ : ℕ} (r : T → Fin (ℓ + 1))
    (hr : Function.Injective r) :
    ∑ t, (r t : ℕ) ≤ ∑ j ∈ Finset.range (Fintype.card T), (ℓ - j) := by
  classical
  set S := Finset.univ.image (fun t ↦ (r t : ℕ))
  have hinj : Function.Injective (fun t ↦ (r t : ℕ)) := fun a b h ↦ hr (Fin.ext h)
  have hS : S.card = Fintype.card T := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hsum : ∑ s ∈ S, s = ∑ t, (r t : ℕ) := Finset.sum_image fun a _ b _ h ↦ hinj h
  rw [← hsum, ← hS]
  refine sum_le_sum_top ℓ S fun s hs ↦ ?_
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_range.mpr (r t).isLt

end Degree

variable {L : Type*} [Field L] {σ : Type*}

/-- **Obstruction polynomial** ([Kal95, proof of Theorem 5], [CM06, proof of Theorem 3.3]).
A linear system over `L[Z]` whose `k`-th row has degree `≤ k` and which has no solution over
`L(Z)` has a nonzero "maximal minor" `Ψ`, of degree `≤ Σ_{j=0}^{N} (ℓ − j)`, whose
nonvanishing at `η` makes the specialized system unsolvable over `L`. -/
theorem exists_obstruction {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (A : Fin (ℓ + 1) → ι → MvPolynomial σ L) (b : Fin (ℓ + 1) → MvPolynomial σ L)
    (hA : ∀ k j, (A k j).totalDegree ≤ k) (hb : ∀ k, (b k).totalDegree ≤ k)
    (hns : ∀ (c : MvPolynomial σ L) (u : ι → MvPolynomial σ L),
      (∀ k, ∑ j, A k j * u j = c * b k) → c = 0) :
    ∃ Ψ : MvPolynomial σ L, Ψ ≠ 0 ∧
      Ψ.totalDegree ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1), (ℓ - j) ∧
      ∀ η : σ → L, eval η Ψ ≠ 0 →
        ∀ u : ι → L, ¬ ∀ k, ∑ j, eval η (A k j) * u j = eval η (b k) := by
  classical
  set K' := FractionRing (MvPolynomial σ L)
  set φ := algebraMap (MvPolynomial σ L) K'
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let v : ι → Fin (ℓ + 1) → K' := fun j k ↦ φ (A k j)
  let b' : Fin (ℓ + 1) → K' := fun k ↦ φ (b k)
  -- `b'` is not in the column space
  have hb' : b' ∉ Submodule.span K' (Set.range v) := by
    intro hmem
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K').mp hmem
    obtain ⟨c, hc⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPolynomial σ L)) x
    have hc' : ∀ j, ∃ y, φ y = (c : MvPolynomial σ L) • x j := fun j ↦ hc j
    choose u hu using hc'
    have hc0 : (c : MvPolynomial σ L) ≠ 0 := nonZeroDivisors.coe_ne_zero c
    apply hc0
    apply hns c u
    intro k
    apply hφ
    have hk := congrFun hx k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, b'] at hk
    rw [map_sum, map_mul, ← hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hu, Algebra.smul_def]
    ring
  -- a basis of the column space, extended by `b'`
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K' v
  have hfin : Finite κ := Finite.of_injective a ha
  have _ := Fintype.ofFinite κ
  let w : Option κ → Fin (ℓ + 1) → K' := fun o ↦ Option.casesOn' o b' (v ∘ a)
  have hw : LinearIndependent K' w := hli.option (by rwa [hspan])
  let M : Matrix (Fin (ℓ + 1)) (Option κ) K' := Matrix.of fun k o ↦ w o k
  obtain ⟨r, hr, hdet⟩ := exists_isUnit_det_submatrix M hw
  -- the minor over `L[Z]`
  let MR : Matrix (Option κ) (Option κ) (MvPolynomial σ L) :=
    Matrix.of fun i o ↦ Option.casesOn' o (b (r i)) (fun j ↦ A (r i) (a j))
  have hmap : MR.map φ = M.submatrix r id := by
    ext i o; cases o <;> rfl
  set Ψ := MR.det with hΨdef
  have hΨ : φ Ψ ≠ 0 := by
    rw [hΨdef, RingHom.map_det, RingHom.mapMatrix_apply, hmap]; exact hdet.ne_zero
  have hΨ0 : Ψ ≠ 0 := fun h ↦ hΨ (by rw [h, map_zero])
  -- the `b`-row of the adjugate
  let y : Option κ → MvPolynomial σ L := fun i ↦ adjugate MR none i
  have hadj := adjugate_mul MR
  have hyb : ∑ i, y i * b (r i) = Ψ := by
    have := congrFun (congrFun hadj none) none
    simpa [Matrix.mul_apply, MR, y] using this
  have hyA_a : ∀ j : κ, ∑ i, y i * A (r i) (a j) = 0 := by
    intro j
    have := congrFun (congrFun hadj none) (some j)
    simpa [Matrix.mul_apply, MR, y] using this
  have hyA : ∀ j0 : ι, ∑ i, y i * A (r i) j0 = 0 := by
    intro j0
    apply hφ
    rw [map_zero]
    have hv : v j0 ∈ Submodule.span K' (Set.range (v ∘ a)) :=
      hspan ▸ Submodule.subset_span ⟨j0, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K').mp hv
    calc φ (∑ i, y i * A (r i) j0) = ∑ i, φ (y i) * v j0 (r i) := by
          simp [map_sum, v]
      _ = ∑ i, φ (y i) * ∑ j, c j * v (a j) (r i) := by
          rw [← hc]; simp [Finset.sum_apply]
      _ = ∑ j, c j * φ (∑ i, y i * A (r i) (a j)) := by
          simp only [map_sum, map_mul, Finset.mul_sum, v]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := by simp [hyA_a]
  refine ⟨Ψ, hΨ0, ?_, ?_⟩
  · -- degree bound
    have h1 : Ψ.totalDegree ≤ ∑ i, (r i : ℕ) := by
      refine totalDegree_det_le_rows MR (fun i ↦ (r i : ℕ)) fun i o ↦ ?_
      cases o with
      | none => exact hb (r i)
      | some j => exact hA (r i) (a j)
    refine h1.trans ((sum_fin_le_sum_top r hr).trans ?_)
    have hcardκ : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective a ha
    rw [Fintype.card_option]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  · -- specialization
    intro η hη u hu
    apply hη
    have h1 : eval η Ψ = ∑ i, eval η (y i) * eval η (b (r i)) := by
      rw [← hyb]; simp [map_sum]
    rw [h1]
    calc ∑ i, eval η (y i) * eval η (b (r i))
        = ∑ i, eval η (y i) * ∑ j, eval η (A (r i) j) * u j := by simp_rw [hu]
      _ = ∑ j, eval η (∑ i, y i * A (r i) j) * u j := by
          simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := by simp [hyA]

end FheSchemes.LangWeil
