/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Diagonally dominant matrices ([CLT13, App. B.2])

For `B = (b_{ij}) ∈ ℤ^{n×n}` let `Λ_i(B) = Σ_{k≠i} |b_{ik}|`.

* `DiagDom` — **Definition 5**: "`B` is diagonally dominant if `|b_{ii}| > Λ_i(B)` for all `i`".
* `lemma_6` — **Lemma 6**: "a diagonally dominant matrix is invertible and
  `‖B^{−1}‖_∞ ⩽ max_i (|b_{ii}| − Λ_i(B))^{−1}`": in the form `‖B^{−1}u‖_∞ ⩽ ‖u‖_∞/ε` for any
  `0 < ε ⩽ |b_{ii}| − Λ_i(B)` (`ε = min_i(|b_{ii}| − Λ_i(B))` is the paper's bound).
* `lemma_7` — **Lemma 7**: "Let `B` be diagonally dominant with `b_{ii} > 0`. Let `U` be the set
  of vectors `u ∈ ℤ^n` with `|u_i| < Δ_i/2` where `Δ_i = b_{ii} − Λ_i(B)`. The vectors in `U` are
  all distinct modulo `B`." (`Δ_i` may be replaced by anything `⩽ b_{ii} − Λ_i(B)`.)
* `exists_small_rep`: conversely every `v ∈ ℤ^n` is congruent modulo `B` to some `w` with
  `2|w_i| ⩽ |b_{ii}| + Λ_i(B)` (take `w = v − B·⌊B^{−1}v⌉`, as in [CLT13, App. B.3]); together
  with Lemma 7 this bounds `|ℤ^n/(B)|` from both sides, which [CLT13, App. B.5] does with
  Hadamard's inequality.
-/

namespace FheSchemes

open Matrix Finset

variable {n : ℕ}

/-- `Λ_i(B) = Σ_{k≠i} |b_{ik}|`. -/
def offDiag {R : Type*} [Ring R] [LinearOrder R] (B : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  ∑ k ∈ univ.erase i, |B i k|

/-- **Definition 5** ([CLT13, App. B.2]). -/
def DiagDom (B : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i, offDiag B i < |B i i|

/-- `Λ_i` commutes with the cast to `ℚ`. -/
lemma offDiag_cast (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    offDiag (B.map (Int.cast : ℤ → ℚ)) i = ((offDiag B i : ℤ) : ℚ) := by
  simp [offDiag, Int.cast_sum, Int.cast_abs]

/-- The key estimate (17): if `|(Bt)_i| ⩽ C` for all `i`, then `ε·|t_k| ⩽ C` for all `k`. -/
theorem abs_le_of_mulVec_le (B : Matrix (Fin n) (Fin n) ℚ) {ε : ℚ}
    (hε : ∀ i, ε ≤ |B i i| - offDiag B i) (t : Fin n → ℚ) {C : ℚ}
    (hC : ∀ i, |(B *ᵥ t) i| ≤ C) (k : Fin n) : ε * |t k| ≤ C := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact isEmptyElim k
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ (fun i => |t i|) univ_nonempty
  have hm' : ∀ i, |t i| ≤ |t m| := fun i => hm i (mem_univ i)
  have hkey : |t m| * (|B m m| - offDiag B m) ≤ |(B *ᵥ t) m| := by
    have hsplit : (B *ᵥ t) m = B m m * t m + ∑ k ∈ univ.erase m, B m k * t k := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (mem_univ m)]
    have hoff : |∑ k ∈ univ.erase m, B m k * t k| ≤ |t m| * offDiag B m := by
      calc |∑ k ∈ univ.erase m, B m k * t k| ≤ ∑ k ∈ univ.erase m, |B m k * t k| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ univ.erase m, |B m k| * |t m| := sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm' k) (abs_nonneg _)
        _ = |t m| * offDiag B m := by rw [offDiag, ← sum_mul, mul_comm]
    rw [hsplit]
    have := abs_sub_abs_le_abs_add (B m m * t m) (∑ k ∈ univ.erase m, B m k * t k)
    have h2 : |B m m * t m| - |∑ k ∈ univ.erase m, B m k * t k| ≤
        |B m m * t m + ∑ k ∈ univ.erase m, B m k * t k| := by
      have := abs_sub_abs_le_abs_sub (B m m * t m) (-∑ k ∈ univ.erase m, B m k * t k)
      rwa [abs_neg, sub_neg_eq_add] at this
    rw [abs_mul] at h2
    nlinarith [abs_nonneg (t m)]
  have hεm := hε m
  have h0 : 0 ≤ |t m| := abs_nonneg _
  rcases lt_or_ge ε 0 with he | he
  · nlinarith [abs_nonneg (t k), abs_nonneg ((B *ᵥ t) m), hC m]
  calc ε * |t k| ≤ ε * |t m| + 0 := by nlinarith [hm' k]
    _ ≤ |t m| * (|B m m| - offDiag B m) := by nlinarith
    _ ≤ C := hkey.trans (hC m)

/-- **Lemma 6** ([CLT13, App. B.2]): a diagonally dominant matrix is invertible, and
`|(B^{−1}u)_k| ⩽ ‖u‖_∞/ε` for `0 < ε ⩽ |b_{ii}| − Λ_i(B)`. -/
theorem lemma_6 (B : Matrix (Fin n) (Fin n) ℚ) {ε : ℚ} (hε0 : 0 < ε)
    (hε : ∀ i, ε ≤ |B i i| - offDiag B i) :
    IsUnit B.det ∧ ∀ (u : Fin n → ℚ) {C : ℚ}, (∀ i, |u i| ≤ C) → ∀ k, |(B⁻¹ *ᵥ u) k| ≤ C / ε := by
  have hinj : ∀ t : Fin n → ℚ, B *ᵥ t = 0 → t = 0 := fun t ht => by
    funext k
    have := abs_le_of_mulVec_le B hε t (C := 0) (fun i => by simp [ht]) k
    have : |t k| ≤ 0 := by nlinarith [abs_nonneg (t k)]
    simpa using abs_nonpos_iff.1 this
  have hdet : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨t, ht0, ht⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact ht0 (hinj t ht)
  refine ⟨hdet, fun u C hu k => ?_⟩
  have hB : B *ᵥ (B⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have := abs_le_of_mulVec_le B hε (B⁻¹ *ᵥ u) (C := C) (fun i => by rw [hB]; exact hu i) k
  rw [le_div_iff₀ hε0, mul_comm]; exact this

/-- **Lemma 7** ([CLT13, App. B.2]): vectors `u, u'` with `2|u_i|, 2|u'_i| < Δ_i ⩽ b_{ii} −
Λ_i(B)` that are congruent modulo the lattice `Bℤ^n` are equal. -/
theorem lemma_7 (B : Matrix (Fin n) (Fin n) ℤ) {Δ : Fin n → ℤ}
    (hΔ : ∀ i, Δ i ≤ B i i - offDiag B i) {u u' : Fin n → ℤ} (hu : ∀ i, 2 * |u i| < Δ i)
    (hu' : ∀ i, 2 * |u' i| < Δ i) {y : Fin n → ℤ} (hy : u - u' = B *ᵥ y) : u = u' := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · funext i; exact isEmptyElim i
  by_contra hne
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [mulVec_zero, sub_eq_zero] at hy; exact hne hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun k => |y k|) univ_nonempty
  have hM : 1 ≤ |y i| := by
    by_contra h
    push Not at h
    apply hy0; funext k
    have := hi k (mem_univ k)
    have : |y k| < 1 := lt_of_le_of_lt this h
    simpa using (Int.abs_lt_one_iff.1 this)
  -- `|v_i| ⩾ M·(b_ii − Λ_i)` for `v = B y`
  have hv : |y i| * (B i i - offDiag B i) ≤ |(B *ᵥ y) i| := by
    have hsplit : (B *ᵥ y) i = B i i * y i + ∑ k ∈ univ.erase i, B i k * y k := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have hoff : |∑ k ∈ univ.erase i, B i k * y k| ≤ |y i| * offDiag B i := by
      calc |∑ k ∈ univ.erase i, B i k * y k| ≤ ∑ k ∈ univ.erase i, |B i k * y k| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ univ.erase i, |B i k| * |y i| := sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k (mem_univ k)) (abs_nonneg _)
        _ = |y i| * offDiag B i := by rw [offDiag, ← sum_mul, mul_comm]
    rw [hsplit]
    have h2 : |B i i * y i| - |∑ k ∈ univ.erase i, B i k * y k| ≤
        |B i i * y i + ∑ k ∈ univ.erase i, B i k * y k| := by
      have := abs_sub_abs_le_abs_sub (B i i * y i) (-∑ k ∈ univ.erase i, B i k * y k)
      rwa [abs_neg, sub_neg_eq_add] at this
    rw [abs_mul] at h2
    have : B i i ≤ |B i i| := le_abs_self _
    nlinarith [abs_nonneg (y i)]
  have hdiff : |u i - u' i| < Δ i := by
    have := abs_sub (u i) (u' i)
    have := hu i; have := hu' i; linarith
  have hΔpos : 0 < Δ i := by have := hu i; linarith [abs_nonneg (u i)]
  have hvi : (B *ᵥ y) i = u i - u' i := by rw [← hy]; rfl
  rw [hvi] at hv
  have : Δ i ≤ |y i| * (B i i - offDiag B i) := by
    calc Δ i = 1 * Δ i := (one_mul _).symm
      _ ≤ |y i| * Δ i := mul_le_mul_of_nonneg_right hM hΔpos.le
      _ ≤ |y i| * (B i i - offDiag B i) := mul_le_mul_of_nonneg_left (hΔ i) (abs_nonneg _)
  linarith

/-- Every integer vector is congruent modulo `B` (diagonally dominant) to a vector `w` with
`2|w_i| ⩽ |b_{ii}| + Λ_i(B)`: take `w = v − B·⌊B^{−1}v⌉`. -/
theorem exists_small_rep (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B) (v : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, ∀ i, 2 * |(v - B *ᵥ y) i| ≤ |B i i| + offDiag B i := by
  set Bq := B.map (Int.cast : ℤ → ℚ)
  have hdom : ∀ i, (0 : ℚ) < |Bq i i| - offDiag Bq i := fun i => by
    have := hB i
    rw [offDiag_cast]
    simp only [Bq, map_apply]
    have : ((offDiag B i : ℤ) : ℚ) < ((|B i i| : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℚ, 0 < ε ∧ ∀ i, ε ≤ |Bq i i| - offDiag Bq i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ (fun i => |Bq i i| - offDiag Bq i)
      univ_nonempty
    exact ⟨_, hdom m, fun i => hm i (mem_univ i)⟩
  have hdet := (lemma_6 Bq hε0 hε).1
  set s : Fin n → ℚ := Bq⁻¹ *ᵥ (fun i => (v i : ℚ))
  refine ⟨fun k => round (s k), fun i => ?_⟩
  -- `v − B y = B (s − y)` over `ℚ`
  have hBs : Bq *ᵥ s = fun i => (v i : ℚ) := by
    simp only [s]; rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcast : (((v - B *ᵥ fun k => round (s k)) i : ℤ) : ℚ) =
      (Bq *ᵥ fun k => s k - round (s k)) i := by
    have h1 : (Bq *ᵥ fun k => s k - round (s k)) i = (Bq *ᵥ s) i -
        (Bq *ᵥ fun k => ((round (s k) : ℤ) : ℚ)) i := by
      simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib]
    rw [h1, hBs]
    simp only [Pi.sub_apply, Int.cast_sub, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Bq,
      map_apply]
  have hb : |(Bq *ᵥ fun k => s k - round (s k)) i| ≤ (|Bq i i| + offDiag Bq i) / 2 := by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have hr : ∀ k, |s k - round (s k)| ≤ 1 / 2 := fun k => abs_sub_round _
    calc |Bq i i * (s i - round (s i)) + ∑ k ∈ univ.erase i, Bq i k * (s k - round (s k))|
        ≤ |Bq i i * (s i - round (s i))| + ∑ k ∈ univ.erase i, |Bq i k * (s k - round (s k))| :=
          by
            have h1 := abs_add_le (Bq i i * (s i - round (s i)))
              (∑ k ∈ univ.erase i, Bq i k * (s k - round (s k)))
            have h2 := abs_sum_le_sum_abs (fun k => Bq i k * (s k - round (s k))) (univ.erase i)
            linarith
      _ ≤ |Bq i i| * (1 / 2) + ∑ k ∈ univ.erase i, |Bq i k| * (1 / 2) := by
          rw [abs_mul]
          gcongr with k
          · exact hr i
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)
      _ = (|Bq i i| + offDiag Bq i) / 2 := by rw [offDiag, ← sum_mul]; ring
  rw [← hcast, offDiag_cast] at hb
  simp only [Bq, map_apply] at hb
  have : ((2 * |(v - B *ᵥ fun k => round (s k)) i| : ℤ) : ℚ) ≤ ((|B i i| + offDiag B i : ℤ) : ℚ) := by
    push_cast; rw [← Int.cast_abs] at hb; push_cast at hb; linarith
  exact_mod_cast this

/-- A diagonally dominant integer matrix has trivial kernel. -/
theorem eq_zero_of_mulVec_eq_zero {B : Matrix (Fin n) (Fin n) ℤ} (hB : DiagDom B)
    {y : Fin n → ℤ} (hy : B *ᵥ y = 0) : y = 0 := by
  by_contra hne
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact hne (funext fun i => isEmptyElim i)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun k => |y k|) univ_nonempty
  have hM : 0 < |y i| := by
    by_contra h0; push Not at h0
    exact hne (funext fun k => by
      have := (hi k (mem_univ k)).trans h0
      simpa using abs_nonpos_iff.1 this)
  have hsplit : (B *ᵥ y) i = B i i * y i + ∑ k ∈ univ.erase i, B i k * y k := by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have hoff : |∑ k ∈ univ.erase i, B i k * y k| ≤ |y i| * offDiag B i := by
    calc |∑ k ∈ univ.erase i, B i k * y k| ≤ ∑ k ∈ univ.erase i, |B i k * y k| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ univ.erase i, |B i k| * |y i| := sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k (mem_univ k)) (abs_nonneg _)
      _ = |y i| * offDiag B i := by rw [offDiag, ← sum_mul, mul_comm]
  have h0 : (B *ᵥ y) i = 0 := by rw [hy]; rfl
  rw [hsplit] at h0
  have h2 : |B i i| * |y i| ≤ |y i| * offDiag B i := by
    have : B i i * y i = -∑ k ∈ univ.erase i, B i k * y k := by linarith
    calc |B i i| * |y i| = |B i i * y i| := by rw [abs_mul]
      _ = _ := by rw [this, abs_neg]
      _ ≤ _ := hoff
  have := hB i
  nlinarith

end FheSchemes
