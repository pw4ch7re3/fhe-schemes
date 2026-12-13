/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.DiagDominant
import FheSchemes.Common.Probability.TvIid

/-!
# The quotient `ℤ^n/(B)` for a diagonally dominant `B` ([CLT13, App. B.5])

* `latt B` — the lattice `Bℤ^n`, `ZQuot B = ℤ^n/(B)`.
* `exists_rep_mem_ibox`, `finite_zQuot` — every class has a representative `w` with
  `|w_i| ⩽ ⌊(|b_{ii}| + Λ_i(B))/2⌋`, so `ℤ^n/(B)` is finite and
  `card_zQuot_le`: `|ℤ^n/(B)| ⩽ ∏_i (2⌊(|b_{ii}| + Λ_i(B))/2⌋ + 1)`.
  ([CLT13, App. B.5] bounds `|det B|` with Hadamard's inequality instead.)
* `tv_mod_uniform` — the counting argument of [CLT13, App. B.5]: a vector `r` uniform in the box
  `[−H, H]^n` is, modulo `B`, `(1 − |U₀'|/|U₀|) + (1 − |U₀'|/|ℤ^n/(B)|)`-close to uniform, where
  `U₀' = ∏ [−h_i, h_i]` with `2h_i < b_{ii} − Λ_i(B)` (distinct modulo `B` by Lemma 7).
-/

namespace FheSchemes

open Matrix Finset PMF

variable {n : ℕ}

/-- The lattice `Bℤ^n` spanned by the columns of `B`. -/
def latt (B : Matrix (Fin n) (Fin n) ℤ) : AddSubgroup (Fin n → ℤ) :=
  (LinearMap.range B.mulVecLin).toAddSubgroup

lemma mem_latt {B : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    v ∈ latt B ↔ ∃ y, B *ᵥ y = v := by
  simp [latt]

/-- `ℤ^n/(B)`. -/
abbrev ZQuot (B : Matrix (Fin n) (Fin n) ℤ) := (Fin n → ℤ) ⧸ latt B

/-- The class of `v` modulo `B`. -/
abbrev modB (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ZQuot B := QuotientAddGroup.mk v

lemma modB_eq_iff {B : Matrix (Fin n) (Fin n) ℤ} {u v : Fin n → ℤ} :
    modB B u = modB B v ↔ ∃ y, B *ᵥ y = v - u := by
  rw [QuotientAddGroup.eq, mem_latt, neg_add_eq_sub]

/-- The box `∏_i [−h_i, h_i]`. -/
def ibox (h : Fin n → ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Icc (-h i) (h i)

lemma card_ibox (h : Fin n → ℤ) : #(ibox h) = ∏ i, (2 * h i + 1).toNat := by
  rw [ibox, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  rw [Int.card_Icc]; congr 1; ring

/-- Half-widths of a box containing a representative of every class. -/
def repWidth (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℤ := (|B i i| + offDiag B i) / 2

theorem exists_rep_mem_ibox (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B) (v : Fin n → ℤ) :
    ∃ w ∈ ibox (repWidth B), modB B w = modB B v := by
  obtain ⟨y, hy⟩ := exists_small_rep B hB v
  refine ⟨v - B *ᵥ y, ?_, modB_eq_iff.2 ⟨y, by abel⟩⟩
  simp only [ibox, Fintype.mem_piFinset, mem_Icc, repWidth]
  intro i
  have := hy i
  have h2 := abs_le.1 (show |(v - B *ᵥ y) i| ≤ (|B i i| + offDiag B i) / 2 from
    (Int.le_ediv_iff_mul_le (by norm_num)).2 (by linarith))
  exact ⟨by linarith [h2.1], h2.2⟩

theorem finite_zQuot (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B) : Finite (ZQuot B) := by
  refine Finite.of_surjective (fun w : ibox (repWidth B) => modB B w.1) fun q => ?_
  induction q using QuotientAddGroup.induction_on with
  | H v =>
    obtain ⟨w, hw, h⟩ := exists_rep_mem_ibox B hB v
    exact ⟨⟨w, hw⟩, h⟩

theorem card_zQuot_le (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B) [Fintype (ZQuot B)] :
    Fintype.card (ZQuot B) ≤ ∏ i, (2 * repWidth B i + 1).toNat := by
  rw [← card_ibox]
  have hs : Function.Surjective (fun w : ibox (repWidth B) => modB B w.1) := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H v =>
      obtain ⟨w, hw, h⟩ := exists_rep_mem_ibox B hB v
      exact ⟨⟨w, hw⟩, h⟩
  simpa using Fintype.card_le_of_surjective _ hs

/-- The `j`-th integer of `[−H, H]`. -/
def cen (H : ℕ) (j : Fin (2 * H + 1)) : ℤ := (j : ℤ) - H

/-- **Counting argument of [CLT13, App. B.5]** (proof of Lemma 8). -/
theorem tv_mod_uniform (B : Matrix (Fin n) (Fin n) ℤ) [Fintype (ZQuot B)] (H : ℕ)
    (h : Fin n → ℕ) (hH : ∀ i, h i ≤ H) (hΔ : ∀ i, 2 * (h i : ℤ) < B i i - offDiag B i) :
    tv ((uniform (Fin n → Fin (2 * H + 1))).map fun r => modB B fun i => cen H (r i))
        (uniform (ZQuot B)) ≤
      (1 - (∏ i, (2 * h i + 1) : ℕ) / ((2 * H + 1) ^ n : ℕ)) +
      (1 - (∏ i, (2 * h i + 1) : ℕ) / Fintype.card (ZQuot B)) := by
  let g : (∀ i : Fin n, Fin (2 * h i + 1)) ↪ (Fin n → Fin (2 * H + 1)) :=
    ⟨fun a i => ⟨a i + (H - h i), by have := (a i).isLt; have := hH i; omega⟩,
      fun a b hab => funext fun i => by
        have := congrFun hab i
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega)⟩
  have hcen : ∀ a i, cen H (g a i) = (a i : ℤ) - h i := fun a i => by
    have := hH i
    show (((a i : ℕ) + (H - h i) : ℕ) : ℤ) - H = _
    push_cast [Nat.cast_sub this]; ring
  have hinj : Function.Injective
      ((fun r : Fin n → Fin (2 * H + 1) => modB B fun i => cen H (r i)) ∘ g) := by
    intro a b hab
    simp only [Function.comp, hcen] at hab
    obtain ⟨y, hy⟩ := modB_eq_iff.1 hab
    have hsmall : ∀ (c : ∀ i : Fin n, Fin (2 * h i + 1)) i,
        2 * |((c i : ℤ) - h i)| < B i i - offDiag B i - 0 := fun c i => by
      have := (c i).isLt
      have : |((c i : ℕ) : ℤ) - h i| ≤ h i := abs_le.2 ⟨by omega, by omega⟩
      have := hΔ i; linarith
    have := lemma_7 B (Δ := fun i => B i i - offDiag B i - 0) (fun i => by simp)
      (hsmall b) (hsmall a) (y := y) hy.symm
    funext i
    have := congrFun this i
    exact Fin.ext (by simpa using this.symm)
  have := tv_image_uniform g _ hinj
  simpa [Fintype.card_pi, Fintype.card_fin] using this

/-- Bernoulli's inequality in the form used for the counting bounds:
`1 − A^ℓ/s^ℓ ⩽ ℓ·(s − A)/s` for `A ⩽ s`. -/
theorem one_sub_pow_div_le {A s : ℕ} (hs : 0 < s) (hA : A ≤ s) (ℓ : ℕ) :
    1 - ((A ^ ℓ : ℕ) : ENNReal) / ((s ^ ℓ : ℕ) : ENNReal) ≤
      ENNReal.ofReal (ℓ * ((s : ℝ) - A) / s) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hy : ((A ^ ℓ : ℕ) : ENNReal) / ((s ^ ℓ : ℕ) : ENNReal) =
      ENNReal.ofReal (((A ^ ℓ : ℕ) : ℝ) / ((s ^ ℓ : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hy, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [← div_pow]
  have hx0 : 0 ≤ (A : ℝ) / s := by positivity
  have hx1 : (A : ℝ) / s ≤ 1 := (div_le_one hsr).2 (by exact_mod_cast hA)
  have hb := one_add_mul_le_pow (a := (A : ℝ) / s - 1) (by linarith) ℓ
  rw [add_sub_cancel] at hb
  have : (ℓ : ℝ) * ((s : ℝ) - A) / s = -(ℓ * ((A : ℝ) / s - 1)) := by
    field_simp; ring
  rw [this]; linarith

end FheSchemes
