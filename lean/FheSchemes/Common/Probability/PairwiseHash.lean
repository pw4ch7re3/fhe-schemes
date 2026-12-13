/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.FiniteCoins
import FheSchemes.Common.Probability.LeftoverHash

/-!
# ε-pairwise independent hash families and the leftover hash lemma ([CMNT11, §4.2])

* **Definition 4.1** ([CMNT11]): "A family `H` of hash functions `h : X → Y` is
  `ε`-pairwise independent if
  `Σ_{x ≠ x'} (Pr_{h←H}[h(x) = h(x')] − 1/|Y|) ≤ |X|²·ε/|Y|`" (`PairwiseIndep`).
* **Lemma 4.1** (leftover hash lemma, [CMNT11]): "Suppose that `h ← H` and `x ← X` are chosen
  uniformly and independently. Then `(h, h(x))` is `(½·√(|Y|/|X| + ε))`-uniform over `H × Y`"
  (`lemma_4_1`). The proof is the paper's: Cauchy–Schwarz, then
  `‖p‖₂² = 1/(|H|·|X|) + Σ_{x≠x'} Pr[h(x) = h(x')]/(|H|·|X|²)`.

A family is a function `hash : H → X → Y` with `H` the (finite) key space.
-/

namespace FheSchemes

open Finset

variable {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- `Pr_{h←H}[h(x) = h(x')]`. -/
noncomputable def collProb (hash : H → X → Y) (x x' : X) : ℝ :=
  (#{h | hash h x = hash h x'} : ℝ) / Fintype.card H

/-- **Definition 4.1** ([CMNT11, §4.2]): `ε`-pairwise independence. -/
def PairwiseIndep [DecidableEq X] (hash : H → X → Y) (ε : ℝ) : Prop :=
  ∑ x, ∑ x' ∈ univ.erase x, (collProb hash x x' - 1 / Fintype.card Y) ≤
    (Fintype.card X : ℝ) ^ 2 * ε / Fintype.card Y

/-- `ε`-pairwise independence is monotone in `ε`. -/
lemma PairwiseIndep.mono [DecidableEq X] {hash : H → X → Y} {ε ε' : ℝ}
    (h : PairwiseIndep hash ε) (hε : ε ≤ ε') : PairwiseIndep hash ε' := by
  unfold PairwiseIndep at *
  refine h.trans ?_
  gcongr

variable [Nonempty H] [Nonempty X] [Nonempty Y]

/-- The distribution of `(h, h(x))` for uniform `h` and `x`. -/
noncomputable def hashPair (hash : H → X → Y) : PMF (H × Y) :=
  (uniform (H × X)).map fun hx => (hx.1, hash hx.1 hx.2)

/-- The number of `x` with `h(x) = y`. -/
noncomputable def fiber (hash : H → X → Y) (h : H) (y : Y) : ℝ :=
  ∑ x, if hash h x = y then (1 : ℝ) else 0

lemma hashPair_apply (hash : H → X → Y) (h : H) (y : Y) :
    (hashPair hash (h, y)).toReal = fiber hash h y / (Fintype.card H * Fintype.card X) := by
  classical
  unfold hashPair fiber
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
  simp only [uniform_apply, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [sum_eq_single h]
  · rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : hash h x = y
    · simp [hx, ENNReal.toReal_inv]
    · simp [hx, Ne.symm hx]
  · intro h' _ hh'
    refine sum_eq_zero fun x _ => ?_
    rw [if_neg]; · rfl
    intro e; exact hh' (Prod.ext_iff.mp e).1.symm
  · simp

lemma sum_fiber (hash : H → X → Y) (h : H) : ∑ y, fiber hash h y = Fintype.card X := by
  unfold fiber
  rw [sum_comm]
  simp

/-- `Σ_y #{x : h(x) = y}² = #{(x, x') : h(x) = h(x')}`. -/
lemma sum_fiber_sq (hash : H → X → Y) (h : H) :
    ∑ y, fiber hash h y ^ 2 = ∑ x, ∑ x', if hash h x = hash h x' then (1 : ℝ) else 0 := by
  unfold fiber
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  by_cases e : hash h x = hash h x'
  · simp [e]
  · rw [if_neg e]
    refine sum_eq_zero fun y _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.trans h2.symm) e

/-- **Lemma 4.1** ([CMNT11, §4.2], generalized leftover hash lemma): for an
`ε`-pairwise independent family, `(h, h(x))` is `½·√(|Y|/|X| + ε)`-close to uniform. -/
theorem lemma_4_1 [DecidableEq X] (hash : H → X → Y) {ε : ℝ} (hε : PairwiseIndep hash ε) :
    (tv (hashPair hash) (uniform (H × Y))).toReal ≤
      (1 / 2) * √(Fintype.card Y / Fintype.card X + ε) := by
  set nH : ℝ := (Fintype.card H : ℝ)
  set nX : ℝ := (Fintype.card X : ℝ)
  set nY : ℝ := (Fintype.card Y : ℝ)
  have hH : 0 < nH := by simp only [nH]; exact_mod_cast Fintype.card_pos
  have hX : 0 < nX := by simp only [nX]; exact_mod_cast Fintype.card_pos
  have hY : 0 < nY := by simp only [nY]; exact_mod_cast Fintype.card_pos
  set u : ℝ := 1 / (nH * nY)
  set P : H × Y → ℝ := fun hy => fiber hash hy.1 hy.2 / (nH * nX)
  have hU : ∀ hy : H × Y, (uniform (H × Y) hy).toReal = u := by
    intro hy
    simp [u, nH, nY, ENNReal.toReal_inv, Fintype.card_prod]
  rw [tv_toReal_eq]
  simp only [hU]
  have hP : ∀ hy : H × Y, (hashPair hash hy).toReal = P hy := fun hy => hashPair_apply hash _ _
  simp only [hP]
  -- Cauchy–Schwarz
  have hcs := LeftoverHash.sum_le_sqrt_card_mul_sum_sq (univ : Finset (H × Y)) fun hy => |P hy - u|
  simp only [sq_abs, card_univ, Fintype.card_prod, Nat.cast_mul] at hcs
  -- `Σ P = 1`
  have hsumP : ∑ hy, P hy = 1 := by
    simp only [P, Fintype.sum_prod_type, ← sum_div, sum_fiber, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp
    rfl
  -- `Σ (P − u)² = Σ P² − u`
  have hsq : ∑ hy, (P hy - u) ^ 2 = ∑ hy, P hy ^ 2 - u := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsumP, sum_const,
      card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    simp only [u]; field_simp; ring
  -- `Σ P² ≤ 1/(|H||X|) + (1+ε)/(|H||Y|)`
  have hcoll : ∑ x, ∑ x', collProb hash x x' =
      (1 / nH) * ∑ h, ∑ y, fiber hash h y ^ 2 := by
    have hc : ∀ x x', collProb hash x x' =
        ∑ h, (1 / nH) * (if hash h x = hash h x' then (1 : ℝ) else 0) := by
      intro x x'; rw [← mul_sum, sum_boole]; simp [collProb, nH, div_eq_inv_mul]
    simp only [hc, sum_fiber_sq, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have hdiag : ∀ x, collProb hash x x = 1 := by
    intro x; simp [collProb, nH, hH.ne']
  have hsplit : ∀ x, ∑ x', collProb hash x x' =
      1 + ∑ x' ∈ univ.erase x, collProb hash x x' := by
    intro x; rw [← add_sum_erase _ _ (mem_univ x), hdiag]
  have hoff : ∑ x, ∑ x' ∈ univ.erase x, collProb hash x x' ≤ nX ^ 2 * (1 + ε) / nY := by
    have h1 : ∑ x : X, ∑ _x' ∈ univ.erase x, (1 / nY) ≤ nX ^ 2 / nY := by
      simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
      have : ((Fintype.card X - 1 : ℕ) : ℝ) ≤ nX := by simp only [nX]; exact_mod_cast Nat.sub_le _ _
      calc nX * (((Fintype.card X - 1 : ℕ) : ℝ) * (1 / nY)) ≤ nX * (nX * (1 / nY)) := by
            gcongr
        _ = nX ^ 2 / nY := by ring
    have h2 := hε
    unfold PairwiseIndep at h2
    simp only [sum_sub_distrib] at h2
    have : nX ^ 2 * (1 + ε) / nY = nX ^ 2 / nY + nX ^ 2 * ε / nY := by ring
    rw [this]
    linarith
  have hP2 : ∑ hy, P hy ^ 2 ≤ 1 / (nH * nX) + (1 + ε) / (nH * nY) := by
    have e1 : ∑ hy, P hy ^ 2 = (1 / (nH * nX) ^ 2) * ∑ h, ∑ y, fiber hash h y ^ 2 := by
      simp only [P, Fintype.sum_prod_type, div_pow, mul_sum]
      refine sum_congr rfl fun h _ => sum_congr rfl fun y _ => by ring
    have e2 : ∑ h, ∑ y, fiber hash h y ^ 2 = nH * (nX + ∑ x, ∑ x' ∈ univ.erase x,
        collProb hash x x') := by
      have := hcoll
      simp only [hsplit, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
      field_simp at this ⊢
      linarith
    rw [e1, e2]
    have : (1 / (nH * nX) ^ 2) * (nH * (nX + ∑ x, ∑ x' ∈ univ.erase x, collProb hash x x')) =
        1 / (nH * nX) + (∑ x, ∑ x' ∈ univ.erase x, collProb hash x x') / (nH * nX ^ 2) := by
      field_simp
    rw [this]
    have : (∑ x, ∑ x' ∈ univ.erase x, collProb hash x x') / (nH * nX ^ 2) ≤
        (nX ^ 2 * (1 + ε) / nY) / (nH * nX ^ 2) := by gcongr
    have e3 : (nX ^ 2 * (1 + ε) / nY) / (nH * nX ^ 2) = (1 + ε) / (nH * nY) := by
      field_simp
    linarith
  have hbound : (nH * nY) * ∑ hy, (P hy - u) ^ 2 ≤ nY / nX + ε := by
    rw [hsq]
    have : (nH * nY) * (1 / (nH * nX) + (1 + ε) / (nH * nY) - u) = nY / nX + ε := by
      simp only [u]; field_simp; ring
    rw [← this]
    gcongr
  calc (1 / 2) * ∑ hy, |P hy - u| ≤ (1 / 2) * √(nH * nY * ∑ hy, (P hy - u) ^ 2) := by
        gcongr
    _ ≤ (1 / 2) * √(nY / nX + ε) := by gcongr

/-- `(h, h(x))` for uniform `h`, `x` versus uniform: the average over `h` of `d(h(x), U)`. -/
theorem tv_hashPair_eq (hash : H → X → Y) :
    tv (hashPair hash) (uniform (H × Y)) =
      ∑ h, (Fintype.card H : ENNReal)⁻¹ * tv ((uniform X).map (hash h)) (uniform Y) := by
  have e1 : hashPair hash =
      (uniform H).bind fun h => ((uniform X).map (hash h)).map (Prod.mk h) := by
    unfold hashPair
    rw [uniform_prod, PMF.map_bind]
    congr 1; funext h
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [e1, uniform_prod, tv_bind_pair, tsum_fintype]
  simp only [uniform_apply]

/-- **Lemma 4.1, averaged form**: `E_h[d(h(x), U_Y)] ≤ ½·√(|Y|/|X| + ε)`. -/
theorem avg_tv_hash_le [DecidableEq X] (hash : H → X → Y) {ε : ℝ} (hε : PairwiseIndep hash ε) :
    (∑ h, (tv ((uniform X).map (hash h)) (uniform Y)).toReal) / Fintype.card H ≤
      (1 / 2) * √(Fintype.card Y / Fintype.card X + ε) := by
  have h := lemma_4_1 hash hε
  rw [tv_hashPair_eq, ENNReal.toReal_sum (fun h _ => ENNReal.mul_ne_top (by simp)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _)))] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [← Finset.mul_sum, inv_mul_eq_div] at h
  exact h

end FheSchemes
