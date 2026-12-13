/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CarrySaveTree

/-!
# The rounding polynomial is unique ([DGHV10, §6.2])

[DGHV10, §6.2]: "if we are only interested in `⌊s₁ + s₂⌉ mod 2` and have the promise that
`s₁ + s₂` is within `1/4` of an integer, this value can be computed by a multivariate
polynomial of degree 4 (and only nine terms)." The paper does not write the polynomial, and
we found no follow-up that does.

Here the six input bits are `x₀, y₀` (bit `n`), `x₁, y₁` (bit `n − 1`), `x₂, y₂` (bit `n − 2`),
as variables `0, …, 5`. Every one of the `64` bit patterns occurs in some input that meets the
promise (`exists_input`), so the value mod 2 is a fixed boolean function of the six bits. A
polynomial over `𝔽₂` of degree `≤ 1` in each variable is determined by its values
(`MvPolynomial.eq_zero_of_eval_eq_zero`). Hence:

* `rndPoly_unique`: every such polynomial that computes `⌊(s₁ + s₂)/2^n⌉ mod 2` under the
  promise equals `rndPoly = x₀ + y₀ + x₁ + y₁ + x₁y₁ + x₂y₂ + x₁x₂y₂ + y₁x₂y₂`;
* `totalDegree_rndPoly_le`, `card_support_rndPoly_le`: it has degree `≤ 3` and at most `8`
  terms. So the paper's "degree 4, nine terms" is an over-count: no polynomial of degree
  `≤ 1` per variable with degree 4 or nine terms computes the rounding.
-/

namespace FheSchemes.CarrySave

open MvPolynomial Finset

/-- **Algorithm** (the rounding polynomial over `𝔽₂`, variables
`0 = x₀, 1 = y₀, 2 = x₁, 3 = y₁, 4 = x₂, 5 = y₂`). -/
noncomputable def rndPoly : MvPolynomial (Fin 6) (ZMod 2) :=
  X 0 + X 1 + X 2 + X 3 + X 2 * X 3 + X 4 * X 5 * (1 + X 2 + X 3)

/-- The six bits read by `rndBit` (with `n = 3`). -/
def bits6 (x y : ℕ → ZMod 2) : Fin 6 → ZMod 2 := ![x 3, y 3, x 2, y 2, x 1, y 1]

lemma eval_rndPoly (x y : ℕ → ZMod 2) : eval (bits6 x y) rndPoly = rndBit 3 x y := by
  simp [rndPoly, rndBit, bits6]

/-- An input of `4` bits with the given six high bits that meets the promise. -/
def mkInput (b : Fin 6 → ZMod 2) (hi : Fin 6) (l : ZMod 2) : ℕ → ZMod 2
  | 3 => b (if hi = 0 then 0 else 1)
  | 2 => b (if hi = 0 then 2 else 3)
  | 1 => b (if hi = 0 then 4 else 5)
  | 0 => l
  | _ => 0

/-- Every bit pattern occurs in an input that meets the promise (`n = 3`). -/
lemma exists_input (b : Fin 6 → ZMod 2) : ∃ x y : ℕ → ZMod 2,
    (val 4 x + val 4 y) / 2 ^ (3 - 2) % 4 ≠ 2 ∧ bits6 x y = b := by
  have hb : ∀ i, b i = 0 ∨ b i = 1 := fun i => by
    have := ZMod.val_lt (b i)
    rcases (show (b i).val = 0 ∨ (b i).val = 1 by omega) with h | h
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; rw [← ZMod.natCast_zmod_val (b i), h]; rfl
  set l : ZMod 2 := if ((b 2).val * 2 + (b 4).val + (b 3).val * 2 + (b 5).val) % 4 = 2
    then 1 else 0
  refine ⟨mkInput b 0 l, mkInput b 1 l, ?_, ?_⟩
  · simp only [CarrySave.val, sum_range_succ, range_zero, sum_empty, mkInput]
    simp only [if_true, show ¬ (1 : Fin 6) = 0 by decide,
      if_false]
    rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;>
    rcases hb 3 with h3 | h3 <;> rcases hb 4 with h4 | h4 <;> rcases hb 5 with h5 | h5 <;>
    simp [l, h0, h1, h2, h3, h4, h5, show (1 : ZMod 2).val = 1 from rfl]
  · funext i
    fin_cases i <;> rfl

/-- **[DGHV10, §6.2]** (uniqueness of the rounding polynomial): a polynomial over `𝔽₂` of
degree `≤ 1` in each variable that computes `⌊(s₁ + s₂)/2^n⌉ mod 2` from the six bits on every
input meeting the promise (here for `n = 3`) is `rndPoly`. -/
theorem rndPoly_unique (P : MvPolynomial (Fin 6) (ZMod 2))
    (hdeg : P ∈ restrictDegree (Fin 6) (ZMod 2) 1)
    (hP : ∀ x y : ℕ → ZMod 2, (val 4 x + val 4 y) / 2 ^ (3 - 2) % 4 ≠ 2 →
      eval (bits6 x y) P = (((val 4 x + val 4 y + 2 ^ (3 - 1)) / 2 ^ 3 : ℕ) : ZMod 2)) :
    P = rndPoly := by
  have hr : rndPoly ∈ restrictDegree (Fin 6) (ZMod 2) 1 := by
    rw [mem_restrictDegree_iff_sup]
    intro i
    rw [← degreeOf_def]
    set d : Fin 6 → ℕ := fun j => degreeOf i (X j : MvPolynomial (Fin 6) (ZMod 2))
    have dX : ∀ j, d j = if i = j then 1 else 0 := fun j => degreeOf_X i j
    have add := fun (f g : MvPolynomial (Fin 6) (ZMod 2)) => degreeOf_add_le i f g
    have mul := fun (f g : MvPolynomial (Fin 6) (ZMod 2)) => degreeOf_mul_le i f g
    have h1 : degreeOf i (1 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := degreeOf_one i
    have e1 : degreeOf i (X 0 + X 1 + X 2 + X 3 + X 2 * X 3 : MvPolynomial (Fin 6) (ZMod 2)) ≤
        max (max (max (max (d 0) (d 1)) (d 2)) (d 3)) (d 2 + d 3) :=
      (add _ _).trans (max_le_max ((add _ _).trans (max_le_max ((add _ _).trans
        (max_le_max (add _ _) le_rfl)) le_rfl)) (mul _ _))
    have e2 : degreeOf i (X 4 * X 5 * (1 + X 2 + X 3) : MvPolynomial (Fin 6) (ZMod 2)) ≤
        d 4 + d 5 + max (max 0 (d 2)) (d 3) :=
      (mul _ _).trans (add_le_add (mul _ _) ((add _ _).trans
        (max_le_max ((add _ _).trans (max_le_max h1.le le_rfl)) le_rfl)))
    have e := (add _ _).trans (max_le_max e1 e2)
    refine e.trans ?_
    simp only [dX]
    fin_cases i <;> simp
  have hz : P - rndPoly = 0 := by
    have hmem : P - rndPoly ∈ restrictDegree (Fin 6) (ZMod 2) (Fintype.card (ZMod 2) - 1) := by
      rw [ZMod.card]; exact Submodule.sub_mem _ hdeg hr
    refine eq_zero_of_eval_eq_zero (Fin 6) (ZMod 2) _ (fun v => ?_) hmem
    obtain ⟨x, y, hpr, rfl⟩ := exists_input v
    rw [map_sub, hP x y hpr, eval_rndPoly, rndBit_correct (by norm_num) (by norm_num) x y hpr,
      sub_self]
  exact sub_eq_zero.mp hz

lemma rndPoly_eq : rndPoly = X 0 + X 1 + X 2 + X 3 + X 2 * X 3 + X 4 * X 5 +
    X 4 * X 5 * X 2 + X 4 * X 5 * X 3 := by
  unfold rndPoly; ring

/-- `rndPoly` has total degree at most `3`. -/
theorem totalDegree_rndPoly_le : rndPoly.totalDegree ≤ 3 := by
  have hX : ∀ j : Fin 6, (X j : MvPolynomial (Fin 6) (ZMod 2)).totalDegree ≤ 1 :=
    fun j => (totalDegree_X j).le
  have add : ∀ {p q : MvPolynomial (Fin 6) (ZMod 2)} {e : ℕ}, p.totalDegree ≤ e →
      q.totalDegree ≤ e → (p + q).totalDegree ≤ e := fun hp hq =>
    (totalDegree_add _ _).trans (max_le hp hq)
  have mul : ∀ {p q : MvPolynomial (Fin 6) (ZMod 2)} {e f : ℕ}, p.totalDegree ≤ e →
      q.totalDegree ≤ f → (p * q).totalDegree ≤ e + f := fun hp hq =>
    (totalDegree_mul _ _).trans (add_le_add hp hq)
  have l1 : ∀ j, (X j : MvPolynomial (Fin 6) (ZMod 2)).totalDegree ≤ 3 :=
    fun j => (hX j).trans (by norm_num)
  have l2 : ∀ j k, (X j * X k : MvPolynomial (Fin 6) (ZMod 2)).totalDegree ≤ 3 :=
    fun j k => (mul (hX j) (hX k)).trans (by norm_num)
  have l3 : ∀ j k l, (X j * X k * X l : MvPolynomial (Fin 6) (ZMod 2)).totalDegree ≤ 3 :=
    fun j k l => (mul (mul (hX j) (hX k)) (hX l)).trans (by norm_num)
  rw [rndPoly_eq]
  exact add (add (add (add (add (add (add (l1 _) (l1 _)) (l1 _)) (l1 _)) (l2 _ _)) (l2 _ _))
    (l3 _ _ _)) (l3 _ _ _)

/-- `rndPoly` has at most eight terms. -/
theorem card_support_rndPoly_le : rndPoly.support.card ≤ 8 := by
  have add : ∀ p q : MvPolynomial (Fin 6) (ZMod 2),
      (p + q).support.card ≤ p.support.card + q.support.card := fun p q =>
    (card_le_card (support_add (p := p) (q := q))).trans (card_union_le _ _)
  have mul : ∀ p q : MvPolynomial (Fin 6) (ZMod 2),
      (p * q).support.card ≤ p.support.card * q.support.card := fun p q =>
    (card_le_card (support_mul p q)).trans Finset.card_add_le
  have hX : ∀ j : Fin 6, (X j : MvPolynomial (Fin 6) (ZMod 2)).support.card = 1 := fun j => by
    rw [support_X]; rfl
  have l2 : ∀ j k, (X j * X k : MvPolynomial (Fin 6) (ZMod 2)).support.card ≤ 1 :=
    fun j k => (mul _ _).trans (by rw [hX, hX])
  have l3 : ∀ j k l, (X j * X k * X l : MvPolynomial (Fin 6) (ZMod 2)).support.card ≤ 1 :=
    fun j k l => (mul _ _).trans (by rw [hX]; simpa using l2 j k)
  rw [rndPoly_eq]
  set Y : Fin 6 → MvPolynomial (Fin 6) (ZMod 2) := X
  have b1 : (Y 0 + Y 1).support.card ≤ 2 := (add _ _).trans (by rw [hX, hX])
  have b2 : (Y 0 + Y 1 + Y 2).support.card ≤ 3 := (add _ _).trans (by rw [hX]; omega)
  have b3 : (Y 0 + Y 1 + Y 2 + Y 3).support.card ≤ 4 := (add _ _).trans (by rw [hX]; omega)
  have b4 : (Y 0 + Y 1 + Y 2 + Y 3 + Y 2 * Y 3).support.card ≤ 5 :=
    (add _ _).trans (by have := l2 2 3; omega)
  have b5 : (Y 0 + Y 1 + Y 2 + Y 3 + Y 2 * Y 3 + Y 4 * Y 5).support.card ≤ 6 :=
    (add _ _).trans (by have := l2 4 5; omega)
  have b6 : (Y 0 + Y 1 + Y 2 + Y 3 + Y 2 * Y 3 + Y 4 * Y 5 + Y 4 * Y 5 * Y 2).support.card ≤ 7 :=
    (add _ _).trans (by have := l3 4 5 2; omega)
  exact (add _ _).trans (by have := l3 4 5 3; omega)

end FheSchemes.CarrySave
