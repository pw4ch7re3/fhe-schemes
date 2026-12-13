/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Counting separated integer points in a cube

[SS11, proof of Lemma 3.2]: "If we center a hypercube `C(λ)` of sidelength `λ` on each of the
`N(B, k)` points of `I_{S'} + qℤ^n` in `C(2B)`, the resulting `N(B, k)` hypercubes do not
intersect, and yet are all contained within the enlarged hypercube `C(2B + λ)`. It follows that
`N(B, k) ≤ vol(C(2B+λ))/vol(C(λ)) = (2B/λ + 1)^n`."

The volume argument is replaced by a pigeonhole argument with the same bound: the map
`x ↦ (⌊(x_i + B)/λ⌋)_i` is injective on a `λ`-separated set (two points with the same image are
closer than `λ` in every coordinate) and takes at most `⌊2B/λ⌋ + 1` values per coordinate.

* `card_le_of_sep` : `|P| ≤ (2B/λ + 1)^n` for `P ⊆ (−B, B)^n` with `‖x − y‖_∞ ≥ λ` on `P`.
-/

namespace FheSchemes

/-- **Lemma** ([SS11, proof of Lemma 3.2], packing bound). A set `P ⊆ ℤ^n ∩ (−B, B)^n` whose
distinct points are at `ℓ_∞`-distance `≥ λ` has at most `(2B/λ + 1)^n` points. -/
theorem card_le_of_sep {n : ℕ} (P : Finset (Fin n → ℤ)) {B lam : ℝ} (hlam : 0 < lam)
    (hB0 : 0 ≤ B) (hB : ∀ x ∈ P, ∀ i, |((x i : ℤ) : ℝ)| < B)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ i, lam ≤ |((x i : ℤ) : ℝ) - ((y i : ℤ) : ℝ)|) :
    (P.card : ℝ) ≤ (2 * B / lam + 1) ^ n := by
  classical
  set g : (Fin n → ℤ) → (Fin n → ℕ) := fun x i => ⌊(((x i : ℤ) : ℝ) + B) / lam⌋₊
  set M := ⌊2 * B / lam⌋₊
  have hinj : Set.InjOn g P := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    have he := congrFun hxy i
    simp only [g] at he
    have hax : 0 ≤ (((x i : ℤ) : ℝ) + B) / lam := by
      have := (abs_lt.mp (hB x hx i)).1; exact div_nonneg (by linarith) hlam.le
    have hay : 0 ≤ (((y i : ℤ) : ℝ) + B) / lam := by
      have := (abs_lt.mp (hB y hy i)).1; exact div_nonneg (by linarith) hlam.le
    have h1 := Nat.floor_le hax
    have h2 := Nat.lt_floor_add_one ((((x i : ℤ) : ℝ) + B) / lam)
    have h3 := Nat.floor_le hay
    have h4 := Nat.lt_floor_add_one ((((y i : ℤ) : ℝ) + B) / lam)
    rw [he] at h1 h2
    have hlt : |(((x i : ℤ) : ℝ) + B) / lam - (((y i : ℤ) : ℝ) + B) / lam| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hlam, div_lt_one hlam] at hlt
    have : ((x i : ℤ) : ℝ) + B - (((y i : ℤ) : ℝ) + B) = ((x i : ℤ) : ℝ) - ((y i : ℤ) : ℝ) := by
      ring
    rw [this] at hlt
    linarith
  have hmaps : ∀ x ∈ P, g x ∈ Fintype.piFinset fun _ : Fin n => Finset.range (M + 1) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := (abs_lt.mp (hB x hx i)).2
    rw [div_le_div_iff_of_pos_right hlam]
    linarith
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin] at hcard
  calc (P.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hcard
    _ ≤ (2 * B / lam + 1) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * B / lam by positivity)
      linarith

end FheSchemes
