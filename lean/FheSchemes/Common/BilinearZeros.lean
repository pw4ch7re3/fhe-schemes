/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Zeros of a bilinear form over `ℤ/q` ([CMNT11, §4.3])

For a `β × β` matrix `A` over `ZMod q` (`q` prime) let `Q(u, v) = Σ_{i,j} a_{ij}·u_i·v_j`.
[CMNT11, Lemma 4.2] counts the zeros of `Q` through the rank of `A`. We need only the upper
bounds that the proof uses, and prove them by elimination:

* `card_dot_zero_le`: a nonzero linear form `w·v` has at most `q^{β−1}` zeros;
* `card_ker_le_one`, `card_ker_le_two`: the left kernel `{u | uᵀA = 0}` has at most
  `q^{β−1}` elements if `A ≠ 0` and at most `q^{β−2}` if some `2 × 2` minor of `A` is nonzero
  (rank `≥ 2`);
* `card_bil_zero_le`: `#{(u, v) | Q(u, v) = 0} ≤ N₀·q^β + q^β·q^{β−1}` with `N₀` the size of the
  left kernel, so `Pr[Q(u, v) = 0] ≤ 1/q + N₀/q^β`.

These give `Pr[Q = 0] − 1/q ≤ 1/q` for `A ≠ 0` and `≤ 1/q²` for rank `≥ 2`, which is what
the proof of Lemma 4.2 uses from the exact count `q^{2β−1} + q^{2β−r} − q^{2β−r−1}`.
-/

namespace FheSchemes.BilinearZeros

open Finset

variable {q : ℕ} {β : ℕ}

/-- The bilinear form `Q_A(u, v) = Σ_{i,j} a_{ij}·u_i·v_j`. -/
def bil (A : Fin β → Fin β → ZMod q) (u v : Fin β → ZMod q) : ZMod q :=
  ∑ i, ∑ j, A i j * u i * v j

/-- The left kernel `{u | uᵀA = 0}`. -/
def ker [NeZero q] (A : Fin β → Fin β → ZMod q) : Finset (Fin β → ZMod q) :=
  {u | ∀ j, ∑ i, A i j * u i = 0}

lemma card_fun_ne [NeZero q] (l : Fin β) :
    Fintype.card ({j // j ≠ l} → ZMod q) = q ^ (β - 1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]

/-- **A nonzero linear form takes each value at most `q^{β−1}` times.** -/
theorem card_dot_eq_le [Fact q.Prime] (w : Fin β → ZMod q) (c : ZMod q) {l : Fin β}
    (hl : w l ≠ 0) : #{v : Fin β → ZMod q | ∑ j, w j * v j = c} ≤ q ^ (β - 1) := by
  rw [← card_fun_ne (q := q) l, ← card_univ]
  refine card_le_card_of_injOn (fun v j => v j) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro v hv v' hv' e
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
  have hoff : ∀ j, j ≠ l → v j = v' j := fun j hj => congrFun e ⟨j, hj⟩
  funext j
  by_cases hj : j = l
  · subst hj
    have h1 := add_sum_erase univ (fun j => w j * v j) (mem_univ j)
    have h2 := add_sum_erase univ (fun j => w j * v' j) (mem_univ j)
    have hs : ∑ x ∈ univ.erase j, w x * v x = ∑ x ∈ univ.erase j, w x * v' x :=
      sum_congr rfl fun x hx => by rw [hoff x (ne_of_mem_erase hx)]
    have : w j * v j = w j * v' j := by
      have := h1.trans hv; have := h2.trans hv'
      linear_combination h1.trans hv - h2.trans hv' - hs
    exact mul_left_cancel₀ hl this
  · exact hoff j hj

/-- **A nonzero linear form has at most `q^{β−1}` zeros.** -/
theorem card_dot_zero_le [Fact q.Prime] (w : Fin β → ZMod q) {l : Fin β} (hl : w l ≠ 0) :
    #{v : Fin β → ZMod q | ∑ j, w j * v j = 0} ≤ q ^ (β - 1) :=
  card_dot_eq_le w 0 hl

/-- **If `A ≠ 0`, the left kernel has at most `q^{β−1}` elements.** -/
theorem card_ker_le_one [Fact q.Prime] (A : Fin β → Fin β → ZMod q) {k l : Fin β} (h : A k l ≠ 0) :
    #(ker A) ≤ q ^ (β - 1) := by
  refine le_trans (card_le_card fun u hu => ?_) (card_dot_zero_le (fun i => A i l) h)
  simp only [ker, mem_filter, mem_univ, true_and] at hu ⊢
  exact hu l

lemma card_ne_ne [NeZero q] {k k' : Fin β} (hk : k ≠ k') :
    Fintype.card ({i // i ≠ k ∧ i ≠ k'} → ZMod q) = q ^ (β - 2) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype]
  congr 1
  have : (univ.filter fun i : Fin β => i ≠ k ∧ i ≠ k') = (univ.erase k).erase k' := by
    ext i; simp [and_comm]
  rw [this, card_erase_of_mem (mem_erase.mpr ⟨hk.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- **If a `2 × 2` minor of `A` is nonzero, the left kernel has at most `q^{β−2}`
elements.** -/
theorem card_ker_le_two [Fact q.Prime] (A : Fin β → Fin β → ZMod q) {k k' l l' : Fin β} (hk : k ≠ k')
    (hdet : A k l * A k' l' - A k' l * A k l' ≠ 0) :
    #(ker A) ≤ q ^ (β - 2) := by
  rw [← card_ne_ne (q := q) hk, ← card_univ]
  refine card_le_card_of_injOn (fun u (i : {i // i ≠ k ∧ i ≠ k'}) => u i)
    (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro u hu u' hu' e
  simp only [ker, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hu'
  have hoff : ∀ i, i ≠ k → i ≠ k' → u i = u' i := fun i h1 h2 => congrFun e ⟨i, h1, h2⟩
  have hcol : ∀ j, A k j * (u k - u' k) + A k' j * (u k' - u' k') = 0 := by
    intro j
    have hs : ∑ i, A i j * (u i - u' i) = 0 := by
      simp only [mul_sub, sum_sub_distrib, hu j, hu' j, sub_self]
    rw [Fintype.sum_eq_add k k' hk fun i hi => by rw [hoff i hi.1 hi.2, sub_self, mul_zero]] at hs
    exact hs
  have e1 := hcol l
  have e2 := hcol l'
  have hdk : u k - u' k = 0 := by
    have : (A k l * A k' l' - A k' l * A k l') * (u k - u' k) = 0 := by
      linear_combination A k' l' * e1 - A k' l * e2
    exact (mul_eq_zero.mp this).resolve_left hdet
  have hdk' : u k' - u' k' = 0 := by
    have : (A k l * A k' l' - A k' l * A k l') * (u k' - u' k') = 0 := by
      linear_combination A k l * e2 - A k l' * e1
    exact (mul_eq_zero.mp this).resolve_left hdet
  funext i
  by_cases h1 : i = k
  · subst h1; exact sub_eq_zero.mp hdk
  by_cases h2 : i = k'
  · subst h2; exact sub_eq_zero.mp hdk'
  exact hoff i h1 h2

lemma bil_eq (A : Fin β → Fin β → ZMod q) (u v : Fin β → ZMod q) :
    bil A u v = ∑ j, (∑ i, A i j * u i) * v j := by
  unfold bil
  rw [sum_comm]
  simp only [sum_mul]

/-- **Level sets of `Q_A`**: `#{(u, v) | Q_A(u, v) = c} ≤ N₀·q^β + q^β·q^{β−1}`. -/
theorem card_bil_eq_le [Fact q.Prime] (A : Fin β → Fin β → ZMod q) (c : ZMod q) :
    #{uv : (Fin β → ZMod q) × (Fin β → ZMod q) | bil A uv.1 uv.2 = c} ≤
      #(ker A) * q ^ β + q ^ β * q ^ (β - 1) := by
  have hq : Fintype.card (Fin β → ZMod q) = q ^ β := by simp [Fintype.card_fun, ZMod.card]
  rw [card_filter, Fintype.sum_prod_type]
  have hrow : ∀ u : Fin β → ZMod q, (∑ v, if bil A u v = c then 1 else 0) ≤
      if u ∈ ker A then q ^ β else q ^ (β - 1) := by
    intro u
    rw [← card_filter]
    split_ifs with hu
    · rw [← hq]; exact card_le_univ _
    · simp only [ker, mem_filter, mem_univ, true_and, not_forall] at hu
      obtain ⟨j, hj⟩ := hu
      simp only [bil_eq]
      exact card_dot_eq_le _ c hj
  refine (sum_le_sum fun u _ => hrow u).trans ?_
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have : (univ.filter fun u => u ∈ ker A) = ker A := by ext; simp
  rw [this]
  gcongr
  rw [← hq]; exact card_le_univ _

end FheSchemes.BilinearZeros
