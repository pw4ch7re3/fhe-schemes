/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Multivariate evaluation as a sequence of one-dimensional transforms

Algebraic core of the evaluation map of [GV23, §5.1] ([HS15]): the slots of the input hold the
powerful-basis coefficients `c_{j₁,…,j_t}`, stage `i` is a one-dimensional linear transformation
in dimension `i` with matrix `m_{j,k} = ζ_{i,j}^k`, and after all stages the slot at
`(e₁, …, e_t)` holds `α'(ζ_{1,e₁}, …, ζ_{t,e_t}) = Σ_j c_j Π_i ζ_{i,e_i}^{j_i}` ([GV23, §5.1]: "The
correctness of the above procedure follows from the fact that `β_t(x) = α(x)`").

Indices are `e : ∀ i : Fin t, Fin (L i)` (a hypercube with sides `L i`); the weights `w i e k`
play the role of `ζ_{i,e}^k`.

* `stage i β`: `β'(e) = Σ_k w_i(e_i, k) · β(e[i ↦ k])` (Eq. (14) in dimension `i`).
* `stages n`: stages `0, …, n−1` applied in order.
* `stages_eq` (**[GV23, §5.1]**): after stage `i` the slot at `e` holds
  `Σ_{j₀,…,j_{i}} c_{j₀,…,j_i,e_{i+1},…} Π_{k ≤ i} w_k(e_k, j_k)`.
* `stages_all`: after all `t` stages the slot holds `Σ_j c_j Π_i w_i(e_i, j_i)`.
-/

namespace FheSchemes

namespace StagedEval

open Finset

variable {E : Type*} [CommRing E] {t : ℕ} {L : Fin t → ℕ}

/-- The hypercube of indices. -/
abbrev Idx (L : Fin t → ℕ) := ∀ i : Fin t, Fin (L i)

/-- **Algorithm** (one-dimensional transformation in dimension `i`, [GV23, Eq. (14)]). -/
def stage (w : ∀ i : Fin t, Fin (L i) → Fin (L i) → E) (i : Fin t) (β : Idx L → E) :
    Idx L → E :=
  fun e => ∑ k : Fin (L i), w i (e i) k * β (Function.update e i k)

/-- **Algorithm** (the evaluation map, [GV23, §5.1]): stages `0, …, n−1` in order. -/
def stages (w : ∀ i : Fin t, Fin (L i) → Fin (L i) → E) : ℕ → (Idx L → E) → Idx L → E
  | 0, β => β
  | n + 1, β => if h : n < t then stage w ⟨n, h⟩ (stages w n β) else stages w n β

/-- The indices `j` that agree with `e` in every dimension `≥ n`. -/
def agree (n : ℕ) (e : Idx L) : Finset (Idx L) :=
  univ.filter fun j => ∀ i : Fin t, n ≤ (i : ℕ) → j i = e i

/-- **Theorem** ([GV23, §5.1], the output of stage `n`). -/
theorem stages_eq (w : ∀ i : Fin t, Fin (L i) → Fin (L i) → E) (c : Idx L → E) :
    ∀ n, n ≤ t → ∀ e, stages w n c e =
      ∑ j ∈ agree n e, c j * ∏ i : Fin t, if (i : ℕ) < n then w i (e i) (j i) else 1
  | 0, _, e => by
    have : agree 0 e = {e} := by
      ext j; simp only [agree, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext fun i => h i (Nat.zero_le _), fun h i _ => h ▸ rfl⟩
    simp [stages, this]
  | n + 1, hn, e => by
    have hlt : n < t := hn
    set i₀ : Fin t := ⟨n, hlt⟩
    simp only [stages, hlt, ↓reduceDIte, stage]
    simp_rw [stages_eq w c n hlt.le, mul_sum]
    -- regroup the double sum by the value `k = j i₀`
    rw [← sum_fiberwise (agree (n + 1) e) (fun j => j i₀)]
    refine sum_congr rfl fun k _ => ?_
    -- `agree n (e[i₀ ↦ k]) = {j ∈ agree (n+1) e | j i₀ = k}`
    have hset : agree n (Function.update e i₀ k) =
        (agree (n + 1) e).filter fun j => j i₀ = k := by
      ext j
      simp only [agree, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i (by omega)
          rwa [Function.update_of_ne (fun h' => by subst h'; simp [i₀] at hi)] at this
        · simpa using h i₀ le_rfl
      · rintro ⟨h, hk⟩ i hi
        by_cases hii : i = i₀
        · subst hii; simpa using hk
        · rw [Function.update_of_ne hii]
          exact h i (by
            rcases Nat.lt_or_ge (i : ℕ) (n + 1) with h' | h'
            · exact absurd (Fin.ext (by simp [i₀]; omega)) hii
            · exact h')
    rw [hset]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j i₀ = k := (mem_filter.1 hj).2
    rw [← mul_assoc, mul_comm (w i₀ (e i₀) k), mul_assoc]
    congr 1
    rw [← Finset.prod_erase_mul _ _ (mem_univ i₀), ← Finset.prod_erase_mul _ _ (mem_univ i₀)]
    have h1 : (if (i₀ : ℕ) < n + 1 then w i₀ (e i₀) (j i₀) else 1) = w i₀ (e i₀) k := by
      simp [i₀, hjk]
    have h2 : (if (i₀ : ℕ) < n then w i₀ (Function.update e i₀ k i₀) (j i₀) else 1) = 1 := by
      simp [i₀]
    rw [h1, h2, mul_one, mul_comm]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := ne_of_mem_erase hi
    rw [Function.update_of_ne hne]
    have : (i : ℕ) ≠ n := fun h => hne (Fin.ext h)
    by_cases h3 : (i : ℕ) < n
    · have h4 : (i : ℕ) < n + 1 := by omega
      simp only [h3, h4, ↓reduceIte]
    · have h4 : ¬ (i : ℕ) < n + 1 := by omega
      simp only [h3, h4, ↓reduceIte]

/-- **Theorem** ([GV23, §5.1], `β_t = α`). After all `t` stages the slot at `e` holds
`Σ_j c_j Π_i w_i(e_i, j_i)`, i.e. `α'(ζ_{1,e₁}, …, ζ_{t,e_t})` for `w_i(e, k) = ζ_{i,e}^k`. -/
theorem stages_all (w : ∀ i : Fin t, Fin (L i) → Fin (L i) → E) (c : Idx L → E) (e : Idx L) :
    stages w t c e = ∑ j, c j * ∏ i : Fin t, w i (e i) (j i) := by
  rw [stages_eq w c t le_rfl e]
  have : agree t e = univ := by
    ext j; simp only [agree, mem_filter, mem_univ, true_and, iff_true]
    intro i hi; exact absurd i.2 (by omega)
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  exact prod_congr rfl fun i _ => by simp only [i.2, ↓reduceIte]

end StagedEval

end FheSchemes
