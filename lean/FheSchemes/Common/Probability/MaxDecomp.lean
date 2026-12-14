/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Sums over sample vectors, split at the largest sample

KeyGen of [DGHV10, §3] draws `x_0, …, x_τ` and "relabel[s] so that `x_0` is the largest".
To average over its keys we sum over all coin vectors `c : Fin (n+1) → α` and move the largest
coordinate to position `0`. Here `Q : α → ℕ` is the ranking (the quotient `q_p(x)` in DGHV) and
`am c` is any index of a largest coordinate.

* `sum_le_split`: `∑_c F(c ∘ swap 0 (am c)) ≤ (n+1)·∑_a ∑_{r : Q(r_i) ≤ Q(a)} F(cons a r)`
  for `F ≥ 0` (a largest coordinate is weakly largest);
* `split_le_sum`: `(n+1)·∑_a ∑_{r : Q(r_i) < Q(a)} F(cons a r) ≤ ∑_c F(c ∘ swap 0 (am c))`
  (on vectors with a unique largest coordinate, `am` must pick it);
* `card_pi_filter`: `#{r | ∀ i, r_i ∈ s} = #s^n`.
-/

namespace FheSchemes.MaxDecomp

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Precomposition with a permutation of the indices. -/
def permEquiv (σ : Equiv.Perm (Fin (n + 1))) : (Fin (n + 1) → α) ≃ (Fin (n + 1) → α) where
  toFun c := c ∘ σ
  invFun c := c ∘ σ.symm
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

lemma sum_comp_perm (σ : Equiv.Perm (Fin (n + 1))) (f : (Fin (n + 1) → α) → ℝ) :
    ∑ c, f (c ∘ σ) = ∑ c, f c :=
  Fintype.sum_equiv (permEquiv σ) _ _ (fun _ => rfl)

lemma sum_cons (G : α → (Fin n → α) → ℝ) :
    ∑ c : Fin (n + 1) → α, G (c 0) (Fin.tail c) = ∑ a, ∑ r, G a r := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _ _ (fun c => rfl)

lemma card_pi_filter (s : Finset α) :
    (univ.filter fun r : Fin n → α => ∀ i, r i ∈ s).card = s.card ^ n := by
  have : (univ.filter fun r : Fin n → α => ∀ i, r i ∈ s) = Fintype.piFinset fun _ => s := by
    ext r; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]; simp

variable (Q : α → ℕ)

lemma swap_zero_apply (c : Fin (n + 1) → α) (k : Fin (n + 1)) :
    (c ∘ Equiv.swap 0 k) 0 = c k := by simp

/-- **Upper bound** through a weakly largest coordinate. -/
theorem sum_le_split (am : (Fin (n + 1) → α) → Fin (n + 1))
    (ham : ∀ (c : Fin (n + 1) → α) (i : Fin (n + 1)), Q (c i) ≤ Q (c (am c))) (F : (Fin (n + 1) → α) → ℝ) (hF : ∀ c, 0 ≤ F c) :
    ∑ c, F (c ∘ Equiv.swap 0 (am c)) ≤
      (n + 1) * ∑ a, ∑ r : Fin n → α, if (∀ i, Q (r i) ≤ Q a) then F (Fin.cons a r) else 0 := by
  classical
  have step1 : ∀ c, F (c ∘ Equiv.swap 0 (am c)) ≤
      ∑ k, if (∀ i, Q (c i) ≤ Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0 := by
    intro c
    rw [← Finset.sum_erase_add _ _ (mem_univ (am c)), if_pos (ham c)]
    have : 0 ≤ ∑ k ∈ univ.erase (am c),
        (if (∀ i, Q (c i) ≤ Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) :=
      sum_nonneg fun k _ => by split_ifs <;> simp [hF]
    linarith
  have step2 : ∀ k : Fin (n + 1), ∑ c : Fin (n + 1) → α,
      (if (∀ i, Q (c i) ≤ Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) =
      ∑ a, ∑ r : Fin n → α, if (∀ i, Q (r i) ≤ Q a) then F (Fin.cons a r) else 0 := by
    intro k
    rw [← sum_comp_perm (Equiv.swap 0 k)]
    have e : ∀ c : Fin (n + 1) → α, (if (∀ i, Q ((c ∘ Equiv.swap 0 k) i) ≤
        Q ((c ∘ Equiv.swap 0 k) k)) then F ((c ∘ Equiv.swap 0 k) ∘ Equiv.swap 0 k) else 0) =
        (if (∀ i : Fin n, Q (Fin.tail c i) ≤ Q (c 0)) then F (Fin.cons (c 0) (Fin.tail c))
          else 0) := by
      intro c
      have h1 : (c ∘ Equiv.swap 0 k) ∘ Equiv.swap 0 k = c := by funext i; simp
      have h2 : (c ∘ Equiv.swap 0 k) k = c 0 := by simp
      rw [h1, h2, Fin.cons_self_tail]
      congr 1
      apply propext
      constructor
      · intro h i; have := h ((Equiv.swap 0 k) i.succ); simpa [Fin.tail] using this
      · intro h i
        have : ∀ j, Q (c j) ≤ Q (c 0) := fun j =>
          Fin.cases le_rfl (fun j => h j) j
        simpa using this ((Equiv.swap 0 k) i)
    simp_rw [e]
    exact sum_cons (fun a r => if (∀ i, Q (r i) ≤ Q a) then F (Fin.cons a r) else 0)
  calc ∑ c, F (c ∘ Equiv.swap 0 (am c))
      ≤ ∑ c, ∑ k, (if (∀ i, Q (c i) ≤ Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) :=
        sum_le_sum fun c _ => step1 c
    _ = ∑ k, ∑ c, (if (∀ i, Q (c i) ≤ Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) :=
        Finset.sum_comm
    _ = ∑ _k : Fin (n + 1), ∑ a, ∑ r : Fin n → α,
          (if (∀ i, Q (r i) ≤ Q a) then F (Fin.cons a r) else 0) :=
        sum_congr rfl fun k _ => step2 k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Lower bound** through a unique largest coordinate. -/
theorem split_le_sum (am : (Fin (n + 1) → α) → Fin (n + 1))
    (ham : ∀ (c : Fin (n + 1) → α) (i : Fin (n + 1)), Q (c i) ≤ Q (c (am c))) (F : (Fin (n + 1) → α) → ℝ) (hF : ∀ c, 0 ≤ F c) :
    (n + 1) * ∑ a, ∑ r : Fin n → α, (if (∀ i, Q (r i) < Q a) then F (Fin.cons a r) else 0) ≤
      ∑ c, F (c ∘ Equiv.swap 0 (am c)) := by
  classical
  have step1 : ∀ c, ∑ k, (if (∀ i, i ≠ k → Q (c i) < Q (c k)) then F (c ∘ Equiv.swap 0 k)
      else 0) ≤ F (c ∘ Equiv.swap 0 (am c)) := by
    intro c
    by_cases hu : ∃ k, ∀ i, i ≠ k → Q (c i) < Q (c k)
    · obtain ⟨k, hk⟩ := hu
      have hak : am c = k := by
        by_contra hne
        exact absurd (ham c k) (not_le.mpr (hk _ hne))
      rw [Finset.sum_eq_single k]
      · rw [if_pos hk, hak]
      · intro j _ hj
        rw [if_neg]
        intro hj'
        have h1 := hk j hj
        have h2 := hj' k (Ne.symm hj)
        omega
      · simp
    · push Not at hu
      rw [Finset.sum_eq_zero]
      · exact hF _
      · intro k _
        rw [if_neg]
        intro h
        obtain ⟨i, hi, hle⟩ := hu k
        exact absurd (h i hi) (not_lt.mpr hle)
  have step2 : ∀ k : Fin (n + 1), ∑ c : Fin (n + 1) → α,
      (if (∀ i, i ≠ k → Q (c i) < Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) =
      ∑ a, ∑ r : Fin n → α, if (∀ i, Q (r i) < Q a) then F (Fin.cons a r) else 0 := by
    intro k
    rw [← sum_comp_perm (Equiv.swap 0 k)]
    have e : ∀ c : Fin (n + 1) → α, (if (∀ i, i ≠ k → Q ((c ∘ Equiv.swap 0 k) i) <
        Q ((c ∘ Equiv.swap 0 k) k)) then F ((c ∘ Equiv.swap 0 k) ∘ Equiv.swap 0 k) else 0) =
        (if (∀ i : Fin n, Q (Fin.tail c i) < Q (c 0)) then F (Fin.cons (c 0) (Fin.tail c))
          else 0) := by
      intro c
      have h1 : (c ∘ Equiv.swap 0 k) ∘ Equiv.swap 0 k = c := by funext i; simp
      have h2 : (c ∘ Equiv.swap 0 k) k = c 0 := by simp
      rw [h1, h2, Fin.cons_self_tail]
      congr 1
      apply propext
      constructor
      · intro h i
        have := h ((Equiv.swap 0 k) i.succ) (by
          intro heq
          have h3 : i.succ = 0 := by simpa using congrArg (Equiv.swap 0 k) heq
          exact Fin.succ_ne_zero i h3)
        simpa [Fin.tail] using this
      · intro h i hi
        have hi' : (Equiv.swap 0 k) i ≠ 0 := by
          intro h0
          apply hi
          have := congrArg (Equiv.swap 0 k) h0
          simpa using this
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hi'
        have := h j
        simp only [Fin.tail] at this
        simpa [← hj] using this
    simp_rw [e]
    exact sum_cons (fun a r => if (∀ i, Q (r i) < Q a) then F (Fin.cons a r) else 0)
  calc (n + 1 : ℝ) * ∑ a, ∑ r : Fin n → α,
        (if (∀ i, Q (r i) < Q a) then F (Fin.cons a r) else 0)
      = ∑ k : Fin (n + 1), ∑ c,
          (if (∀ i, i ≠ k → Q (c i) < Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) := by
        simp_rw [step2]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ = ∑ c, ∑ k, (if (∀ i, i ≠ k → Q (c i) < Q (c k)) then F (c ∘ Equiv.swap 0 k) else 0) :=
        Finset.sum_comm
    _ ≤ _ := sum_le_sum fun c _ => step1 c

end FheSchemes.MaxDecomp
