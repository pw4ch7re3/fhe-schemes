import FheSchemes.Common.NegacyclicMul

/-!
# Coefficients of a negacyclic product

`(negConv x y)_k = ∑_i ±x_i y_{k−i}`: every coefficient of `x·y` in `R[X]/(X^N+1)` is a signed
combination of the coefficients of `y`, each used once (`k − i` taken in `ℤ/Nℤ`).

* `negShift_iterate_apply` : `(X^i y)_k = y_{k−i}` if `i ≤ k`, `−y_{k−i}` otherwise (`i < N`).
* `negConv_apply_eq_sum` : `(negConv x y)_k = ∑_i negSign k i · x_i · y_{k−i}`.
* `negConv_apply_eq_sum_reindex` : the same sum indexed by `j = k − i`, so that the weight of
  `y_j` is `±x_{k−j}`.
-/

namespace FheSchemes

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

/-- The sign of `x_i y_{k−i}` in `(x·y)_k`. -/
def negSign (k i : Fin N) : ℤ := if (i : ℕ) ≤ k then 1 else -1

theorem negShift_iterate_apply_nat (y : Fin N → R) (k : Fin N) :
    ∀ i : ℕ, (hi : i < N) →
      negShift^[i] y k = (negSign k ⟨i, hi⟩ : R) * y (k - ⟨i, hi⟩) := by
  intro i
  induction i generalizing k with
  | zero =>
    intro hi
    have : (k - ⟨0, hi⟩ : Fin N) = k := by ext; simp
    simp [negSign]
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply']
    have hdef : ∀ (z : Fin N → R) (k : Fin N), negShift z k =
        if h : (k : ℕ) = 0 then -z ⟨N - 1, by omega⟩ else z ⟨k - 1, by omega⟩ :=
      fun _ _ => rfl
    rw [hdef]
    split_ifs with hk
    · rw [ih ⟨N - 1, by omega⟩ (by omega)]
      have hs : negSign (⟨N - 1, by omega⟩ : Fin N) ⟨i, by omega⟩ = 1 := by
        simp [negSign]; omega
      have hs' : negSign k ⟨i + 1, hi⟩ = -1 := by simp [negSign]; omega
      have he : ((⟨N - 1, by omega⟩ : Fin N) - ⟨i, by omega⟩) = k - ⟨i + 1, hi⟩ := by
        ext
        rw [Fin.sub_def, Fin.sub_def]
        simp only [hk]
        rw [Nat.add_zero, show N - i + (N - 1) = N - (i + 1) + N by omega, Nat.add_mod_right]
      rw [hs, hs', he]; push_cast; ring
    · rw [ih ⟨(k : ℕ) - 1, by omega⟩ (by omega)]
      have he : ((⟨(k : ℕ) - 1, by omega⟩ : Fin N) - ⟨i, by omega⟩) = k - ⟨i + 1, hi⟩ := by
        ext
        rw [Fin.sub_def, Fin.sub_def]
        simp only [Fin.val_mk]
        congr 1; omega
      have hs : negSign (⟨(k : ℕ) - 1, by omega⟩ : Fin N) ⟨i, by omega⟩ =
          negSign k ⟨i + 1, hi⟩ := by
        simp only [negSign, Fin.val_mk]
        split_ifs <;> first | rfl | omega
      rw [hs, he]

theorem negShift_iterate_apply (y : Fin N → R) (k i : Fin N) :
    negShift^[i] y k = (negSign k i : R) * y (k - i) :=
  negShift_iterate_apply_nat y k i i.2

theorem negConv_apply_eq_sum (x y : Fin N → R) (k : Fin N) :
    negConv x y k = ∑ i, (negSign k i : R) * x i * y (k - i) := by
  unfold negConv
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, negShift_iterate_apply]; ring

/-- **Theorem.** `(x·y)_k = ∑_j (±x_{k−j}) y_j`. -/
theorem negConv_apply_eq_sum_reindex (x y : Fin N → R) (k : Fin N) :
    negConv x y k = ∑ j, ((negSign k (k - j) : R) * x (k - j)) * y j := by
  rw [negConv_apply_eq_sum]
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun i => ?_
  simp [Equiv.subLeft, sub_sub_cancel]

theorem abs_negSign (k i : Fin N) : |(negSign k i : ℤ)| = 1 := by
  unfold negSign; split_ifs <;> simp

end FheSchemes
