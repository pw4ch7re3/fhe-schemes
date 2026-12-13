/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMul
import FheSchemes.Common.NegacyclicMap

/-!
# The automorphism `X ↦ X⁻¹` of `R[X]/(X^N+1)`

`X⁻¹ = X^{2N−1}` in `R[X]/(X^N+1)`, and `(X^{2N−1})^N = −1`, so `σ : m(X) ↦ m(X⁻¹)` is a ring
endomorphism (an involution). On coefficients it fixes `m_0` and sends `m_i` to position `N − i`
with a sign: `σ(m) = m_0 − Σ_{i ≥ 1} m_i X^{N−i}` ([LW26, §4.2]: the key `f(X⁻¹)` has coefficient
vector `(f_0, −f_{N−1}, …, −f_1)`).

This is the case `t = 2N − 1` of the automorphisms `κ_t` of `Common/NegacyclicRingAut` on the
BGV/CKKS branch; it is stated here with its coefficient formula for the NTRU schemes of this
branch and should be identified with `autR (2N−1)` when the branches merge.

* `autNeg`, `autNeg_root` : the ring endomorphism, `σ(X) = X^{2N−1}`.
* `autNeg_ofCoeffs`, `coeff_autNeg` : `σ(m)_0 = m_0`, `σ(m)_k = −m_{−k}` for `k ≠ 0`.
* `map_autNeg` : `σ` commutes with reduction of coefficients.
* `autNeg_autNeg` : `σ ∘ σ = id`.
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

variable {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}

/-- **Definition.** `σ : m(X) ↦ m(X⁻¹) = m(X^{2N−1})` on `R[X]/(X^N+1)`. -/
noncomputable def autNeg [NeZero N] : NegacyclicRing R N →+* NegacyclicRing R N :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ ^ (2 * N - 1)) (by
    show eval₂ _ _ (X ^ N + C 1) = 0
    rw [eval₂_add, eval₂_X_pow, eval₂_C, ← pow_mul, mul_comm, pow_mul, root_pow_N]
    have h : Odd (2 * N - 1) := ⟨N - 1, by have := NeZero.pos N; omega⟩
    rw [h.neg_one_pow]; simp)

variable [NeZero N]

@[simp] lemma autNeg_of (r : R) : autNeg (N := N) (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := by
  simp [autNeg]

@[simp] lemma autNeg_root :
    autNeg (R := R) (N := N) (AdjoinRoot.root _) = AdjoinRoot.root _ ^ (2 * N - 1) := by
  simp [autNeg]

omit [NeZero N] in
/-- `X^{(2N−1)i} = −X^{N−i}` for `0 < i < N`. -/
lemma root_pow_autNeg {i : ℕ} (h0 : 0 < i) (hi : i < N) :
    (AdjoinRoot.root (negacyclicPoly R N)) ^ ((2 * N - 1) * i)
      = -(AdjoinRoot.root (negacyclicPoly R N)) ^ (N - i) := by
  have e : (2 * N - 1) * i = N * (2 * (i - 1)) + N + (N - i) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    have : 2 * N * j ≥ 0 := Nat.zero_le _
    have h2 : 2 * N * j = N * (2 * j) := by ring
    omega
  rw [e, pow_add, pow_add, pow_mul, root_pow_N]
  simp [pow_mul]

/-- **Theorem.** `σ(Σ m_i X^i) = m_0 − Σ_{i ≥ 1} m_i X^{N−i}`. -/
theorem autNeg_ofCoeffs (v : Fin N → R) :
    autNeg (ofCoeffs v) = ofCoeffs fun k => if (k : ℕ) = 0 then v 0 else -v (-k) := by
  rw [ofCoeffs_eq_sum, ofCoeffs_eq_sum, map_sum]
  simp only [map_mul, autNeg_of, map_pow, autNeg_root, ← pow_mul]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun i => ?_
  simp only [Equiv.neg_apply, neg_neg]
  by_cases hi : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi
    subst this
    simp
  · have hni : ((-i : Fin N) : ℕ) = N - i := by
      rw [Fin.val_neg']
      rw [Nat.mod_eq_of_lt (by omega)]
    have hne : ((-i : Fin N) : ℕ) ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hni, root_pow_autNeg (by omega) i.2, map_neg]
    ring

lemma coeff_autNeg [Nontrivial R] (x : NegacyclicRing R N) (k : Fin N) :
    coeff (autNeg x) k = if (k : ℕ) = 0 then coeff x 0 else -coeff x (-k) := by
  conv_lhs => rw [← ofCoeffs_coeff x]
  rw [autNeg_ofCoeffs, coeff_ofCoeffs]

/-- **Theorem.** `σ` commutes with every change of coefficient ring. -/
theorem map_autNeg (f : R →+* S) (x : NegacyclicRing R N) :
    map f (autNeg x) = autNeg (map f x) := by
  have : (map (N := N) f).comp autNeg = autNeg.comp (map f) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r
      simp [map]
    · simp [map]
  exact congrArg (fun φ => φ x) this

/-- **Theorem.** `σ` is an involution. -/
theorem autNeg_autNeg [Nontrivial R] (x : NegacyclicRing R N) : autNeg (autNeg x) = x := by
  apply coeff_injective
  funext k
  rw [coeff_autNeg, coeff_autNeg, coeff_autNeg]
  by_cases hk : (k : ℕ) = 0
  · have : k = 0 := Fin.ext hk
    subst this; simp
  · have hnk : ((-k : Fin N) : ℕ) ≠ 0 := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]; omega
    simp [hk, hnk]

end NegacyclicRing

end FheSchemes
