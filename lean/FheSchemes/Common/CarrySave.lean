/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# The three-for-two trick ([DGHV10, §6.2, proof of Theorem 6.2])

"A well-known technique uses the three-for-two trick (see [13]), whereby a constant-depth
circuit is used to transform three numbers of arbitrary bit-length into two numbers that are
at most 1 bit longer, such that the sum of the two output numbers is the same as the sum of
the three input numbers. (The output bits of the constant-depth circuit are linear or
quadratic expressions with 3 monomials in the input bits.)"

* `csSum`, `csCarry`: the output bits `s_i = a_i ⊕ b_i ⊕ c_i` (linear) and
  `t_{i+1} = a_i b_i ⊕ b_i c_i ⊕ c_i a_i` (quadratic, 3 monomials), on bit vectors given as
  `ℕ → ZMod 2` (bit `i` has weight `2^i`).
* `val_add_val_add_val`: `val a + val b + val c = val s + val t` on the first `L` bits (`t` has
  `L + 1` bits).
* `totalDegree_csSum_le`, `totalDegree_csCarry_le`: as polynomials, the sum bits keep the
  degree bound `d` and the carry bits have degree `≤ 2d`.

The remaining steps of Theorem 6.2 (the reduction tree with `⌈log_{3/2} k⌉ + 2` levels, the
final degree-4 rounding polynomial, and `D_E ⊆ C(P_E)` for the squashed DGHV decryption) are
not formalized yet.
-/

namespace FheSchemes.CarrySave

open Finset

/-- The integer value of a `0/1` bit vector, first `L` bits. -/
def val (L : ℕ) (a : ℕ → ZMod 2) : ℕ := ∑ i ∈ range L, (a i).val * 2 ^ i

/-- Sum bits `s_i = a_i + b_i + c_i (mod 2)`. -/
def csSum {R : Type*} [CommRing R] (a b c : ℕ → R) : ℕ → R := fun i => a i + b i + c i

/-- Carry bits `t_0 = 0`, `t_{i+1} = a_i b_i + b_i c_i + c_i a_i (mod 2)`. -/
def csCarry {R : Type*} [CommRing R] (a b c : ℕ → R) : ℕ → R
  | 0 => 0
  | i + 1 => a i * b i + b i * c i + c i * a i

/-- The full adder on one column: `a + b + c = (a ⊕ b ⊕ c) + 2·maj(a, b, c)`. -/
lemma fullAdder (x y z : ZMod 2) :
    x.val + y.val + z.val = (x + y + z).val + 2 * (x * y + y * z + z * x).val := by
  revert x y z; decide

/-- **Three-for-two** ([DGHV10, §6.2]): `a + b + c = s + t`, where `s` has `L` bits and the
carry `t` has `L + 1` bits. -/
theorem val_add_val_add_val (L : ℕ) (a b c : ℕ → ZMod 2) :
    val L a + val L b + val L c = val L (csSum a b c) + val (L + 1) (csCarry a b c) := by
  induction L with
  | zero => simp [val, csCarry]
  | succ L ih =>
    have h := fullAdder (a L) (b L) (c L)
    simp only [val] at ih ⊢
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ (fun i => (csCarry a b c i).val * 2 ^ i) (L + 1)]
    simp only [csSum, csCarry] at ih ⊢
    have e : ((a L).val + (b L).val + (c L).val) * 2 ^ L =
        (a L + b L + c L).val * 2 ^ L + (a L * b L + b L * c L + c L * a L).val * 2 ^ (L + 1) := by
      rw [h, pow_succ]; ring
    nlinarith [e, ih]

/-- The sum bits keep the degree bound. -/
theorem totalDegree_csSum_le {σ R : Type*} [CommRing R] {a b c : ℕ → MvPolynomial σ R} {d : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    (hc : ∀ i, (c i).totalDegree ≤ d) (i : ℕ) : (csSum a b c i).totalDegree ≤ d := by
  simp only [csSum]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hc i))
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ha i) (hb i))

/-- The carry bits at most double the degree. -/
theorem totalDegree_csCarry_le {σ R : Type*} [CommRing R] {a b c : ℕ → MvPolynomial σ R} {d : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    (hc : ∀ i, (c i).totalDegree ≤ d) (i : ℕ) : (csCarry a b c i).totalDegree ≤ 2 * d := by
  cases i with
  | zero => simp [csCarry]
  | succ i =>
    simp only [csCarry]
    have hm : ∀ x y : MvPolynomial σ R, x.totalDegree ≤ d → y.totalDegree ≤ d →
        (x * y).totalDegree ≤ 2 * d := fun x y hx hy =>
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hm _ _ (hc i) (ha i)))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hm _ _ (ha i) (hb i)) (hm _ _ (hb i) (hc i)))

end FheSchemes.CarrySave
