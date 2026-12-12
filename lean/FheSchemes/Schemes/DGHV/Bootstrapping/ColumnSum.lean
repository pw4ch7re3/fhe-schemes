/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Bootstrapping.Squash
import FheSchemes.Common.HammingWeightBits
import FheSchemes.Lattice.Decomp.Correctness

/-!
# Summing the sparse `a_i` by column Hamming weights ([DGHV10, §6.2, proof of Thm 6.2])

"Denote the bit representation of each number `a_i` by `a_{i,0} • a_{i,−1} … a_{i,−n}` ...
The heart of this procedure is a subroutine for computing integers `W_{−j}`, where `W_{−j}`
is the Hamming weight of the column of bits `(a_{1,−j}, …, a_{Θ,−j})` ... the sum of the
`a_i`'s can be obtained by `Σ_i a_i = Σ_j 2^{−j} W_{−j}`." By Lemma 6.3 every bit of `W_{−j}`
is `e_{2^k}` of the column, a polynomial of degree `2^k` in the column bits.

Numbers with `n` bits after the binary point in `[0, 2)` are `Z / 2^n` with `Z < 2^{n+1}`; bit
`j` of `Z` (`j = 0, …, n`) is the paper's `a_{i, j−n}`. Here `a_i = s_i·z_i`, so the
nonzero rows are those `i ∈ S`.

The rest of Theorem 6.2 (three-for-two adders, the degree bound `64θ log²θ`, and
`D_E ⊆ C(P_E)`) is not formalized yet.
-/

namespace FheSchemes.DGHV.Squash

open Finset

variable {Θ : ℕ}

/-- The column weight `W_j = #{i ∈ S : bit_j(Z_i) = 1}`. -/
def colWeight (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (j : ℕ) : ℕ :=
  #{i ∈ S | Decomp.digitNat 2 (Z i) j = 1}

/-- **Column sum** ([DGHV10, §6.2]): `Σ_{i∈S} Z_i/2^n = Σ_{j ≤ n} 2^{j−n}·W_j`. -/
theorem sum_eq_sum_colWeight (n : ℕ) (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ)
    (hZ : ∀ i, Z i < 2 ^ (n + 1)) :
    ∑ i ∈ S, (Z i : ℚ) / 2 ^ n = ∑ j : Fin (n + 1), (colWeight S Z j : ℚ) * 2 ^ (j : ℕ) / 2 ^ n := by
  rw [← sum_div, ← sum_div]
  congr 1
  have h1 : ∀ i, (Z i : ℚ) = ∑ j : Fin (n + 1), (Decomp.digitNat 2 (Z i) j : ℚ) * 2 ^ (j : ℕ) :=
    fun i => by
      have := Decomp.sum_digitNat_mul_pow 2 (Z i) (n + 1)
      rw [Nat.mod_eq_of_lt (hZ i)] at this
      exact_mod_cast this.symm
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, colWeight, card_filter, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hlt := Decomp.digitNat_lt (B := 2) two_pos (Z i) j
  split_ifs with h
  · simp [h]
  · simp [show Decomp.digitNat 2 (Z i) j = 0 by omega]

/-- **Lemma 6.3 applied to a column** ([DGHV10, §6.2]): bit `k` of the column weight `W_j`
is `e_{2^k}` of the column bits `(s_i · bit_j(Z_i))_i`, evaluated mod 2. -/
theorem colWeight_bit (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (j k : ℕ) :
    ((colWeight S Z j / 2 ^ k % 2 : ℕ) : ZMod 2) =
      MvPolynomial.eval
        (fun i => if i ∈ {i ∈ S | Decomp.digitNat 2 (Z i) j = 1} then (1 : ZMod 2) else 0)
        (MvPolynomial.esymm (Fin Θ) (ZMod 2) (2 ^ k)) :=
  HammingWeight.hammingBit_eq_eval_esymm _ k

end FheSchemes.DGHV.Squash
