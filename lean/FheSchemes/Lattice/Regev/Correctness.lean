/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Regev.Algorithms

/-!
# Correctness of Regev's cryptosystem ([Reg05, Lemma 5.1], deterministic form)

[Reg05, Lemma 5.1] bounds the decryption error probability by `δ` assuming that a sum of
`k ≤ m` errors satisfies `|e| < ⌊p/2⌋/2` with probability `> 1 - δ`. Its proof shows that
decryption is correct *whenever* the accumulated error `E = Σ_{i∈S} e_i` satisfies that
bound. We prove this deterministic statement:

* `decrypt_encrypt` : if `2·|Σ_{i∈S} e_i| < ⌊p/2⌋` then `decrypt s (encrypt pk bit S) = bit`.

The probabilistic statement is `Regev.prob_decrypt_ne_le` in `Lattice/Regev/DecryptionFailure`.
-/

namespace FheSchemes.Regev

open LWE

variable {n m q : ℕ}

/-- The phase of an encryption is `bit·⌊p/2⌋ + Σ_{i∈S} e_i`. -/
lemma phase_encrypt (s : Secret n q) (a : Fin m → Fin n → ZMod q) (e : Fin m → ℤ) (bit : Bool)
    (S : Finset (Fin m)) :
    phase s (encrypt (publicKeyGen s a e) bit S)
      = (if bit then ((q / 2 : ℕ) : ZMod q) else 0) + ((∑ i ∈ S, e i : ℤ) : ZMod q) := by
  simp only [phase, encrypt, publicKeyGen, sum_dotProduct, Finset.sum_add_distrib]
  push_cast
  ring

lemma dist0_neg (x : ZMod q) : dist0 (-x) = dist0 x := ZMod.natAbs_valMinAbs_neg x

lemma dist0_add_le (x y : ZMod q) : dist0 (x + y) ≤ dist0 x + dist0 y := by
  unfold dist0 centered
  exact (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

lemma dist0_half [NeZero q] : dist0 ((q / 2 : ℕ) : ZMod q) = q / 2 := by
  unfold dist0 centered
  rw [ZMod.valMinAbs_natCast_of_le_half le_rfl]
  rfl

/-- **Theorem** (correctness of decryption, [Reg05, Lemma 5.1, proof]). -/
theorem decrypt_encrypt [NeZero q] (s : Secret n q) (a : Fin m → Fin n → ZMod q)
    (e : Fin m → ℤ) (bit : Bool) (S : Finset (Fin m))
    (hE : 2 * |∑ i ∈ S, e i| < ((q / 2 : ℕ) : ℤ)) :
    decrypt s (encrypt (publicKeyGen s a e) bit S) = bit := by
  unfold decrypt
  rw [phase_encrypt]
  generalize (∑ i ∈ S, e i) = E at hE ⊢
  have hEq : 2 * |E| < q := lt_of_lt_of_le hE (by exact_mod_cast Nat.div_le_self q 2)
  have hdE : dist0 (E : ZMod q) = E.natAbs := by
    unfold dist0; rw [centered_intCast_of_small hEq]
  have hE' : 2 * E.natAbs < q / 2 := by
    have : ((2 * E.natAbs : ℕ) : ℤ) < ((q / 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natCast_natAbs]; exact_mod_cast hE
    exact_mod_cast this
  have hh := dist0_half (q := q)
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ite_false, zero_add]
    rw [ite_eq_left_iff]
    intro hlt; exfalso
    -- `h = E + (-(E - h))`, so `|h| ≤ |E| + |E - h|`
    have := dist0_add_le (E : ZMod q) (-((E : ZMod q) - ((q / 2 : ℕ) : ZMod q)))
    rw [show (E : ZMod q) + -((E : ZMod q) - ((q / 2 : ℕ) : ZMod q)) = ((q / 2 : ℕ) : ZMod q)
      by ring, dist0_neg] at this
    omega
  | true =>
    simp only [ite_true, add_sub_cancel_left]
    rw [ite_eq_right_iff]
    intro hlt; exfalso
    -- `h = (h + E) + (-E)`, so `|h| ≤ |h + E| + |E|`
    have := dist0_add_le (((q / 2 : ℕ) : ZMod q) + (E : ZMod q)) (-(E : ZMod q))
    rw [add_neg_cancel_right, dist0_neg] at this
    omega

end FheSchemes.Regev
