/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Bootstrapping.Squash
import FheSchemes.Common.RippleCarryDepth

/-!
# The decryption circuit of leveled DGHV has multiplicative depth `n` ([CNT12, §8.2])

[CNT12, §8.2]: the squashed decryption is `m ← [c − ⌊Σ_{i=1}^Θ s_i·z_i⌉]_2` (Eq. 8), where the
`z_i` keep `n` bits of precision after the binary point. "Using a simple loop the sum of the
`Θ` numbers `s_i·z_i` in equation (8) can be computed with a circuit of multiplicative depth
`n`" (Lemma 7, `Common/RippleCarryDepth`).

Model: `z_i = Z_i / 2^n` with `Z_i ∈ ℕ`. The circuit inputs are the bits `s_i·bit_k(Z_i)`
(`wires`: an encryption of `s_i` or of `0`, as `z_i` is public; no homomorphic product). The
loop `sumMany` adds the numbers modulo `2^{n+1}`, which keeps the integer part's parity; the
output bit is `c ⊕ T_n ⊕ T_{n−1}` (`round_parity`: rounding adds a carry from bit `n−1`).

* `decBit_eq_squashDec`: the circuit computes `squashDec S z c` (= Eq. 8).
* `mulDepth_decBits`: every circuit used has multiplicative depth `≤ n`.
-/

namespace FheSchemes.DGHV.DecDepth

open FheSchemes.RippleCarry FheSchemes.ACirc Finset

/-! ### Bits of `num` -/

lemma num_add_shift {t : ℕ} (x : Fin t → ZMod 2) (C : ℕ → ACirc t) (i : ℕ) : ∀ m, ∃ R,
    num x C (i + 1 + m) = num x C i + 2 ^ i * ((C i).bit x).val + 2 ^ (i + 1) * R
  | 0 => ⟨0, by rw [add_zero, num, sum_range_succ, ← num]; ring⟩
  | m + 1 => by
    obtain ⟨R, hR⟩ := num_add_shift x C i m
    refine ⟨R + ((C (i + 1 + m)).bit x).val * 2 ^ m, ?_⟩
    rw [← add_assoc, num, sum_range_succ, ← num, hR, pow_add]; ring

/-- Bit `i ≤ n` of `num x C (n+1)` is the value of the circuit `C i`. -/
lemma num_div_pow_mod {t : ℕ} (x : Fin t → ZMod 2) (C : ℕ → ACirc t) {i n : ℕ} (hi : i ≤ n) :
    num x C (n + 1) / 2 ^ i % 2 = ((C i).bit x).val := by
  obtain ⟨R, hR⟩ := num_add_shift x C i (n - i)
  rw [show i + 1 + (n - i) = n + 1 by omega] at hR
  have h2 : 0 < 2 ^ i := by positivity
  have hb : ((C i).bit x).val < 2 := ZMod.val_lt _
  rw [hR, show num x C i + 2 ^ i * ((C i).bit x).val + 2 ^ (i + 1) * R =
      num x C i + (((C i).bit x).val + 2 * R) * 2 ^ i by ring,
    Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt (num_lt x C i), zero_add]
  omega

/-! ### The circuit of Eq. (8) -/

variable {Θ' : ℕ}

/-- Input wires `(j, k)`: the bit `s_j·bit_k(Z_j)`. -/
def wires (S : Finset (Fin (Θ' + 1))) (Z : Fin (Θ' + 1) → ℕ) (n : ℕ) :
    Fin (Θ' + 1) × Fin (n + 1) → ZMod 2 := fun w =>
  (if w.1 ∈ S then 1 else 0) * ((Z w.1 / 2 ^ (w.2 : ℕ) % 2 : ℕ) : ZMod 2)

/-- The numbers `s_j·z_j`, bit by bit (bits above `n` are never read). -/
def Xc (n : ℕ) : ℕ → ℕ → ACirc ((Θ' + 1) * (n + 1)) := fun j k =>
  input (finProdFinEquiv (Fin.ofNat (Θ' + 1) j, Fin.ofNat (n + 1) k))

/-- The bit circuits of `(Σ_j s_j·Z_j) mod 2^{n+1}`. -/
def decBits (n : ℕ) : ℕ → ACirc ((Θ' + 1) * (n + 1)) := sumMany (Xc (Θ' := Θ') n) Θ'

/-- [CNT12, §8.2]: every bit circuit has multiplicative depth `≤ i ≤ n`. -/
theorem mulDepth_decBits (n i : ℕ) : (decBits (Θ' := Θ') n i).mulDepth ≤ i :=
  mulDepth_sumMany (fun _ _ => Nat.zero_le _) Θ' i

/-- The wire assignment, indexed as the circuit reads it. -/
def xIn (S : Finset (Fin (Θ' + 1))) (Z : Fin (Θ' + 1) → ℕ) (n : ℕ) :
    Fin ((Θ' + 1) * (n + 1)) → ZMod 2 := fun w => wires S Z n (finProdFinEquiv.symm w)

/-- The output bit `m = c ⊕ T_{n} ⊕ T_{n−1}` (here with `n + 1` fractional bits). -/
def decBit (S : Finset (Fin (Θ' + 1))) (Z : Fin (Θ' + 1) → ℕ) (m : ℕ) (c : ℤ) : ZMod 2 :=
  (c : ZMod 2) + (decBits (m + 1) (m + 1)).bit (xIn S Z (m + 1)) +
    (decBits (m + 1) m).bit (xIn S Z (m + 1))

lemma sum_digits (z : ℕ) : ∀ n, ∑ k ∈ range (n + 1), z / 2 ^ k % 2 * 2 ^ k = z % 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_digits z n, pow_succ 2 (n + 1), Nat.mod_mul, add_comm]
    ring_nf

lemma num_Xc (S : Finset (Fin (Θ' + 1))) (Z : Fin (Θ' + 1) → ℕ) (n j : ℕ) (hj : j < Θ' + 1) :
    num (xIn S Z n) (Xc n j) (n + 1) =
      (if (⟨j, hj⟩ : Fin (Θ' + 1)) ∈ S then Z ⟨j, hj⟩ % 2 ^ (n + 1) else 0) := by
  have hbits : ∀ k ∈ range (n + 1), ((Xc (Θ' := Θ') n j k).bit (xIn S Z n)).val * 2 ^ k =
      (if (⟨j, hj⟩ : Fin (Θ' + 1)) ∈ S then (Z ⟨j, hj⟩ / 2 ^ k % 2) * 2 ^ k else 0) := by
    intro k hk
    rw [mem_range] at hk
    have hcast : Fin.ofNat (Θ' + 1) j = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    have hk' : (Fin.ofNat (n + 1) k : ℕ) = k := Nat.mod_eq_of_lt hk
    simp only [Xc, bit, xIn, Equiv.symm_apply_apply, wires, hcast, hk']
    split_ifs
    · rw [one_mul, ZMod.val_natCast, Nat.mod_mod]
    · simp
  rw [num, sum_congr rfl hbits]
  split_ifs
  · exact sum_digits _ n
  · simp

/-- [CNT12, §8.2] Eq. (8): the circuit computes the squashed decryption
`[c − ⌊Σ_{i∈S} z_i⌉]_2` for `z_i = Z_i / 2^{m+1}`. -/
theorem decBit_eq_squashDec (S : Finset (Fin (Θ' + 1))) (Z : Fin (Θ' + 1) → ℕ) (m : ℕ)
    (c : ℤ) :
    decBit S Z m c = Squash.squashDec S (fun i => (Z i : ℚ) / 2 ^ (m + 1)) c := by
  set n := m + 1
  set x := xIn S Z n
  -- the loop's value
  have hsum : num x (decBits n) (n + 1) = (∑ i ∈ S, Z i) % 2 ^ (n + 1) := by
    rw [decBits, sumMany_val]
    rw [← Fin.sum_univ_eq_sum_range (fun j => num x (Xc n j) (n + 1))]
    rw [Finset.sum_congr rfl fun (j : Fin (Θ' + 1)) _ => num_Xc S Z n j j.2]
    simp only [Fin.eta]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.sum_nat_mod _ _ _).symm
  set T := ∑ i ∈ S, Z i
  -- the rounding
  have hround : round (∑ i ∈ S, (Z i : ℚ) / 2 ^ n) = ((T + 2 ^ m) / 2 ^ n : ℕ) := by
    rw [round_eq, ← Finset.sum_div]
    have : (∑ i ∈ S, (Z i : ℚ)) / 2 ^ n + 1 / 2 = (((T + 2 ^ m : ℕ) : ℚ)) / ((2 ^ n : ℕ) : ℚ) := by
      push_cast
      simp only [T, n]; push_cast
      field_simp; ring
    rw [this, Int.floor_div_natCast, Int.floor_natCast]
    push_cast; rfl
  have hpar := round_parity T m
  have hb1 := num_div_pow_mod x (decBits n) (le_refl n)
  have hb0 := num_div_pow_mod x (decBits n) (show m ≤ n by omega)
  rw [hsum] at hb1 hb0
  have e1 : T % 2 ^ (n + 1) / 2 ^ n % 2 = T / 2 ^ n % 2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have e0 : T % 2 ^ (n + 1) / 2 ^ m % 2 = T / 2 ^ m % 2 := by
    rw [show n + 1 = m + 2 by omega, pow_add, Nat.mod_mul_right_div_self,
      show (2 : ℕ) ^ 2 = 2 * 2 by norm_num, Nat.mod_mul_right_mod]
  rw [e1] at hb1; rw [e0] at hb0
  rw [Squash.squashDec, hround, decBit]
  -- compare in ZMod 2 through values
  have key : (((T + 2 ^ m) / 2 ^ n : ℕ) : ZMod 2) =
      (decBits n n).bit x + (decBits n m).bit x := by
    rw [← ZMod.natCast_zmod_val ((decBits n n).bit x),
      ← ZMod.natCast_zmod_val ((decBits n m).bit x), ← hb1, ← hb0, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', hpar]
    exact Nat.add_mod _ _ _
  rw [Int.cast_sub, Int.cast_natCast, key]
  have hneg : ∀ y : ZMod 2, -y = y := by decide
  rw [sub_eq_add_neg, neg_add, hneg, hneg]
  ring

/-- The expanded ciphertext of [DGHV10, §6.1] has this form: `z_i = Z_i / 2^n` with `Z_i ∈ ℕ`. -/
lemma expand_eq_natCast_div (n κ : ℕ) (u : Fin (Θ' + 1) → ℤ) (c : ℤ) (i : Fin (Θ' + 1)) :
    Squash.expand n κ u c i = ((round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ n)).toNat : ℚ)
      / 2 ^ n := by
  have h0 : 0 ≤ Squash.frac2 ((c : ℚ) * Squash.hint κ u i) := by
    rw [Squash.frac2]
    have := Int.floor_le ((c : ℚ) * Squash.hint κ u i / 2)
    linarith
  have hr : 0 ≤ round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ n) := by
    rw [round_eq]; exact Int.floor_nonneg.2 (by positivity)
  rw [Squash.expand, Squash.roundBits]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hr).symm

/-- [CNT12, §8.2] for the actual expanded ciphertext: with `n = m + 1` bits of precision, the
depth-`≤ n` circuit computes the squashed decryption of [DGHV10, §6.1]. -/
theorem decBit_expand (S : Finset (Fin (Θ' + 1))) (m κ : ℕ) (u : Fin (Θ' + 1) → ℤ) (c : ℤ) :
    decBit S (fun i => (round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ (m + 1))).toNat)
      m c = Squash.squashDec S (Squash.expand (m + 1) κ u c) c := by
  rw [decBit_eq_squashDec]
  congr 1
  funext i
  rw [expand_eq_natCast_div]

end FheSchemes.DGHV.DecDepth
