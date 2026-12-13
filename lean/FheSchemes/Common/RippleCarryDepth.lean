/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.ArithCircuit

/-!
# Multiplicative depth of the ripple-carry adder ([CNT12, §8.2, Lemma 7])

[CNT12, Lemma 7]: "Let `a = [a_0, …, a_n]` and `b = [b_0, …, b_n]` be two integers of size
`n+1` bits, where every bit `a_i` and `b_i` has multiplicative depth at most `i`. Then every bit
`c_i` of the sum `c = (a+b) mod 2^{n+1} = [c_0, …, c_n]` has multiplicative depth at most `i`."

Proof in the paper: `c_i = a_i ⊕ b_i ⊕ δ_i`, `δ_0 = 0`,
`δ_i = a_{i−1} b_{i−1} + a_{i−1} δ_{i−1} + b_{i−1} δ_{i−1}`.

* Bits are circuits `ACirc t` evaluated in `ZMod 2` (`bit`), `⊕` is `add`, `·` is `mul`;
  `mulDepth` counts multiplications along the deepest path.
* `carryC A B k` is `δ_{k+1}` and `sumC A B i` is `c_i` (the paper's formulas; `δ_0 = 0` is
  inlined since `ACirc` has no constant gate).
* `mulDepth_sumC` is Lemma 7; `addBits_val` says the `c_i` are the bits of
  `(a + b) mod 2^{n+1}`.
* `sumMany` is the "simple loop" that adds `Θ` numbers; `mulDepth_sumMany`: every output bit
  `i` still has depth `≤ i` ([CNT12, §8.2]: "the sum of the `Θ` numbers `s_i·z_i` in equation
  (8) can be computed with a circuit of multiplicative depth `n`").
-/

namespace FheSchemes

namespace ACirc

variable {t : ℕ}

/-- Multiplicative depth of a circuit (inputs have depth `0`). -/
def mulDepth : ACirc t → ℕ
  | input _ => 0
  | add a b => max a.mulDepth b.mulDepth
  | mul a b => max a.mulDepth b.mulDepth + 1

/-- The bit a circuit computes on Boolean inputs `x`, i.e. evaluation in `ZMod 2`. -/
def bit (x : Fin t → ZMod 2) : ACirc t → ZMod 2
  | input i => x i
  | add a b => a.bit x + b.bit x
  | mul a b => a.bit x * b.bit x

end ACirc

namespace RippleCarry

open ACirc

variable {t : ℕ}

/-- `δ_{k+1}` ([CNT12, Lemma 7]): `δ_1 = a_0 b_0`,
`δ_{k+2} = a_{k+1} b_{k+1} + a_{k+1} δ_{k+1} + b_{k+1} δ_{k+1}`. -/
def carryC (A B : ℕ → ACirc t) : ℕ → ACirc t
  | 0 => mul (A 0) (B 0)
  | k + 1 => add (add (mul (A (k + 1)) (B (k + 1))) (mul (A (k + 1)) (carryC A B k)))
      (mul (B (k + 1)) (carryC A B k))

/-- `c_i = a_i ⊕ b_i ⊕ δ_i` (with `δ_0 = 0`). -/
def sumC (A B : ℕ → ACirc t) : ℕ → ACirc t
  | 0 => add (A 0) (B 0)
  | k + 1 => add (add (A (k + 1)) (B (k + 1))) (carryC A B k)

lemma mulDepth_carryC {A B : ℕ → ACirc t} (hA : ∀ i, (A i).mulDepth ≤ i)
    (hB : ∀ i, (B i).mulDepth ≤ i) : ∀ k, (carryC A B k).mulDepth ≤ k + 1
  | 0 => by
    have := hA 0; have := hB 0
    simp only [carryC, mulDepth]; omega
  | k + 1 => by
    have := hA (k + 1); have := hB (k + 1); have := mulDepth_carryC hA hB k
    simp only [carryC, mulDepth]; omega

/-- **Lemma 7** ([CNT12, §8.2]): if `a_i, b_i` have multiplicative depth `≤ i`, so does `c_i`. -/
theorem mulDepth_sumC {A B : ℕ → ACirc t} (hA : ∀ i, (A i).mulDepth ≤ i)
    (hB : ∀ i, (B i).mulDepth ≤ i) : ∀ i, (sumC A B i).mulDepth ≤ i
  | 0 => by
    have := hA 0; have := hB 0
    simp only [sumC, mulDepth]; omega
  | k + 1 => by
    have := hA (k + 1); have := hB (k + 1); have := mulDepth_carryC hA hB k
    simp only [sumC, mulDepth]; omega

/-! ### The `c_i` are the bits of `(a + b) mod 2^{n+1}` -/

/-- The number `Σ_{i<k} bit_i · 2^i`. -/
def num (x : Fin t → ZMod 2) (A : ℕ → ACirc t) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, ((A i).bit x).val * 2 ^ i

lemma full_adder (a b d : ZMod 2) :
    a.val + b.val + d.val = (a + b + d).val + 2 * (a * b + a * d + b * d).val := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> rfl

lemma full_adder0 (a b : ZMod 2) : a.val + b.val = (a + b).val + 2 * (a * b).val := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Ripple-carry invariant: `Σ_{i<k+1} c_i 2^i + δ_{k+1} 2^{k+1} = a mod 2^{k+1} + b mod 2^{k+1}`. -/
lemma num_sumC_add_carry (x : Fin t → ZMod 2) (A B : ℕ → ACirc t) : ∀ k,
    num x (sumC A B) (k + 1) + ((carryC A B k).bit x).val * 2 ^ (k + 1) =
      num x A (k + 1) + num x B (k + 1)
  | 0 => by
    simp only [num, Finset.sum_range_one, sumC, carryC, bit, pow_zero, mul_one, zero_add,
      pow_one]
    rw [full_adder0]; ring
  | k + 1 => by
    have ih := num_sumC_add_carry x A B k
    have sA : ∀ C : ℕ → ACirc t, num x C (k + 1 + 1) =
        num x C (k + 1) + ((C (k + 1)).bit x).val * 2 ^ (k + 1) :=
      fun C => Finset.sum_range_succ _ _
    have hs : (sumC A B (k + 1)).bit x =
        (A (k + 1)).bit x + (B (k + 1)).bit x + (carryC A B k).bit x := rfl
    have hc : (carryC A B (k + 1)).bit x = (A (k + 1)).bit x * (B (k + 1)).bit x +
        (A (k + 1)).bit x * (carryC A B k).bit x + (B (k + 1)).bit x * (carryC A B k).bit x := rfl
    have hfa := congrArg (· * 2 ^ (k + 1))
      (full_adder ((A (k + 1)).bit x) ((B (k + 1)).bit x) ((carryC A B k).bit x))
    rw [sA, sA, sA, hs, hc, pow_succ 2 (k + 1)]
    nlinarith [hfa, ih]

lemma num_lt (x : Fin t → ZMod 2) (A : ℕ → ACirc t) : ∀ k, num x A k < 2 ^ k
  | 0 => by simp [num]
  | k + 1 => by
    have ih := num_lt x A k
    have hv : ((A k).bit x).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt _)
    rw [num, Finset.sum_range_succ, ← num, pow_succ]
    nlinarith

/-- The `c_i`, `i ≤ n`, are the bits of `c = (a + b) mod 2^{n+1}` ([CNT12, Lemma 7]). -/
theorem addBits_val (x : Fin t → ZMod 2) (A B : ℕ → ACirc t) (n : ℕ) :
    num x (sumC A B) (n + 1) = (num x A (n + 1) + num x B (n + 1)) % 2 ^ (n + 1) := by
  rw [← num_sumC_add_carry x A B n, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (num_lt x _ _)]

/-! ### The loop adding `Θ` numbers -/

/-- The loop `acc ← acc + X_j` over `Θ` numbers `X 0, …, X (Θ−1)` (bit circuits indexed by
position), starting from `acc = X 0`. -/
def sumMany (X : ℕ → ℕ → ACirc t) : ℕ → ℕ → ACirc t
  | 0 => X 0
  | j + 1 => sumC (sumMany X j) (X (j + 1))

/-- [CNT12, §8.2]: if every input bit `i` has depth `≤ i`, every bit `i` of the running sum
has depth `≤ i`; so the `n+1` bits have depth `≤ n`. -/
theorem mulDepth_sumMany {X : ℕ → ℕ → ACirc t} (hX : ∀ j i, (X j i).mulDepth ≤ i) :
    ∀ j i, (sumMany X j i).mulDepth ≤ i
  | 0 => hX 0
  | j + 1 => mulDepth_sumC (mulDepth_sumMany hX j) (hX (j + 1))

/-- The loop computes `(Σ_j X_j) mod 2^{n+1}`. -/
theorem sumMany_val (x : Fin t → ZMod 2) (X : ℕ → ℕ → ACirc t) (n : ℕ) : ∀ J,
    num x (sumMany X J) (n + 1) =
      (∑ j ∈ Finset.range (J + 1), num x (X j) (n + 1)) % 2 ^ (n + 1)
  | 0 => by
    simp only [sumMany, zero_add, Finset.sum_range_one]
    exact (Nat.mod_eq_of_lt (num_lt x _ _)).symm
  | J + 1 => by
    rw [sumMany, addBits_val, sumMany_val x X n J, Finset.sum_range_succ _ (J + 1), Nat.mod_add_mod]

/-! ### Rounding: the parity of `⌊X/2^n⌉` -/

/-- With `n + 1` fractional bits, the parity of `⌊X / 2^{n+1}⌉ = ⌊(X + 2^n) / 2^{n+1}⌋` is
`bit_{n+1}(X) ⊕ bit_n(X)`: the only carry into position `n+1` comes from bit `n`. -/
theorem round_parity (X n : ℕ) :
    (X + 2 ^ n) / 2 ^ (n + 1) % 2 = (X / 2 ^ (n + 1) + X / 2 ^ n) % 2 := by
  have h2 : 0 < 2 ^ n := by positivity
  -- write X = 2^n * (2 u + v) + w, w < 2^n, v < 2
  obtain ⟨w, hw, u, v, hv, rfl⟩ : ∃ w < 2 ^ n, ∃ u v, v < 2 ∧ X = 2 ^ n * (2 * u + v) + w :=
    ⟨X % 2 ^ n, Nat.mod_lt _ h2, X / 2 ^ n / 2, X / 2 ^ n % 2, Nat.mod_lt _ (by norm_num), by
      rw [Nat.div_add_mod (X / 2 ^ n) 2, Nat.div_add_mod]⟩
  have e1 : (2 ^ n * (2 * u + v) + w) / 2 ^ n = 2 * u + v := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hw, zero_add]
  have e2 : (2 ^ n * (2 * u + v) + w) / 2 ^ (n + 1) = u + v / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, e1]; omega
  have e3 : (2 ^ n * (2 * u + v) + w + 2 ^ n) / 2 ^ (n + 1) = u + (v + 1) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul,
      show 2 ^ n * (2 * u + v) + w + 2 ^ n = w + (2 * u + v + 1) * 2 ^ n by ring,
      Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hw, zero_add]
    omega
  rw [e1, e2, e3]
  interval_cases v <;> omega

end RippleCarry

end FheSchemes
