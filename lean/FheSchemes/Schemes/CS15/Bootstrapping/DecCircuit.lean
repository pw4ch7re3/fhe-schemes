/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CarryLookahead

/-!
# The decryption circuit of [CS15, §4.3]

"Write `z = Σ_{i=0}^{γ+η} z_{−i} 2^{−i}` ... Since the `η` most significant bits of `z` are
zero, the most expensive step in decryption consists in adding up to `γ` integers of
bit-lengths `≤ 2γ`. This can be implemented with a binary circuit of `O(log γ)` depth."

With `z = Z/2^F` (`F` fractional bits, `Z` an `nZ`-bit integer) and `|c|` an `nC`-bit integer,
`⌊|c| z⌉ = ⌊(|c|·Z)/2^F⌉ = ⌊(|c|·Z + 2^{F−1})/2^F⌋`. The circuit (`decC`):
1. the `nC` partial products `c_j · Z · 2^j` (one AND gate per bit, `pp`);
2. the three-for-two tree reduces them to two numbers (`BCirc.bout0`, `BCirc.bout1`);
3. the carry-lookahead rounding takes `⌊(s₁ + s₂)/2^F⌉ mod 2` exactly (`BCirc.rndCirc`).

* `run_decC`: the circuit computes `⌊(C·Z + 2^{F−1})/2^F⌋ mod 2`, `C`, `Z` the integers spelled
  by its input bits (no promise);
* `depth_decC_le`: depth `≤ 3·lv nC + 2k + 5` when `F − 1 ≤ 2^k`, i.e. `O(log nC + log F)`.
-/

namespace FheSchemes.CS15

open BCirc CarrySave Finset

/-- Extend a finite bit vector by zeros. -/
def extBits {n : ℕ} (v : Fin n → ZMod 2) : ℕ → ZMod 2 := fun i => if h : i < n then v ⟨i, h⟩ else 0

/-- The integer spelled by a finite bit vector (bit `i` has weight `2^i`). -/
def bitsVal {n : ℕ} (v : Fin n → ZMod 2) : ℕ := val n (extBits v)

/-- The `n` low bits of a natural number. -/
def natBits (n N : ℕ) : Fin n → ZMod 2 := fun i => ((N / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)

lemma val_mod_two_cast (k : ℕ) : (((k % 2 : ℕ) : ZMod 2)).val = k % 2 := by
  rw [ZMod.val_natCast]; exact Nat.mod_mod _ _

/-- The bits of `N` spell `N mod 2^n`. -/
theorem bitsVal_natBits (n N : ℕ) : bitsVal (natBits n N) = N % 2 ^ n := by
  induction n with
  | zero => simp [bitsVal, CarrySave.val, Nat.mod_one]
  | succ n ih =>
    have e : ∀ i < n, extBits (natBits (n + 1) N) i = extBits (natBits n N) i := fun i hi => by
      simp [extBits, hi, show i < n + 1 by omega, natBits]
    have hv : val n (extBits (natBits (n + 1) N)) = val n (extBits (natBits n N)) := by
      simp only [CarrySave.val]; exact sum_congr rfl fun i hi => by rw [e i (mem_range.1 hi)]
    rw [bitsVal, val_succ, hv, ← bitsVal, ih, Nat.mod_pow_succ]
    simp only [extBits, dite_true, natBits, show n < n + 1 by omega]
    rw [val_mod_two_cast]; ring

/-- **Algorithm** (partial product `j`): bit `i` is `c_j · Z_{i − j}` (`0` outside). -/
def pp {s nZ nC : ℕ} (zIn : Fin nZ → Fin s) (cIn : Fin nC → Fin s) (j : Fin nC) : ℕ → BCirc s :=
  fun i => if h : (j : ℕ) ≤ i ∧ i - j < nZ then mul (inp (cIn j)) (inp (zIn ⟨i - j, h.2⟩))
    else zero

/-- **Algorithm** (the decryption circuit `⌊C·Z/2^F⌉ mod 2`, [CS15, §4.3]). -/
def decC {s nZ nC : ℕ} (F : ℕ) (zIn : Fin nZ → Fin s) (cIn : Fin nC → Fin s) : BCirc s :=
  let xs := List.ofFn (pp zIn cIn)
  rndCirc F (bout0 xs) (bout1 xs)

section
variable {s nZ nC : ℕ} (zIn : Fin nZ → Fin s) (cIn : Fin nC → Fin s) (x : Fin s → ZMod 2)

lemma runV_pp (j : Fin nC) (i : ℕ) : runV x (pp zIn cIn j) i =
    x (cIn j) * extBits (x ∘ zIn) (i - j) * (if (j : ℕ) ≤ i then 1 else 0) := by
  simp only [runV, pp, extBits, Function.comp]
  by_cases h1 : (j : ℕ) ≤ i <;> by_cases h2 : i - j < nZ <;> simp [h1, h2]

lemma vanish_pp (j : Fin nC) : Vanish (nC + nZ) (runV x (pp zIn cIn j)) := fun i hi => by
  rw [runV_pp]
  have : ¬ i - j < nZ := by have := j.2; omega
  simp [extBits, this]

lemma val_pp (j : Fin nC) : val (nC + nZ) (runV x (pp zIn cIn j)) =
    (x (cIn j)).val * 2 ^ (j : ℕ) * bitsVal (x ∘ zIn) := by
  have hv : Vanish ((j : ℕ) + nZ) (runV x (pp zIn cIn j)) := fun i hi => by
    rw [runV_pp]; have : ¬ i - j < nZ := by omega
    simp [extBits, this]
  rw [show nC + nZ = (j + nZ) + (nC - j) by have := j.2; omega, val_mono_of_vanish hv]
  simp only [CarrySave.val, sum_range_add, bitsVal]
  rw [sum_eq_zero (fun i hi => by
    rw [runV_pp]; simp [show ¬ (j : ℕ) ≤ i by have := mem_range.1 hi; omega]), zero_add,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [runV_pp]
  simp only [le_add_iff_nonneg_right, zero_le, ite_true, mul_one, Nat.add_sub_cancel_left]
  rw [ZMod.val_mul, pow_add]
  have h1 := ZMod.val_lt (x (cIn j)); have h2 := ZMod.val_lt (extBits (x ∘ zIn) i)
  rw [Nat.mod_eq_of_lt (by interval_cases (x (cIn j)).val <;> omega)]
  ring

/-- The partial products add up to `C·Z`. -/
theorem sum_val_pp : (((List.ofFn (pp zIn cIn)).map (runV x)).map (val (nC + nZ))).sum =
    bitsVal (x ∘ cIn) * bitsVal (x ∘ zIn) := by
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, val_pp]
  rw [← sum_mul]
  congr 1
  rw [bitsVal, CarrySave.val, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp [extBits]

/-- **What the decryption circuit computes**: `⌊(C·Z + 2^{F−1})/2^F⌋ mod 2`. -/
theorem run_decC {F : ℕ} (hF : 2 ≤ F) :
    (decC F zIn cIn).run x =
      (((bitsVal (x ∘ cIn) * bitsVal (x ∘ zIn) + 2 ^ (F - 1)) / 2 ^ F : ℕ) : ZMod 2) := by
  set xs := List.ofFn (pp zIn cIn)
  have hvan : ∀ a ∈ xs.map (runV x), Vanish (nC + nZ) a := by
    intro a ha
    simp only [xs, List.map_ofFn, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact vanish_pp zIn cIn x j
  obtain ⟨hs, h0, h1⟩ := sum_val_csTree (nC + nZ) (xs.map (runV x)) hvan
  rw [← runV_bout0, ← runV_bout1] at hs
  rw [← runV_bout0] at h0
  rw [← runV_bout1] at h1
  rw [decC, ← rndCirc_correct hF x _ _ h0 h1, hs, sum_val_pp]

/-- **Depth of the decryption circuit**: `≤ 3·lv nC + 2k + 5` when `F − 1 ≤ 2^k`. -/
theorem depth_decC_le {F k : ℕ} (hF : 2 ≤ F) (hk : F - 1 ≤ 2 ^ k) :
    (decC F zIn cIn).depth ≤ 3 * lv nC + 2 * k + 5 := by
  have hpp : ∀ a ∈ List.ofFn (pp zIn cIn), DepthLe 1 a := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    intro i
    simp only [pp]
    split_ifs <;> simp
  obtain ⟨h0, h1⟩ := depthLe_bout _ hpp
  rw [List.length_ofFn] at h0 h1
  have := depth_rndCirc_le hF hk h0 h1
  simp only [decC]
  omega

end

end FheSchemes.CS15
