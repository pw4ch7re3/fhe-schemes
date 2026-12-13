/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

/-!
# Power sums over the roots `ζ^{5^j}` ([GL25, Lemma 3.3])

Let `n = 2^m` and let `ζ` be a primitive `4n`-th root of unity in a field `K`, and
`ζ_j = ζ^{5^j}` for `j ∈ [0, n)`. [GL25, Lemma 3.3]:
`Σ_{j=0}^{n-1} ζ_j^k = n` if `k = 0` and `0` otherwise.

The proof in the paper: `5^j ≡ 1 (mod 4)`, `n_j = (5^j − 1)/4` runs over a complete residue
system modulo `n`, and with `ω = ζ^4`, `Σ_j ζ_j^k = ζ^k·Σ_j ω^{k·n_j} = ζ^k·Σ_{j<n} ω^{kj}`.

*Remark.* As stated ("`0` otherwise") the lemma is false for `k ∈ nℤ \ {0}`: for `k = n`,
`ζ_j^n = ζ^n` for every `j` (since `5^j ≡ 1 (mod 4)`), so the sum is `n·ζ^n ≠ 0`. The
geometric-series step needs `ω^k ≠ 1`, i.e. `n ∤ k`. We prove
`Σ_j ζ_j^k = if n ∣ k then n·ζ^k else 0` (`sum_five_pow_zpow`); the paper only uses
`k = j − k' ∈ (−n, n)` (`sum_five_pow_zpow_of_lt`), where it is the stated form.

The fact that `j ↦ 5^j mod 4n` is injective on `[0, n)` is Mathlib's
`ZMod.orderOf_five` (`5` has order `2^m` modulo `2^{m+2}`).
-/

namespace FheSchemes

open Finset

/-- `5^j = 1 + 4·n_j` with `n_j = (5^j − 1)/4`. -/
lemma five_pow_eq (j : ℕ) : 5 ^ j = 1 + 4 * ((5 ^ j - 1) / 4) := by
  have h1 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h : 4 ∣ 5 ^ j - 1 := by
    have := Nat.ModEq.pow j (show 5 ≡ 1 [MOD 4] by decide)
    rw [one_pow] at this
    exact (Nat.modEq_iff_dvd' h1).1 this.symm
  omega

/-- **Lemma** ([GL25, Lemma 3.3, proof]). `j ↦ n_j = (5^j − 1)/4 mod n` is a bijection of
`[0, n)` for `n = 2^m`. -/
lemma five_index_injective (m : ℕ) :
    Function.Injective fun j : Fin (2 ^ m) => (((5 ^ (j : ℕ) - 1) / 4 : ℕ) : ZMod (2 ^ m)) := by
  intro a b hab
  simp only at hab
  have hinj := pow_injOn_Iio_orderOf (x := (5 : ZMod (2 ^ (m + 2))))
  rw [ZMod.orderOf_five] at hinj
  have key : (5 : ZMod (2 ^ (m + 2))) ^ (a : ℕ) = 5 ^ (b : ℕ) := by
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    have ea := five_pow_eq a
    have eb := five_pow_eq b
    have : ((5 ^ (a : ℕ) : ℕ) : ZMod (2 ^ (m + 2))) = ((5 ^ (b : ℕ) : ℕ) : ZMod (2 ^ (m + 2))) := by
      rw [ZMod.natCast_eq_natCast_iff', ea, eb]
      have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      rw [h4, Nat.add_mod, Nat.add_mod 1, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hab]
    exact_mod_cast this
  exact Fin.ext (hinj a.2 b.2 key)

variable {K : Type*} [Field K]

open Classical

/-- The geometric sum `Σ_{r<n} x^r` for `x^n = 1`: `n` if `x = 1`, else `0`. -/
lemma sum_pow_of_pow_eq_one {x : K} {n : ℕ} (hx : x ^ n = 1) :
    ∑ r ∈ range n, x ^ r = if x = 1 then (n : K) else 0 := by
  split_ifs with h
  · simp [h]
  · have := mul_neg_geom_sum x n
    rw [hx, sub_self] at this
    have h' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    exact (mul_eq_zero.1 this).resolve_left h'

/-- **Theorem** ([GL25, Lemma 3.3], corrected). For `n = 2^m`, `ζ` a primitive `4n`-th root of
unity and `k ∈ ℤ`: `Σ_{j<n} (ζ^{5^j})^k = n·ζ^k` if `n ∣ k`, and `0` otherwise. -/
theorem sum_five_pow_zpow (m : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) (k : ℤ) :
    ∑ j : Fin (2 ^ m), (ζ ^ (5 ^ (j : ℕ))) ^ k
      = if ((2 ^ m : ℕ) : ℤ) ∣ k then (2 ^ m : ℕ) * ζ ^ k else 0 := by
  set n := 2 ^ m
  set ω := ζ ^ 4
  have hω : IsPrimitiveRoot ω n := hζ.pow (by positivity) rfl
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have hωn : ω ^ n = 1 := hω.pow_eq_one
  -- `ζ^{5^j} = ζ·ω^{n_j}`
  have hj : ∀ j : Fin n, (ζ ^ (5 ^ (j : ℕ))) ^ k
      = ζ ^ k * (ω ^ k) ^ (((5 ^ (j : ℕ) - 1) / 4) % n) := by
    intro j
    set r := (5 ^ (j : ℕ) - 1) / 4
    have hmod : ω ^ r = ω ^ (r % n) := by
      conv_lhs => rw [← Nat.div_add_mod r n, pow_add, pow_mul, hωn, one_pow, one_mul]
    have h1 : ζ ^ (5 ^ (j : ℕ)) = ζ * ω ^ (r % n) := by
      rw [← hmod, congrArg (ζ ^ ·) (five_pow_eq (j : ℕ)), pow_add, pow_one, pow_mul]
    rw [h1, mul_zpow]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [sum_congr rfl fun j _ => hj j, ← mul_sum]
  -- reindex by the bijection `j ↦ n_j mod n`
  have hn0 : 0 < n := by positivity
  let g : Fin n → Fin n := fun j => ⟨((5 ^ (j : ℕ) - 1) / 4) % n, Nat.mod_lt _ hn0⟩
  have hginj : Function.Injective g := fun a b hab => by
    apply five_index_injective m
    simp only [g, Fin.mk.injEq] at hab
    simp only
    rw [ZMod.natCast_eq_natCast_iff']
    exact hab
  have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).2 ⟨hginj, rfl⟩
  rw [Fintype.sum_bijective g hbij (fun j => (ω ^ k) ^ (((5 ^ (j : ℕ) - 1) / 4) % n))
    (fun r : Fin n => (ω ^ k) ^ (r : ℕ)) (fun _ => rfl), Fin.sum_univ_eq_sum_range]
  have hpow : (ω ^ k) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
  rw [sum_pow_of_pow_eq_one hpow]
  have hiff : ω ^ k = 1 ↔ (n : ℤ) ∣ k := hω.zpow_eq_one_iff_dvd k
  by_cases h : (n : ℤ) ∣ k
  · simp only [hiff.2 h, h, ↓reduceIte]; ring
  · simp only [show ¬ ω ^ k = 1 from fun h' => h (hiff.1 h'), h, ↓reduceIte, mul_zero]

/-- **Theorem** ([GL25, Lemma 3.3], the range used). For `|k| < n`:
`Σ_{j<n} ζ_j^k = n` if `k = 0`, else `0`. -/
theorem sum_five_pow_zpow_of_lt (m : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {k : ℤ}
    (hk : |k| < 2 ^ m) :
    ∑ j : Fin (2 ^ m), (ζ ^ (5 ^ (j : ℕ))) ^ k = if k = 0 then ((2 ^ m : ℕ) : K) else 0 := by
  rw [sum_five_pow_zpow m hζ k]
  by_cases h0 : k = 0
  · simp [h0]
  · have hnd : ¬ ((2 ^ m : ℕ) : ℤ) ∣ k := by
      rintro ⟨c, hc⟩
      rcases eq_or_ne c 0 with hc0 | hc0
      · exact h0 (by rw [hc, hc0, mul_zero])
      · have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
        have h2 : |k| = 2 ^ m * |c| := by rw [hc, abs_mul]; simp
        have : (2 : ℤ) ^ m * 1 ≤ 2 ^ m * |c| :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
    rw [ite_eq_right_iff.2 (fun h => absurd h hnd), ite_eq_right_iff.2 (fun h => absurd h h0)]

end FheSchemes
