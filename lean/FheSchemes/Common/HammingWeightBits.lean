/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Bits of a Hamming weight as elementary symmetric polynomials

[DGHV10, §6.2, Lemma 6.3]: for a bit vector `σ⃗` with Hamming weight `W = Σ_i 2^i W_i`,
the bit `W_i` equals `e_{2^i}(σ⃗) mod 2`, a polynomial of degree `2^i` in the `σ_j`
("It is well known ... see Lemma 4 of [2]", Boyar–Peralta–Pochuev). The paper computes all
`e_k` with `k ≤ 2^i` by a dynamic program `P_{j,k} ← σ_k · P_{j-1,k-1} + P_{j,k-1}`.

We prove:
* `eval_esymm_indicator`: `e_k` at a `0/1` vector with support `T` is `(#T choose k)`;
* `choose_two_pow_mod_two`: `(n choose 2^i) mod 2 = ⌊n / 2^i⌋ mod 2` (from Lucas' theorem,
  `Choose.choose_modEq_choose_mod_mul_choose_div_nat`);
* `hammingBit_eq_eval_esymm`: Lemma 6.3 over `ZMod 2`;
* `esymmDP`: the paper's dynamic program and `esymmDP_eq` (it computes `e_k`).
-/

namespace FheSchemes.HammingWeight

open MvPolynomial Finset

/-- `e_k` evaluated at the indicator vector of `T` counts the `k`-subsets of `T`. -/
theorem eval_esymm_indicator {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (T : Finset σ) (k : ℕ) :
    eval (fun i => if i ∈ T then (1 : R) else 0) (esymm σ R k) = ((#T).choose k : R) := by
  rw [esymm, map_sum]
  simp only [map_prod, eval_X]
  have : {t ∈ powersetCard k (univ : Finset σ) | ∀ i ∈ t, i ∈ T} = powersetCard k T := by
    ext t; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [← card_powersetCard, ← this, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_boole]
  split_ifs <;> simp

/-- **Lemma** (Lucas' theorem at `p = 2`, `k = 2^i`): `(n choose 2^i) ≡ ⌊n/2^i⌋ (mod 2)`, i.e.
the binomial coefficient's parity is bit `i` of `n`. -/
theorem choose_two_pow_mod_two (n i : ℕ) : n.choose (2 ^ i) % 2 = n / 2 ^ i % 2 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := 2 ^ (i + 1))
    have h2 : 2 ^ (i + 1) % 2 = 0 := by simp [pow_succ]
    have h3 : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [pow_succ, Nat.mul_div_cancel _ two_pos]
    rw [h2, h3, Nat.choose_zero_right, one_mul] at h
    rw [h, ih, Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Lemma 6.3** ([DGHV10, §6.2]). For a bit vector with support `T`, bit `i` of the
Hamming weight `W = #T` equals the elementary symmetric polynomial `e_{2^i}` evaluated
mod 2. -/
theorem hammingBit_eq_eval_esymm {σ : Type*} [Fintype σ] [DecidableEq σ] (T : Finset σ)
    (i : ℕ) :
    ((#T / 2 ^ i % 2 : ℕ) : ZMod 2) =
      eval (fun j => if j ∈ T then (1 : ZMod 2) else 0) (esymm σ (ZMod 2) (2 ^ i)) := by
  rw [eval_esymm_indicator, ← choose_two_pow_mod_two, ZMod.natCast_mod]

/-- The degree of `e_k` is at most `k` (the paper: "the degree of `e_{2^i}` is exactly
`2^i`"; the upper bound is what the permitted-circuit argument needs). -/
theorem totalDegree_esymm_le (σ R : Type*) [Fintype σ] [CommSemiring R] (k : ℕ) :
    (esymm σ R k).totalDegree ≤ k := by
  rw [esymm]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ t, (X i : MvPolynomial σ R).totalDegree ≤ ∑ _i ∈ t, 1 :=
        sum_le_sum fun i _ => by rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
    _ = k := by rw [sum_const, smul_eq_mul, mul_one, (mem_powersetCard.mp ht).2]

/-! ### The dynamic program of [DGHV10, Lemma 6.3, "Moreover" part] -/

/-- One step "incorporate `σ_k`": `P_j ← σ_k · P_{j-1} + P_j` (for `j ≥ 1`; `P_0` stays). -/
def esymmStep {R : Type*} [CommSemiring R] (s : R) (P : ℕ → R) : ℕ → R
  | 0 => P 0
  | j + 1 => s * P j + P (j + 1)

/-- **Algorithm** ([DGHV10, Lemma 6.3]). Start from `P_0 = 1`, `P_j = 0` (`j ≥ 1`) and
incorporate the inputs one at a time. (The paper also truncates to `j ≤ 2^i`; the values
`P_j` for small `j` do not depend on larger ones, so truncation changes nothing.) -/
def esymmDP {R : Type*} [CommSemiring R] : List R → ℕ → R
  | [] => fun j => if j = 0 then 1 else 0
  | s :: l => esymmStep s (esymmDP l)

/-- `e_{j+1}(a :: s) = e_{j+1}(s) + a · e_j(s)`. -/
lemma multiset_esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = a * s.esymm j + s.esymm (j + 1) := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [add_comm, Multiset.sum_map_mul_left]

/-- **Correctness** of the dynamic program: `P_j` is `e_j` of the inputs. -/
theorem esymmDP_eq {R : Type*} [CommSemiring R] (l : List R) (j : ℕ) :
    esymmDP l j = (l : Multiset R).esymm j := by
  induction l generalizing j with
  | nil => cases j <;> simp [esymmDP, Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.powersetCard_zero_right]
  | cons a l ih =>
    cases j with
    | zero => simp [esymmDP, esymmStep, ih]
    | succ j => rw [esymmDP, esymmStep, ih, ih, ← Multiset.cons_coe, multiset_esymm_cons]

end FheSchemes.HammingWeight
