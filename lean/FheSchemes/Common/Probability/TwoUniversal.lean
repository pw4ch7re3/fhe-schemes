/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.PairwiseHash

/-!
# 2-universal hash families and the simplified leftover hash lemma ([DGHV10, Lemma 2.1])

[DGHV10, §2]: "A family `H = {h : X → Y}` of hash functions is said to be 2-universal if for
all distinct `x, x' ∈ X`, `Pr_{h←H}[h(x) = h(x')] = 1/|Y|`."

**Lemma 2.1** ([DGHV10], Simplified Leftover Hash Lemma): "Let `H` be a family of 2-universal
hash functions from `X` to `Y`. Suppose that `h ← H` and `x ← X` are chosen uniformly and
independently. Then, `(h, h(x))` is `½·√(|Y|/|X|)`-uniform over `H × Y`."

A 2-universal family is `0`-pairwise independent in the sense of [CMNT11, Def. 4.1]
(`TwoUniversal.pairwiseIndep`), so Lemma 2.1 is [CMNT11, Lemma 4.1] with `ε = 0` (`lemma_2_1`).

[DGHV10, Lemma 4.4] is proved in the paper from Lemma 2.1 with the subset-sum family
`h_{(x_1,…,x_T)}(s) = Σ s_i x_i mod M`, which "is clearly 2-universal"
(`subsetSumHash_twoUniversal`, via [Reg05]'s collision count); `lemma_4_4_lhl` is Lemma 4.4 in
the paper's form. (`Common/Probability/SubsetSumUniform` proves the same bound along [Reg05].)
-/

namespace FheSchemes

open Finset

variable {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Definition** (2-universal family, [DGHV10, §2]). -/
def TwoUniversal (hash : H → X → Y) : Prop :=
  ∀ x x', x ≠ x' → collProb hash x x' = 1 / Fintype.card Y

/-- A 2-universal family is `0`-pairwise independent ([CMNT11, Def. 4.1]). -/
lemma TwoUniversal.pairwiseIndep [DecidableEq X] {hash : H → X → Y} (h : TwoUniversal hash) :
    PairwiseIndep hash 0 := by
  unfold PairwiseIndep
  rw [sum_eq_zero fun x _ => sum_eq_zero fun x' hx' => by
    rw [h x x' (ne_of_mem_erase hx').symm, sub_self]]
  simp

/-- **Lemma 2.1** ([DGHV10], simplified leftover hash lemma). -/
theorem lemma_2_1 [DecidableEq X] [Nonempty H] [Nonempty X] [Nonempty Y] {hash : H → X → Y}
    (h : TwoUniversal hash) :
    (tv (hashPair hash) (uniform (H × Y))).toReal ≤
      (1 / 2) * √(Fintype.card Y / Fintype.card X) := by
  simpa using lemma_4_1 hash h.pairwiseIndep

/-- The subset-sum family of [DGHV10, Lemma 4.4]: `h_x(s) = Σ_i s_i·x_i ∈ ℤ_M`. -/
def subsetSumHash (M T : ℕ) (x : Fin T → ZMod M) (s : Fin T → Bool) : ZMod M :=
  LeftoverHash.subsetSum x s

/-- "This family is clearly 2-universal" ([DGHV10, Lemma 4.4 proof]). -/
lemma subsetSumHash_twoUniversal (M T : ℕ) [NeZero M] : TwoUniversal (subsetSumHash M T) := by
  intro s s' hs
  have h := LeftoverHash.card_collide_mul (G := ZMod M) s s' hs
  have hM : (0 : ℝ) < Fintype.card (ZMod M) := by exact_mod_cast Fintype.card_pos
  rw [collProb, Fintype.card_fun, Fintype.card_fin, div_eq_div_iff (by positivity) hM.ne', one_mul]
  have : ((#{x : Fin T → ZMod M | subsetSumHash M T x s = subsetSumHash M T x s'} *
      Fintype.card (ZMod M) : ℕ) : ℝ) = ((Fintype.card (ZMod M) ^ T : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [← Nat.cast_mul]; exact this

/-- **Lemma 4.4** ([DGHV10]), via Lemma 2.1 as in the paper: for uniform `x ∈ ℤ_M^T` and
`s ∈ {0,1}^T`, `(x_1, …, x_T, Σ s_i x_i mod M)` is `½·√(M/2^T)`-uniform. -/
theorem lemma_4_4_lhl (M T : ℕ) [NeZero M] :
    (tv (hashPair (subsetSumHash M T)) (uniform ((Fin T → ZMod M) × ZMod M))).toReal ≤
      (1 / 2) * √(M / 2 ^ T) := by
  have h := lemma_2_1 (subsetSumHash_twoUniversal M T)
  simpa [ZMod.card] using h

end FheSchemes
