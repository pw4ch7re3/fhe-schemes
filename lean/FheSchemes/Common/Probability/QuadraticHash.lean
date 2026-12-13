/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.PairwiseHash
import FheSchemes.Common.BilinearZeros

/-!
# The quadratic hash family of [CMNT11, §4.3] is ε-pairwise independent (Lemma 4.2)

"Let `H` be a hash function family from `{0, …, 2^α − 1}^{β×β}` to `ℤ_q`. The members
`h ∈ H` are associated to elements `q_{i,0}, q_{i,1}` of `ℤ_q` for `1 ≤ i ≤ β`. For
`b ∈ {0, …, 2^α − 1}^{β×β}`, we let `h(b) = Σ_{1≤i,j≤β} b_{ij}·q_{i,0}·q_{j,1} mod q`."

* **Lemma 4.2** ([CMNT11]): "For an odd prime integer `q`, the hash function family `H` is
  `ε`-pairwise independent, with `ε = 1/q + β²/2^{αβ² − 2(α+1)β}`" (`lemma_4_2`).

The proof follows the paper. For `b ≠ b'` let `A = b − b'` (mod `q`). If `A` has rank `≥ 2`
then `Pr[h(b) = h(b')] − 1/q ≤ 1/q²`; if `A` has rank `1` it is `≤ 1/q`
(`collProb_sub_le`, from `BilinearZeros`). A rank-`1` matrix with a nonzero entry `(i, j)` is
determined by its row `i` and column `j`, so for each `b` at most `β²·2^{2αβ}` vectors `b'`
give rank `1` (`card_minor0_le`; the paper counts `β²·2^{2(α+1)β}` matrices).

**Note on the hypothesis.** The proof needs `A ≢ 0 (mod q)` whenever `b ≠ b'`, i.e.
`q ≥ 2^α`; for `q < 2^α` there are `b ≠ b'` with `b ≡ b' (mod q)` and `Pr = 1`. The paper
states Lemma 4.2 for every odd prime `q` and only imposes `p_ℓ > 2^α` in Corollary 4.1. We
assume `2^α ≤ q`; oddness is not used. We prove the slightly sharper
`ε = 1/q + β²·2^{2αβ}/2^{αβ²}` (`lemma_4_2_sharp`) and derive the paper's form.
-/

namespace FheSchemes.QuadraticHash

open Finset BilinearZeros

variable {q : ℕ} {β α : ℕ}

/-- The key `(q_{i,0}, q_{i,1})_i ∈ ℤ_q^β × ℤ_q^β`. -/
abbrev Key (q β : ℕ) := (Fin β → ZMod q) × (Fin β → ZMod q)

/-- The input `b ∈ {0, …, 2^α − 1}^{β×β}`. -/
abbrev Input (β α : ℕ) := Fin β → Fin β → Fin (2 ^ α)

/-- **Definition** (the hash `h(b) = Σ b_{ij}·q_{i,0}·q_{j,1} mod q`, [CMNT11, §4.3]), shifted
by an integer offset `off(b)`: `h_off(b) = h(b) − off(b) mod q`. The paper's family is
`off = 0`; the offset is what Lemma D.1 needs (`Variants/QuadraticKeySecurity`). -/
def qhash (off : Input β α → ℤ) (uv : Key q β) (b : Input β α) : ZMod q :=
  ∑ i, ∑ j, ((b i j : ℕ) : ZMod q) * uv.1 i * uv.2 j - ((off b : ℤ) : ZMod q)

/-- `A = b − b'` modulo `q`. -/
def diffA (b b' : Input β α) : Fin β → Fin β → ZMod q :=
  fun i j => ((b i j : ℕ) : ZMod q) - ((b' i j : ℕ) : ZMod q)

/-- All `2 × 2` minors vanish (rank `≤ 1`). -/
def Minor0 (A : Fin β → Fin β → ZMod q) : Prop :=
  ∀ k k' l l', A k l * A k' l' = A k' l * A k l'

instance (A : Fin β → Fin β → ZMod q) : Decidable (Minor0 A) := by
  unfold Minor0; infer_instance

lemma qhash_eq_iff (off : Input β α → ℤ) (uv : Key q β) (b b' : Input β α) :
    qhash off uv b = qhash off uv b' ↔
      bil (diffA b b') uv.1 uv.2 = ((off b - off b' : ℤ) : ZMod q) := by
  have e : bil (diffA b b') uv.1 uv.2 = (qhash off uv b + ((off b : ℤ) : ZMod q)) -
      (qhash off uv b' + ((off b' : ℤ) : ZMod q)) := by
    unfold qhash bil diffA
    simp only [sub_add_cancel, ← sum_sub_distrib, sub_mul]
  rw [e]; push_cast
  constructor
  · intro h; rw [h]; ring
  · intro h; linear_combination h

lemma cast_inj (h2 : 2 ^ α ≤ q) {a a' : Fin (2 ^ α)}
    (h : ((a : ℕ) : ZMod q) = ((a' : ℕ) : ZMod q)) : a = a' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (a.isLt.trans_le h2), Nat.mod_eq_of_lt (a'.isLt.trans_le h2)] at h
  exact Fin.ext h

lemma diffA_ne_zero (h2 : 2 ^ α ≤ q) {b b' : Input β α} (hb : b ≠ b') :
    ∃ k l, diffA (q := q) b b' k l ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hb (funext fun k => funext fun l => cast_inj h2 (sub_eq_zero.mp (hc k l)))

lemma card_key [NeZero q] : Fintype.card (Key q β) = q ^ β * q ^ β := by
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card]

/-- **`Pr[h(b) = h(b')] − 1/q`**: at most `1/q` if `A = b − b'` has rank `1` and at most
`1/q²` if it has rank `≥ 2`. -/
theorem collProb_sub_le [Fact q.Prime] (off : Input β α → ℤ) (h2 : 2 ^ α ≤ q) {b b' : Input β α} (hb : b ≠ b') :
    collProb (qhash (q := q) off) b b' - 1 / q ≤
      if Minor0 (diffA (q := q) b b') then (1 : ℝ) / q else 1 / (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  obtain ⟨k, l, hkl⟩ := diffA_ne_zero (q := q) h2 hb
  have hβ : 1 ≤ β := by have := k.isLt; omega
  set A := diffA (q := q) b b'
  have hcoll : collProb (qhash (q := q) off) b b' ≤
      (#(ker A) : ℝ) / q ^ β + 1 / q := by
    unfold collProb
    have hset : (univ.filter fun uv : Key q β => qhash off uv b = qhash off uv b') =
        univ.filter fun uv : Key q β => bil A uv.1 uv.2 = ((off b - off b' : ℤ) : ZMod q) := by
      ext uv; simp only [mem_filter, mem_univ, true_and, qhash_eq_iff, A]
    rw [hset, card_key]
    have hK : ((q ^ β * q ^ β : ℕ) : ℝ) = (q : ℝ) ^ β * (q : ℝ) ^ β := by push_cast; ring
    rw [hK]
    have := card_bil_eq_le A ((off b - off b' : ℤ) : ZMod q)
    have hc : (#(univ.filter fun uv : Key q β =>
        bil A uv.1 uv.2 = ((off b - off b' : ℤ) : ZMod q)) : ℝ) ≤
        #(ker A) * q ^ β + q ^ β * q ^ (β - 1) := by exact_mod_cast this
    have e : (q : ℝ) ^ β = q ^ (β - 1) * q := by rw [← pow_succ]; congr 1; omega
    rw [div_le_iff₀ (by positivity)]
    refine hc.trans (le_of_eq ?_)
    rw [e]; field_simp
  split_ifs with hm
  · have hk := card_ker_le_one A hkl
    have : (#(ker A) : ℝ) / q ^ β ≤ 1 / q := by
      rw [div_le_div_iff₀ (by positivity) hq]
      have : (#(ker A) : ℝ) ≤ q ^ (β - 1) := by exact_mod_cast hk
      have e : (q : ℝ) ^ β = q ^ (β - 1) * q := by rw [← pow_succ]; congr 1; omega
      rw [e]; nlinarith
    linarith
  · simp only [Minor0, not_forall] at hm
    obtain ⟨k1, k2, l1, l2, hne⟩ := hm
    have hk12 : k1 ≠ k2 := by rintro rfl; exact hne (by ring)
    have hβ2 : 2 ≤ β := by
      have := k1.isLt; have := k2.isLt
      have : (k1 : ℕ) ≠ k2 := fun e => hk12 (Fin.ext e)
      omega
    have hk := card_ker_le_two A hk12 (l := l1) (l' := l2) (sub_ne_zero.mpr hne)
    have : (#(ker A) : ℝ) / q ^ β ≤ 1 / q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (#(ker A) : ℝ) ≤ q ^ (β - 2) := by exact_mod_cast hk
      have e : (q : ℝ) ^ β = q ^ (β - 2) * q ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [e]; nlinarith [pow_pos hq 2]
    linarith

/-- **Rank-1 count** ([CMNT11, proof of Lemma 4.2], sharpened): for fixed `b`, at most
`β²·2^{2αβ}` inputs `b' ≠ b` make `b − b'` of rank `1`. -/
theorem card_minor0_le [Fact q.Prime] (h2 : 2 ^ α ≤ q) (b : Input β α) :
    #{b' ∈ univ.erase b | Minor0 (diffA (q := q) b b')} ≤ β ^ 2 * (2 ^ α) ^ (2 * β) := by
  rcases Nat.eq_zero_or_pos β with hβ | hβ
  · subst hβ
    have : univ.erase b = (∅ : Finset (Input 0 α)) := by
      ext b'; simp only [mem_erase, mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
      funext i; exact i.elim0
    rw [this]; simp
  haveI : Nonempty (Fin β × Fin β) := ⟨(⟨0, hβ⟩, ⟨0, hβ⟩)⟩
  let ij : Input β α → Fin β × Fin β := fun b' =>
    Classical.epsilon fun p => diffA (q := q) b b' p.1 p.2 ≠ 0
  have hij : ∀ b', b' ≠ b → diffA (q := q) b b' (ij b').1 (ij b').2 ≠ 0 := by
    intro b' hb'
    obtain ⟨k, l, h⟩ := diffA_ne_zero (q := q) h2 (Ne.symm hb')
    exact Classical.epsilon_spec (p := fun p : Fin β × Fin β => diffA (q := q) b b' p.1 p.2 ≠ 0)
      ⟨(k, l), h⟩
  have hcard : Fintype.card (Fin β × Fin β × (Fin β → Fin (2 ^ α)) × (Fin β → Fin (2 ^ α))) =
      β ^ 2 * (2 ^ α) ^ (2 * β) := by
    simp [Fintype.card_prod]; ring
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun b' => ((ij b').1, (ij b').2, fun k => b' k (ij b').2,
    fun l => b' (ij b').1 l)) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro b1 hb1 b2 hb2 e
  simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_setOf_eq] at hb1 hb2
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have hp : ij b1 = ij b2 := Prod.ext e1 e2
  set i0 := (ij b1).1
  set j0 := (ij b1).2
  have hc : ∀ k, b1 k j0 = b2 k j0 := fun k => by
    have := congrFun e3 k; rw [← e2] at this; exact this
  have hr : ∀ l, b1 i0 l = b2 i0 l := fun l => by
    have := congrFun e4 l; rw [← e1] at this; exact this
  have hA0 : diffA (q := q) b b1 i0 j0 ≠ 0 := hij b1 hb1.1
  have hA : ∀ k l, diffA (q := q) b b1 k l = diffA (q := q) b b2 k l := by
    intro k l
    have m1 := hb1.2 k i0 l j0
    have m2 := hb2.2 k i0 l j0
    have ec : diffA (q := q) b b1 k j0 = diffA (q := q) b b2 k j0 := by simp [diffA, hc k]
    have er : diffA (q := q) b b1 i0 l = diffA (q := q) b b2 i0 l := by simp [diffA, hr l]
    have e0 : diffA (q := q) b b1 i0 j0 = diffA (q := q) b b2 i0 j0 := by simp [diffA, hc i0]
    rw [← ec, ← er, ← e0] at m2
    have : diffA (q := q) b b1 k l * diffA (q := q) b b1 i0 j0 =
        diffA (q := q) b b2 k l * diffA (q := q) b b1 i0 j0 := by rw [m1, m2]
    exact mul_right_cancel₀ hA0 this
  funext k l
  have := hA k l
  simp only [diffA, sub_right_inj] at this
  exact cast_inj h2 this

lemma card_input : Fintype.card (Input β α) = 2 ^ (α * β ^ 2) := by
  simp [← pow_mul]; ring

/-- **Lemma 4.2** ([CMNT11, §4.3]), sharp form: for a prime `q ≥ 2^α`, the family is
`ε`-pairwise independent with `ε = 1/q + β²·2^{2αβ}/2^{αβ²}`. -/
theorem lemma_4_2_sharp [Fact q.Prime] (off : Input β α → ℤ) (h2 : 2 ^ α ≤ q) :
    PairwiseIndep (qhash (q := q) (β := β) (α := α) off)
      (1 / q + β ^ 2 * 2 ^ (2 * α * β) / 2 ^ (α * β ^ 2)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set nX : ℝ := (Fintype.card (Input β α) : ℝ)
  have hX : nX = 2 ^ (α * β ^ 2) := by simp only [nX, card_input]; push_cast; rfl
  set R : ℝ := β ^ 2 * 2 ^ (2 * α * β)
  have hR : ∀ b : Input β α, (#{b' ∈ univ.erase b | Minor0 (diffA (q := q) b b')} : ℝ) ≤ R := by
    intro b
    have := card_minor0_le (q := q) h2 b
    have e : ((β ^ 2 * (2 ^ α) ^ (2 * β) : ℕ) : ℝ) = R := by
      simp only [R]; push_cast; rw [← pow_mul]; ring_nf
    rw [← e]; exact_mod_cast this
  unfold PairwiseIndep
  rw [ZMod.card]
  have hrow : ∀ b : Input β α, ∑ b' ∈ univ.erase b, (collProb (qhash (q := q) off) b b' - 1 / q) ≤
      R / q + nX / q ^ 2 := by
    intro b
    calc ∑ b' ∈ univ.erase b, (collProb (qhash (q := q) off) b b' - 1 / q)
        ≤ ∑ b' ∈ univ.erase b, ((if Minor0 (diffA (q := q) b b') then (1 : ℝ) / q else 0) +
            1 / (q : ℝ) ^ 2) := by
          refine sum_le_sum fun b' hb' => (collProb_sub_le off h2 (ne_of_mem_erase hb').symm).trans ?_
          split_ifs
          · have : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
            linarith
          · simp
      _ = #{b' ∈ univ.erase b | Minor0 (diffA (q := q) b b')} * (1 / q) +
            #(univ.erase b) * (1 / (q : ℝ) ^ 2) := by
          rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, filter_erase]
      _ ≤ R * (1 / q) + nX * (1 / (q : ℝ) ^ 2) := by
          gcongr
          · exact hR b
          · simp only [nX]; exact_mod_cast (card_erase_le).trans (card_univ).le
      _ = R / q + nX / q ^ 2 := by ring
  refine (sum_le_sum fun b _ => hrow b).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hX' : (Fintype.card (Input β α) : ℝ) = 2 ^ (α * β ^ 2) := hX
  rw [hX', hX]
  have : (2 : ℝ) ^ (α * β ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma 4.2** ([CMNT11, §4.3]) in the paper's form:
`ε = 1/q + β²/2^{αβ² − 2(α+1)β} = 1/q + β²·2^{2(α+1)β}/2^{αβ²}` (for a prime `q ≥ 2^α`). -/
theorem lemma_4_2 [Fact q.Prime] (off : Input β α → ℤ) (h2 : 2 ^ α ≤ q) :
    PairwiseIndep (qhash (q := q) (β := β) (α := α) off)
      (1 / q + β ^ 2 * 2 ^ (2 * (α + 1) * β) / 2 ^ (α * β ^ 2)) := by
  refine (lemma_4_2_sharp off h2).mono ?_
  gcongr
  · norm_num
  · nlinarith
end FheSchemes.QuadraticHash
