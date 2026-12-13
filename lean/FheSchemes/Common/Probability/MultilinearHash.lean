/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.PairwiseHash
import FheSchemes.Common.MultilinearZeros

/-!
# The degree-`d` hash family of [CNT12, §4] is ε-pairwise independent (Theorem 2)

[CNT12, §4]: "the family `H_d` of hash functions `h : {0, …, 2^α − 1}^{β^d} → ℤ_q` of the form
`h(b) = Σ_{1 ≤ i_1, …, i_d ≤ β} b_{i_1,…,i_d}·q^{(1)}_{i_1} ⋯ q^{(d)}_{i_d} mod q`,
`q^{(j)}_i ∈ ℤ_q`" (`mhash`; the key is `(q^{(j)}_i)_{j,i}`).

* **Theorem 2** ([CNT12]): "For an odd prime `q`, the hash function family `H_d` is
  `ε`-pairwise independent, with
  `ε = (d−1)(d−2)/√q + 5d^{13/3}/q + (d−1)·(2β)^d/2^{αβ^{d−1}(β−2−2/α)}`" (`theorem_2`).

**Proof** ([CNT12, §4.1], with Lemma 2 replaced, see `MultilinearZeros`). For `b ≠ b'` let
`a = b − b'` (mod `q`): `Pr_h[h(b) = h(b')] = #V_a(𝔽_q)/q^{dβ}` (`collProb_eq`).
* If `P_a` is irreducible over `𝔽_q`, `#V_a ≤ q^{N−1} + (d−1)²q^{N−2}`
  (`MultilinearForm.card_zeros_le`, no Lang–Weil bound needed);
* otherwise `#V_a ≤ d·q^{N−1}` (Lemma 2, first part: Schwartz–Zippel), and `a` splits along a
  nonempty proper set `T` of blocks (`MultilinearForm.split_of_not_irreducible`), so `a` is
  determined by its two slices through a nonzero entry: for each `b` at most
  `2^d·β^d·2^{2αβ^{d−1}}` such `b'` (`card_bad_le`; the paper's `#U_α ≤ β^d·2^d·2^{2β^{d−1}(α+1)}`).

This gives `ε = (d−1)²/q + (d−1)·2^d β^d·2^{2αβ^{d−1}}/2^{αβ^d}` (`theorem_2_sharp`), which is
at most the paper's `ε` (`theorem_2`).

`theorem_2_of_cafureMatera` is the paper's own route: it takes the Cafure–Matera bound
(Lemma 2, second part, `CafureMatera`) as a hypothesis and uses absolute irreducibility.

**Notes on the hypotheses.** As for [CMNT11, Lemma 4.2] (`QuadraticHash`), the proof needs
`b − b' ≢ 0 (mod q)` for `b ≠ b'`, i.e. `2^α ≤ q`; the paper does not state it. Oddness of
`q` is not used. We assume `1 ≤ d`.
-/

namespace FheSchemes.MultilinearHash

open Finset MvPolynomial MultilinearForm

variable {q d β α : ℕ}

/-- The key `(q^{(j)}_i)_{j ≤ d, i ≤ β}`. -/
abbrev Key (q d β : ℕ) := Fin d × Fin β → ZMod q

/-- The input `b ∈ {0, …, 2^α − 1}^{β^d}`. -/
abbrev Input (d β α : ℕ) := (Fin d → Fin β) → Fin (2 ^ α)

/-- **Definition** ([CNT12, §4]): `h(b) = Σ_I b_I·q^{(1)}_{I_1} ⋯ q^{(d)}_{I_d} mod q`. -/
def mhash (u : Key q d β) (b : Input d β α) : ZMod q :=
  ∑ I, ((b I : ℕ) : ZMod q) * ∏ j, u (j, I j)

/-- `a = b − b'` modulo `q`. -/
def diffA (b b' : Input d β α) : (Fin d → Fin β) → ZMod q :=
  fun I => ((b I : ℕ) : ZMod q) - ((b' I : ℕ) : ZMod q)

lemma eval_form {K : Type*} [Field K] (u : Fin d × Fin β → K) (a : (Fin d → Fin β) → K) :
    eval u (form a) = ∑ I, a I * ∏ j, u (j, I j) := by
  unfold form mono monoT
  simp only [map_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [monomial_sum_index, map_mul, eval_C, map_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← X, eval_X]

lemma mhash_eq_iff (u : Key q d β) (b b' : Input d β α) [Fact q.Prime] :
    mhash u b = mhash u b' ↔ eval u (form (diffA b b')) = 0 := by
  rw [eval_form, ← sub_eq_zero]
  unfold mhash diffA
  rw [← sum_sub_distrib]
  simp only [sub_mul]

lemma cast_inj (h2 : 2 ^ α ≤ q) {x y : Fin (2 ^ α)}
    (h : ((x : ℕ) : ZMod q) = ((y : ℕ) : ZMod q)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (x.isLt.trans_le h2), Nat.mod_eq_of_lt (y.isLt.trans_le h2)] at h
  exact Fin.ext h

lemma diffA_ne_zero (h2 : 2 ^ α ≤ q) {b b' : Input d β α} (hb : b ≠ b') :
    diffA (q := q) b b' ≠ 0 := by
  intro h
  exact hb (funext fun I => cast_inj h2 (sub_eq_zero.mp (congrFun h I)))

lemma card_key [NeZero q] : Fintype.card (Key q d β) = q ^ (d * β) := by
  simp [Fintype.card_fun, ZMod.card]

lemma card_input : Fintype.card (Input d β α) = 2 ^ (α * β ^ d) := by
  simp [Fintype.card_fun, ← pow_mul, mul_comm]

/-- `Pr_h[h(b) = h(b')] = #V_a/q^{dβ}`. -/
lemma collProb_eq [Fact q.Prime] (b b' : Input d β α) :
    collProb (mhash (q := q) (d := d) (β := β) (α := α)) b b' =
      (#{u : Key q d β | eval u (form (diffA b b')) = 0} : ℝ) / Fintype.card (Key q d β) := by
  unfold collProb
  congr 2
  congr 1
  ext u
  simp [mhash_eq_iff]

/-! ### The bad pairs: `a` splits -/

/-- `{J | J = I₀ outside T}` is in bijection with `Fin β^T`. -/
def sliceEquiv (T : Finset (Fin d)) (I₀ : Fin d → Fin β) :
    {J : Fin d → Fin β // ∀ t ∉ T, J t = I₀ t} ≃ ({t // t ∈ T} → Fin β) where
  toFun J := fun t => J.1 t
  invFun g := ⟨fun t => if h : t ∈ T then g ⟨t, h⟩ else I₀ t, fun t ht => by simp [ht]⟩
  left_inv J := by
    refine Subtype.ext (funext fun t => ?_)
    by_cases h : t ∈ T
    · simp [h]
    · simp [h, J.2 t h]
  right_inv g := by funext t; simp [t.2]

lemma card_slice (T : Finset (Fin d)) (I₀ : Fin d → Fin β) :
    Fintype.card {J : Fin d → Fin β // ∀ t ∉ T, J t = I₀ t} = β ^ #T := by
  rw [Fintype.card_congr (sliceEquiv T I₀), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]

/-- `β^{#T} + β^{#T^c} ≤ 2β^{d−1}` for `∅ ≠ T ≠ [d]`. -/
lemma pow_add_pow_le (T : Finset (Fin d)) (h1 : T.Nonempty) (h2 : T ≠ univ) :
    β ^ #T + β ^ #Tᶜ ≤ 2 * β ^ (d - 1) := by
  have hT : #T ≤ d - 1 := by
    have := (card_lt_iff_ne_univ T).2 h2
    rw [Fintype.card_fin] at this; omega
  have hTc : #Tᶜ ≤ d - 1 := by
    have := card_pos.2 h1
    rw [card_compl, Fintype.card_fin]; omega
  have hT0 : 1 ≤ #T := card_pos.2 h1
  have hTc0 : 1 ≤ #Tᶜ := by
    obtain ⟨t, ht⟩ : ∃ t, t ∉ T := by
      by_contra h; push_neg at h; exact h2 (eq_univ_of_forall h)
    exact card_pos.2 ⟨t, mem_compl.2 ht⟩
  rcases Nat.eq_zero_or_pos β with hβ | hβ
  · subst hβ; rw [zero_pow (by omega), zero_pow (by omega)]; omega
  · have := Nat.pow_le_pow_right hβ hT
    have := Nat.pow_le_pow_right hβ hTc
    omega

/-- The split property of `(T, I₀)` for the pair `(b, b')`. -/
def SplitAt [Fact q.Prime] (b b' : Input d β α) (p : Finset (Fin d) × (Fin d → Fin β)) : Prop :=
  p.1.Nonempty ∧ p.1 ≠ univ ∧ Split p.1 (diffA (q := q) b b') ∧ diffA (q := q) b b' p.2 ≠ 0

open Classical in
/-- The split witness `(T, I₀)` of a bad input `b'` (if any). -/
noncomputable def splitData [Fact q.Prime] (b b' : Input d β α) :
    Option (Finset (Fin d) × (Fin d → Fin β)) :=
  if h : ∃ p, SplitAt (q := q) b b' p then some (Classical.choose h) else none

open Classical in
/-- **The count of bad inputs** ([CNT12, §4.1], `#U_α`): for fixed `b`, at most
`2^d·β^d·(2^α)^{2β^{d−1}}` inputs `b' ≠ b` make `a = b − b'` split along some nonempty proper
set of blocks. -/
theorem card_bad_le [Fact q.Prime] (h2 : 2 ^ α ≤ q) (b : Input d β α) :
    #{b' ∈ univ.erase b | ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧
        Split T (diffA (q := q) b b')} ≤
      2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) := by
  classical
  set bad := ({b' ∈ univ.erase b | ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧
        Split T (diffA (q := q) b b')} : Finset _)
  have hspec : ∀ b' ∈ bad, ∃ p, splitData (q := q) b b' = some p ∧ SplitAt (q := q) b b' p := by
    intro b' hb'
    simp only [bad, mem_filter, mem_erase, mem_univ, and_true] at hb'
    obtain ⟨hne, T, hT1, hT2, hT3⟩ := hb'
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, diffA (q := q) b b' I₀ ≠ 0 := by
      by_contra h; push_neg at h; exact diffA_ne_zero h2 (Ne.symm hne) (funext h)
    have hex : ∃ p, SplitAt (q := q) b b' p := ⟨(T, I₀), hT1, hT2, hT3, hI₀⟩
    exact ⟨_, by simp [splitData, hex], Classical.choose_spec hex⟩
  rw [card_eq_sum_card_fiberwise (f := splitData (q := q) b) (t := univ)
    (fun _ _ => mem_univ _), Fintype.sum_option]
  have hnone : #{b' ∈ bad | splitData (q := q) b b' = none} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro b' hb' h
    obtain ⟨p, hp, -⟩ := hspec b' hb'
    rw [h] at hp; simp at hp
  have hfib : ∀ p : Finset (Fin d) × (Fin d → Fin β),
      #{b' ∈ bad | splitData (q := q) b b' = some p} ≤ (2 ^ α) ^ (2 * β ^ (d - 1)) := by
    rintro ⟨T, I₀⟩
    have hsp : ∀ b' ∈ ({b' ∈ bad | splitData (q := q) b b' = some (T, I₀)} : Finset _),
        SplitAt (q := q) b b' (T, I₀) := by
      intro b' hb'
      obtain ⟨p, hp, hsa⟩ := hspec b' (mem_filter.1 hb').1
      rw [(mem_filter.1 hb').2, Option.some_inj] at hp
      rw [hp]; exact hsa
    set fib := ({b' ∈ bad | splitData (q := q) b b' = some (T, I₀)} : Finset _)
    rcases fib.eq_empty_or_nonempty with he | ⟨b₀, hb₀⟩
    · rw [he]; simp
    obtain ⟨hT1, hT2, -, -⟩ := hsp b₀ hb₀
    set S₁ := {J : Fin d → Fin β // ∀ t ∉ T, J t = I₀ t}
    set S₂ := {J : Fin d → Fin β // ∀ t ∉ Tᶜ, J t = I₀ t}
    have hc : Fintype.card ((S₁ → Fin (2 ^ α)) × (S₂ → Fin (2 ^ α))) ≤
        (2 ^ α) ^ (2 * β ^ (d - 1)) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, card_slice, card_slice,
        Fintype.card_fin, ← pow_add]
      exact Nat.pow_le_pow_right (by positivity) (pow_add_pow_le T hT1 hT2)
    refine le_trans ?_ hc
    rw [← card_univ]
    refine card_le_card_of_injOn (fun b' => (fun J : S₁ => b' J.1, fun J : S₂ => b' J.1))
      (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro b₁ hb₁ b₂ hb₂ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨-, -, sp₁, n₁⟩ := hsp b₁ hb₁
    obtain ⟨-, -, sp₂, n₂⟩ := hsp b₂ hb₂
    have a₁ : ∀ I, diffA (q := q) b b₁ (mix T I I₀) = diffA (q := q) b b₂ (mix T I I₀) := by
      intro I
      have := congrFun e₁ ⟨mix T I I₀, fun t ht => by simp [mix, ht]⟩
      simp only [diffA]; rw [this]
    have a₂ : ∀ I, diffA (q := q) b b₁ (mix T I₀ I) = diffA (q := q) b b₂ (mix T I₀ I) := by
      intro I
      have := congrFun e₂ ⟨mix T I₀ I, fun t ht => by
        simp only [mem_compl, not_not] at ht; simp [mix, ht]⟩
      simp only [diffA]; rw [this]
    have a₀ : diffA (q := q) b b₁ I₀ = diffA (q := q) b b₂ I₀ := by
      have := a₁ I₀
      have hm : mix T I₀ I₀ = I₀ := by funext t; simp [mix]
      rwa [hm] at this
    funext I
    have k₁ := sp₁ I I₀
    have k₂ := sp₂ I I₀
    rw [a₁ I, a₂ I, ← k₂, a₀] at k₁
    have := mul_right_cancel₀ (a₀ ▸ n₁) k₁
    simp only [diffA, sub_right_inj] at this
    exact cast_inj h2 this
  rw [hnone, zero_add]
  calc ∑ p, #{b' ∈ bad | splitData (q := q) b b' = some p}
      ≤ ∑ _p : Finset (Fin d) × (Fin d → Fin β), (2 ^ α) ^ (2 * β ^ (d - 1)) :=
        sum_le_sum fun p _ => hfib p
    _ = 2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

/-! ### Assembly -/

section Assembly

variable {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq X]

/-- **Assembly** ([CNT12, §4.1], Eq. (4)): if `Pr[h(x) = h(x')] − 1/|Y| ≤ c₀` for good pairs and
`≤ c₀ + c₁` for bad pairs, with at most `R` bad `x'` per `x`, the family is
`(|Y|c₀ + |Y|c₁R/|X|)`-pairwise independent. -/
theorem pairwiseIndep_of_bound [Nonempty X] [Nonempty Y] (hash : H → X → Y) (Bad : X → X → Prop)
    [DecidableRel Bad] {c₀ c₁ R : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hpair : ∀ x x', x ≠ x' →
      collProb hash x x' - 1 / Fintype.card Y ≤ (if Bad x x' then c₁ else 0) + c₀)
    (hR : ∀ x, (#{x' ∈ univ.erase x | Bad x x'} : ℝ) ≤ R) :
    PairwiseIndep hash (Fintype.card Y * c₀ +
      Fintype.card Y * c₁ * R / Fintype.card X) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold PairwiseIndep
  have hrow : ∀ x, ∑ x' ∈ univ.erase x, (collProb hash x x' - 1 / Fintype.card Y) ≤
      c₁ * R + Fintype.card X * c₀ := by
    intro x
    calc ∑ x' ∈ univ.erase x, (collProb hash x x' - 1 / Fintype.card Y)
        ≤ ∑ x' ∈ univ.erase x, ((if Bad x x' then c₁ else 0) + c₀) :=
          sum_le_sum fun x' hx' => hpair x x' (ne_of_mem_erase hx').symm
      _ = #{x' ∈ univ.erase x | Bad x x'} * c₁ + #(univ.erase x) * c₀ := by
          rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, filter_erase]
      _ ≤ R * c₁ + Fintype.card X * c₀ := by
          gcongr
          · exact hR x
          · exact_mod_cast (card_erase_le).trans (card_univ).le
      _ = c₁ * R + Fintype.card X * c₀ := by ring
  refine (sum_le_sum fun x _ => hrow x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end Assembly

/-! ### Theorem 2 without the Lang–Weil bound -/

lemma totalDegree_form_le {K : Type*} [Field K] (a : (Fin d → Fin β) → K) :
    (form a).totalDegree ≤ d := by
  unfold form mono
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun I _ => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (monoT univ I).sum (fun _ e => e) ≤ d
  rw [sum_monoT, card_univ, Fintype.card_fin]

open Classical in
/-- **`Pr[h(b) = h(b')] − 1/q`** for `b ≠ b'`: at most `(d−1)²/q²` if `P_{b−b'}` is
irreducible over `𝔽_q` (`card_zeros_le`) and at most `(d−1)/q` otherwise (Lemma 2, first
part). -/
theorem collProb_sub_le [Fact q.Prime] (hd : 1 ≤ d) (h2 : 2 ^ α ≤ q) {b b' : Input d β α}
    (hb : b ≠ b') :
    collProb (mhash (q := q) (d := d) (β := β) (α := α)) b b' - 1 / Fintype.card (ZMod q) ≤
      (if ¬ Irreducible (form (diffA (q := q) b b')) then ((d : ℝ) - 1) / q else 0) +
        ((d : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a := diffA (q := q) b b'
  have ha : a ≠ 0 := diffA_ne_zero h2 hb
  rw [collProb_eq, ZMod.card]
  have hN : (0 : ℝ) < Fintype.card (Key q d β) := by exact_mod_cast Fintype.card_pos
  have hKq : Fintype.card (ZMod q) = q := ZMod.card q
  set V := (#{u : Key q d β | eval u (form a) = 0} : ℝ)
  by_cases hirr : Irreducible (form a)
  swap
  · -- not irreducible: Schwartz–Zippel
    rw [if_pos hirr]
    have sz := LinearZeros.card_eval_eq_zero_le (form_ne_zero ha)
    rw [hKq] at sz
    have sz' : (q : ℝ) * V ≤ d * Fintype.card (Key q d β) := by
      have := (Nat.cast_le (α := ℝ)).2 (sz.trans (Nat.mul_le_mul_right _ (totalDegree_form_le a)))
      push_cast at this
      exact this
    have : V / Fintype.card (Key q d β) ≤ d / q := by
      rw [div_le_div_iff₀ hN hq]; linarith
    have h3 : 0 ≤ ((d : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2 := by positivity
    have h4 : (d : ℝ) / q - 1 / q = ((d : ℝ) - 1) / q := by ring
    linarith
  · rw [if_neg (not_not.2 hirr)]
    have hz := card_zeros_le hd hirr
    rw [hKq] at hz
    have hz' : (q : ℝ) ^ 2 * V ≤ q * Fintype.card (Key q d β) +
        ((d : ℝ) - 1) ^ 2 * Fintype.card (Key q d β) := by
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
      have h' := (Nat.cast_le (α := ℝ)).2 hz
      push_cast at h'
      rw [← this]; exact h'
    rw [zero_add, sub_le_iff_le_add, div_le_iff₀ hN]
    have e : (((d : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2 + 1 / q) * Fintype.card (Key q d β) =
        (q * Fintype.card (Key q d β) + ((d : ℝ) - 1) ^ 2 * Fintype.card (Key q d β)) /
          (q : ℝ) ^ 2 := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-- The sharp `ε` of Theorem 2. -/
noncomputable def epsSharp (q d β α : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ 2 / q +
    ((d : ℝ) - 1) * (2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) / 2 ^ (α * β ^ d)

/-- **Theorem 2** ([CNT12, §4]), sharp form, proved without the Lang–Weil bound: for a prime
`q ≥ 2^α` and `d ≥ 1`, `H_d` is `ε`-pairwise independent with
`ε = (d−1)²/q + (d−1)·2^dβ^d·2^{2αβ^{d−1}}/2^{αβ^d}`. -/
theorem theorem_2_sharp [Fact q.Prime] (hd : 1 ≤ d) (h2 : 2 ^ α ≤ q) :
    PairwiseIndep (mhash (q := q) (d := d) (β := β) (α := α)) (epsSharp q d β α) := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set R : ℝ := ((2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) : ℝ)
  have hR : ∀ b : Input d β α,
      (#{b' ∈ univ.erase b | ¬ Irreducible (form (diffA (q := q) b b'))} : ℝ) ≤ R := by
    intro b
    have hsub : ({b' ∈ univ.erase b | ¬ Irreducible (form (diffA (q := q) b b'))} : Finset _) ⊆
        {b' ∈ univ.erase b | ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧
          Split T (diffA (q := q) b b')} := by
      intro b' hb'
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hb' ⊢
      exact ⟨hb'.1, split_of_not_irreducible hd _ (diffA_ne_zero h2 (Ne.symm hb'.1)) hb'.2⟩
    have := (card_le_card hsub).trans (card_bad_le (q := q) h2 b)
    simp only [R]; exact_mod_cast this
  have h := pairwiseIndep_of_bound (mhash (q := q) (d := d) (β := β) (α := α))
    (fun b b' => ¬ Irreducible (form (diffA (q := q) b b')))
    (c₀ := ((d : ℝ) - 1) ^ 2 / (q : ℝ) ^ 2) (c₁ := ((d : ℝ) - 1) / q) (R := R)
    (by positivity) (div_nonneg (by linarith) hq.le)
    (fun b b' hb => collProb_sub_le hd h2 hb) hR
  refine h.mono (le_of_eq ?_)
  rw [ZMod.card, card_input, epsSharp]
  simp only [R]
  push_cast
  field_simp

/-! ### The paper's `ε` -/

/-- The `ε` of [CNT12, Theorem 2]:
`(d−1)(d−2)/√q + 5d^{13/3}/q + (d−1)·(2β)^d/2^{αβ^{d−1}(β−2−2/α)}`. -/
noncomputable def epsPaper (q d β α : ℕ) : ℝ :=
  ((d : ℝ) - 1) * ((d : ℝ) - 2) / √(q : ℝ) + 5 * (d : ℝ) ^ ((13 : ℝ) / 3) / q +
    ((d : ℝ) - 1) * (2 * (β : ℝ)) ^ d /
      (2 : ℝ) ^ ((α : ℝ) * (β : ℝ) ^ (d - 1) * ((β : ℝ) - 2 - 2 / α))

lemma bad_term_le (hd : 1 ≤ d) :
    ((2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) : ℝ) / 2 ^ (α * β ^ d) ≤
      (2 * (β : ℝ)) ^ d / (2 : ℝ) ^ ((α : ℝ) * (β : ℝ) ^ (d - 1) * ((β : ℝ) - 2 - 2 / α)) := by
  set m : ℝ := (β : ℝ) ^ (d - 1)
  have hm : 0 ≤ m := by positivity
  have hβd : (β : ℝ) ^ d = m * β := by
    simp only [m]; rw [← pow_succ]; congr 1; omega
  set E : ℝ := (α : ℝ) * m * ((β : ℝ) - 2 - 2 / α)
  have hcast : ((2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) : ℝ) =
      (2 * (β : ℝ)) ^ d * (2 : ℝ) ^ ((2 * α * m : ℝ)) := by
    push_cast
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (α * (2 * β ^ (d - 1)))]
    congr 2
    push_cast; simp only [m]; ring
  have hX : ((2 : ℝ) ^ (α * β ^ d) : ℝ) = (2 : ℝ) ^ ((α : ℝ) * (m * β)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (α * β ^ d)]; congr 1; push_cast; rw [hβd]
  rw [hcast, hX, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← Real.rpow_add
    (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity)
  simp only [E]
  rcases Nat.eq_zero_or_pos α with hα | hα
  · subst hα; simp
  · have hαR : (0 : ℝ) < α := by exact_mod_cast hα
    have : (α : ℝ) * m * ((β : ℝ) - 2 - 2 / α) = α * (m * β) - 2 * α * m - 2 * m := by
      field_simp
    rw [this]; nlinarith

lemma epsSharp_le_epsPaper [Fact q.Prime] (hd : 1 ≤ d) : epsSharp q d β α ≤ epsPaper q d β α := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold epsSharp epsPaper
  have h1 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / √(q : ℝ) := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 1 := by omega
      subst this; norm_num
    · have : (2 : ℝ) ≤ d := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have h2 : ((d : ℝ) - 1) ^ 2 / q ≤ 5 * (d : ℝ) ^ ((13 : ℝ) / 3) / q := by
    gcongr
    have : (d : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hdR (by norm_num)
    rw [Real.rpow_two] at this
    nlinarith
  have h3 := bad_term_le (β := β) (α := α) hd
  have h4 : ((d : ℝ) - 1) *
      ((2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) : ℝ) / 2 ^ (α * β ^ d) ≤
      ((d : ℝ) - 1) * (2 * (β : ℝ)) ^ d /
        (2 : ℝ) ^ ((α : ℝ) * (β : ℝ) ^ (d - 1) * ((β : ℝ) - 2 - 2 / α)) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

/-- **Theorem 2** ([CNT12, §4]): for a prime `q ≥ 2^α` and `d ≥ 1`, `H_d` is
`ε`-pairwise independent with
`ε = (d−1)(d−2)/√q + 5d^{13/3}/q + (d−1)·(2β)^d/2^{αβ^{d−1}(β−2−2/α)}`. -/
theorem theorem_2 [Fact q.Prime] (hd : 1 ≤ d) (h2 : 2 ^ α ≤ q) :
    PairwiseIndep (mhash (q := q) (d := d) (β := β) (α := α)) (epsPaper q d β α) :=
  (theorem_2_sharp hd h2).mono (epsSharp_le_epsPaper hd)

end FheSchemes.MultilinearHash
