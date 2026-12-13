/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.MultilinearHash
import FheSchemes.Common.CafureMatera

/-!
# CNT12 Theorem 2 along the paper's route (from the Cafure–Matera bound)

[CNT12, §4.1] proves Theorem 2 with Lemma 2: for `b ≠ b'` and `a = b − b'`,
* if `P_a` is absolutely irreducible, the Cafure–Matera bound gives
  `Pr[h(b) = h(b')] ≤ 1/q + (d−1)(d−2)/q^{3/2} + 5d^{13/3}/q²`;
* otherwise `Pr[h(b) = h(b')] ≤ d/q` (Schwartz–Zippel), and `P_a` factors over `𝔽̄_q` into
  forms in complementary sets of blocks (`MultilinearForm.split_of_not_absIrreducible`), which
  bounds `#U_α` (`MultilinearHash.card_bad_le`).

`theorem_2_of_cafureMatera` follows exactly this route, with the second part of Lemma 2 as the
hypothesis `CafureMatera` (see `Common/CafureMatera`). The same `ε` is also proved
unconditionally in `MultilinearHash.theorem_2`.
-/

namespace FheSchemes.MultilinearHash

open Finset MvPolynomial MultilinearForm

variable {q d β α : ℕ}

lemma totalDegree_form_eq {K : Type*} [Field K] {a : (Fin d → Fin β) → K} (ha : a ≠ 0) :
    (form a).totalDegree = d := by
  refine le_antisymm (totalDegree_form_le a) ?_
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, a I₀ ≠ 0 := by
    by_contra h; push_neg at h; exact ha (funext h)
  have hmem : mono I₀ ∈ (form a).support := by
    rw [mem_support_iff, coeff_form]; exact hI₀
  have := le_totalDegree hmem
  unfold mono at this
  rwa [sum_monoT, card_univ, Fintype.card_fin] at this

/-- The Cafure–Matera bound for `P_a`, transported from `𝔽_q[x_1, …, x_N]` to the variables
`(j, i)`. -/
theorem card_zeros_le_of_cafureMatera (hCM : CafureMatera) [Fact q.Prime]
    {a : (Fin d → Fin β) → ZMod q} (ha : a ≠ 0) (habs : AbsIrreducible q a) :
    (#{u : Key q d β | eval u (form a) = 0} : ℝ) ≤
      (q : ℝ) ^ ((Fintype.card (Fin d × Fin β) : ℝ) - 1) +
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((Fintype.card (Fin d × Fin β) : ℝ) - 3 / 2) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((Fintype.card (Fin d × Fin β) : ℝ) - 2) := by
  set e := Fintype.equivFin (Fin d × Fin β)
  set P := rename e (form a)
  have hdeg : P.totalDegree = d := by
    refine le_antisymm ((totalDegree_rename_le _ _).trans (totalDegree_form_eq ha).le) ?_
    have : form a = rename e.symm P := by
      simp only [P, rename_rename]
      have : (⇑e.symm ∘ ⇑e) = id := by funext x; simp
      rw [this, rename_id]; rfl
    calc d = (form a).totalDegree := (totalDegree_form_eq ha).symm
      _ = (rename e.symm P).totalDegree := congrArg _ this
      _ ≤ _ := totalDegree_rename_le _ _
  have habs' : Irreducible (P.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))) := by
    simp only [P]
    rw [map_rename]
    have : rename e ((form a).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))) =
        (renameEquiv (AlgebraicClosure (ZMod q)) e).toMulEquiv
          ((form a).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))) := rfl
    rw [this, MulEquiv.irreducible_iff]
    exact habs
  have h := hCM q _ P habs'
  rw [hdeg, ← LinearZeros.card_zeros_rename e (form a)] at h
  exact h

lemma sq_term_nonneg (hd : 1 ≤ d) : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by omega
    subst this; norm_num
  · have : (2 : ℝ) ≤ d := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

open Classical in
/-- **`Pr[h(b) = h(b')] − 1/q`** along the paper's route: at most
`(d−1)(d−2)/q^{3/2} + 5d^{13/3}/q²` if `P_{b−b'}` is absolutely irreducible (Cafure–Matera),
at most `(d−1)/q` otherwise (Lemma 2, first part). -/
theorem collProb_sub_le_cm (hCM : CafureMatera) [Fact q.Prime] (hd : 1 ≤ d) (h2 : 2 ^ α ≤ q)
    {b b' : Input d β α} (hb : b ≠ b') :
    collProb (mhash (q := q) (d := d) (β := β) (α := α)) b b' - 1 / Fintype.card (ZMod q) ≤
      (if ¬ AbsIrreducible q (diffA (q := q) b b') then ((d : ℝ) - 1) / q else 0) +
        (((d : ℝ) - 1) * ((d : ℝ) - 2) / (q : ℝ) ^ ((3 : ℝ) / 2) +
          5 * (d : ℝ) ^ ((13 : ℝ) / 3) / (q : ℝ) ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a := diffA (q := q) b b'
  have ha : a ≠ 0 := diffA_ne_zero h2 hb
  rw [collProb_eq, ZMod.card]
  have hKq : Fintype.card (ZMod q) = q := ZMod.card q
  set n := Fintype.card (Fin d × Fin β)
  have hK : (Fintype.card (Key q d β) : ℝ) = (q : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; simp [Key, Fintype.card_fun, ZMod.card, n]
  have hN : (0 : ℝ) < (q : ℝ) ^ (n : ℝ) := by positivity
  rw [hK]
  set V := (#{u : Key q d β | eval u (form a) = 0} : ℝ)
  have hc0 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / (q : ℝ) ^ ((3 : ℝ) / 2) +
      5 * (d : ℝ) ^ ((13 : ℝ) / 3) / (q : ℝ) ^ 2 := by
    have := sq_term_nonneg hd; positivity
  by_cases habs : AbsIrreducible q a
  swap
  · rw [if_pos habs]
    have sz := LinearZeros.card_eval_eq_zero_le (form_ne_zero ha)
    rw [hKq] at sz
    have sz' : (q : ℝ) * V ≤ d * (q : ℝ) ^ (n : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 (sz.trans (Nat.mul_le_mul_right _ (totalDegree_form_le a)))
      push_cast at this
      rw [← hK]; exact this
    have : V / (q : ℝ) ^ (n : ℝ) ≤ d / q := by
      rw [div_le_div_iff₀ hN hq]; linarith
    have h4 : (d : ℝ) / q - 1 / q = ((d : ℝ) - 1) / q := by ring
    linarith
  · rw [if_neg (not_not.2 habs), zero_add]
    have h := card_zeros_le_of_cafureMatera hCM ha habs
    rw [Real.rpow_sub hq, Real.rpow_sub hq, Real.rpow_sub hq, Real.rpow_one] at h
    rw [sub_le_iff_le_add, div_le_iff₀ hN]
    have e2 : (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ 2 := Real.rpow_two _
    rw [e2] at h
    have hq32 : (0 : ℝ) < (q : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    calc V ≤ _ := h
      _ = _ := by simp only [n]; field_simp; ring

/-- **Theorem 2** ([CNT12, §4]) along the paper's route: assuming the Cafure–Matera bound
(Lemma 2, second part), for a prime `q ≥ 2^α` and `d ≥ 1`, `H_d` is `ε`-pairwise independent
with `ε = (d−1)(d−2)/√q + 5d^{13/3}/q + (d−1)·(2β)^d/2^{αβ^{d−1}(β−2−2/α)}`. -/
theorem theorem_2_of_cafureMatera (hCM : CafureMatera) [Fact q.Prime] (hd : 1 ≤ d)
    (h2 : 2 ^ α ≤ q) :
    PairwiseIndep (mhash (q := q) (d := d) (β := β) (α := α)) (epsPaper q d β α) := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set R : ℝ := ((2 ^ d * β ^ d * (2 ^ α) ^ (2 * β ^ (d - 1)) : ℕ) : ℝ)
  have hR : ∀ b : Input d β α,
      (#{b' ∈ univ.erase b | ¬ AbsIrreducible q (diffA (q := q) b b')} : ℝ) ≤ R := by
    intro b
    have hsub : ({b' ∈ univ.erase b | ¬ AbsIrreducible q (diffA (q := q) b b')} : Finset _) ⊆
        {b' ∈ univ.erase b | ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧
          Split T (diffA (q := q) b b')} := by
      intro b' hb'
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hb' ⊢
      exact ⟨hb'.1, split_of_not_absIrreducible hd _ (diffA_ne_zero h2 (Ne.symm hb'.1)) hb'.2⟩
    have := (card_le_card hsub).trans (card_bad_le (q := q) h2 b)
    simp only [R]; exact_mod_cast this
  have hc0 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) / (q : ℝ) ^ ((3 : ℝ) / 2) +
      5 * (d : ℝ) ^ ((13 : ℝ) / 3) / (q : ℝ) ^ 2 := by
    have := sq_term_nonneg hd; positivity
  have h := pairwiseIndep_of_bound (mhash (q := q) (d := d) (β := β) (α := α))
    (fun b b' => ¬ AbsIrreducible q (diffA (q := q) b b')) hc0 (div_nonneg (by linarith) hq.le)
    (fun b b' hb => collProb_sub_le_cm hCM hd h2 hb) hR
  refine h.mono ?_
  rw [ZMod.card, card_input, epsPaper]
  have hsq : (q : ℝ) ^ ((3 : ℝ) / 2) = q * √(q : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq.le (by norm_num)]; norm_num
  have hsqp : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq
  have h3 := bad_term_le (β := β) (α := α) hd
  have h4 : (q : ℝ) * (((d : ℝ) - 1) / q) * R / ((2 ^ (α * β ^ d) : ℕ) : ℝ) ≤
      ((d : ℝ) - 1) * (2 * (β : ℝ)) ^ d /
        (2 : ℝ) ^ ((α : ℝ) * (β : ℝ) ^ (d - 1) * ((β : ℝ) - 2 - 2 / α)) := by
    have e : (q : ℝ) * (((d : ℝ) - 1) / q) * R / ((2 ^ (α * β ^ d) : ℕ) : ℝ) =
        ((d : ℝ) - 1) * (R / 2 ^ (α * β ^ d)) := by push_cast; field_simp
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : (q : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (q : ℝ) ^ ((3 : ℝ) / 2) +
      5 * (d : ℝ) ^ ((13 : ℝ) / 3) / (q : ℝ) ^ 2) =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / √(q : ℝ) + 5 * (d : ℝ) ^ ((13 : ℝ) / 3) / q := by
    rw [hsq]; field_simp
  rw [h5]
  linarith

end FheSchemes.MultilinearHash
