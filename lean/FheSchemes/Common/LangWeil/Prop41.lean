import FheSchemes.Common.LangWeil.PlaneNu
import FheSchemes.Common.LangWeil.KalCor

/-!
# [CM06, Proposition 4.1]: planes with many absolutely irreducible factors

For a plane `L` with parametrization (10) of parameters `t = (ν, ω, η) ∈ 𝔽_q^{3n−2}` let
`j(t) := |ν(f_L) − 1|` when `f_L ≠ 0` (and `0` when `f_L = 0`; those planes form `Π_{q−1}` and
are counted separately in §5). [CM06, Proposition 4.1] bounds `∑_{j=1}^{δ−1} j #Π_j`; with
parametrizations instead of planes this reads `∑_t j(t)`.

* `planeJ_le`: `j(t) ≤ δ − 1`.
* `cm06_proposition_4_1`: `∑_t j(t) ≤ 4 δ^{13/3} q^{3n−3}`.

**Finding.** The paper states the constant `2δ^{13/3} + 3δ^{11/3}`. Its proof bounds
`∑_{j=⌊r⌋+1}^{δ−1} g(j)` by `∫_r^{δ−1} g` for decreasing `g`, which fails in general
(the correct comparison is `∫_{⌊r⌋}^{δ−1} g`), and it bounds the negative term `−(4/3)δ²c₄`
through an upper estimate of `c₄`. We prove the weaker constant `4δ^{13/3}` with the same
strategy (Corollary 3.2 for `j ≤ a`, Corollary 3.4 with `D_j = ⌊δ/(j+1)⌋` for `j > a`,
`a = ⌊2δ^{1/3}⌋`) and a telescoping bound instead of the integral; `4δ^{13/3}` still gives
[CM06, Theorem 5.2] with the paper's constant `5δ^{13/3}`.
-/

namespace FheSchemes.LangWeil

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- `|ν − 1|`. -/
noncomputable def jIdx (g : MvPolynomial (Fin 2) F) : ℕ :=
  if nuAbs g = 0 then 1 else nuAbs g - 1

/-- Parameters `(ν, ω, η)` of the planes (10). -/
abbrev Param (r : ℕ) (F : Type*) : Type _ := ((Fin (r + 1) → F) × (Fin r → F)) × (Fin r → F)

/-- `j(t) = |ν(f_L) − 1|` for `f_L ≠ 0`, and `0` for `f_L = 0`. -/
noncomputable def planeJ (f : MvPolynomial (Fin (r + 1)) F) (t : Param r F) : ℕ :=
  if planePoly f t.1.1 t.1.2 t.2 = 0 then 0 else jIdx (planePoly f t.1.1 t.1.2 t.2)

lemma nuAbs_le {g : MvPolynomial (Fin 2) F} (hg : g ≠ 0) : nuAbs g ≤ g.totalDegree := by
  rcases Nat.eq_zero_or_pos (nuAbs g) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨p, -, -, -, hp1, hpk⟩ := exists_factor_of_le_nuAbs hg h le_rfl
    nlinarith

lemma planeJ_le (f : MvPolynomial (Fin (r + 1)) F) (hδ : 2 ≤ f.totalDegree) (t : Param r F) :
    planeJ f t ≤ f.totalDegree - 1 := by
  unfold planeJ jIdx
  split_ifs with h0 hν
  · omega
  · omega
  · have := nuAbs_le h0
    have := totalDegree_planePoly_le f t.1.1 t.1.2 t.2
    omega

lemma not_absIrreducible_of_planeJ {f : MvPolynomial (Fin (r + 1)) F} {t : Param r F}
    (h : 1 ≤ planeJ f t) : ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2) := by
  intro habs
  unfold planeJ jIdx at h
  rw [if_neg habs.irreducible.ne_zero, nuAbs_eq_one habs] at h
  simp at h

lemma factor_of_planeJ {f : MvPolynomial (Fin (r + 1)) F} {t : Param r F} {j : ℕ}
    (hj : 2 ≤ j) (h : j ≤ planeJ f t) :
    ∃ g h : MvPolynomial (Fin 2) (AlgebraicClosure F),
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (planePoly f t.1.1 t.1.2 t.2) =
        g * h ∧ 1 ≤ g.totalDegree ∧ g.totalDegree ≤ f.totalDegree / (j + 1) := by
  unfold planeJ jIdx at h
  split_ifs at h with h0 hν
  · omega
  · omega
  obtain ⟨p, -, -, ⟨c, hc⟩, hp1, hpk⟩ :=
    exists_factor_of_le_nuAbs h0 (k := j + 1) (by omega) (by omega)
  refine ⟨MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p,
    MvPolynomial.map (algebraMap F (AlgebraicClosure F)) c, by rw [hc, map_mul], ?_, ?_⟩
  · rw [totalDegree_map_algebraMap]; exact hp1
  · rw [totalDegree_map_algebraMap, Nat.le_div_iff_mul_le (by omega)]
    have := totalDegree_planePoly_le f t.1.1 t.1.2 t.2
    nlinarith

/-- **Layer-cake decomposition**: `∑_t j(t) = ∑_{j=1}^{δ−1} #{t : j(t) ≥ j}`. -/
lemma sum_planeJ_eq (f : MvPolynomial (Fin (r + 1)) F) (hδ : 2 ≤ f.totalDegree) :
    ∑ t : Param r F, planeJ f t =
      ∑ j ∈ Icc 1 (f.totalDegree - 1), #{t : Param r F | j ≤ planeJ f t} := by
  classical
  have h1 : ∀ t : Param r F,
      planeJ f t = #{j ∈ Icc 1 (f.totalDegree - 1) | j ≤ planeJ f t} := by
    intro t
    have hle := planeJ_le f hδ t
    have : (Icc 1 (f.totalDegree - 1)).filter (fun j ↦ j ≤ planeJ f t) = Icc 1 (planeJ f t) := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  calc ∑ t : Param r F, planeJ f t
      = ∑ t : Param r F, ∑ j ∈ Icc 1 (f.totalDegree - 1), if j ≤ planeJ f t then 1 else 0 := by
        refine sum_congr rfl fun t _ ↦ ?_
        conv_lhs => rw [h1 t]
        rw [card_filter]
    _ = ∑ j ∈ Icc 1 (f.totalDegree - 1), ∑ t : Param r F, if j ≤ planeJ f t then 1 else 0 :=
        sum_comm
    _ = _ := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [card_filter]

/-- `δ ∑_{i ≤ |Idx D|} (2Dδ − i) ≤ Dδ²(D+1)(D+2)`. -/
lemma cm06_sum_le (D δ : ℕ) :
    δ * ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * δ - j) ≤
      D * δ ^ 2 * (D + 1) * (D + 2) := by
  have hc := card_Idx D
  have h1 : ∑ j ∈ range (Fintype.card (Idx D) + 1), (2 * D * δ - j) ≤
      (Fintype.card (Idx D) + 1) * (2 * D * δ) := by
    calc _ ≤ ∑ _j ∈ range (Fintype.card (Idx D) + 1), 2 * D * δ :=
          sum_le_sum fun j _ ↦ Nat.sub_le _ _
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  calc δ * _ ≤ δ * ((Fintype.card (Idx D) + 1) * (2 * D * δ)) := Nat.mul_le_mul_left _ h1
    _ = D * δ ^ 2 * (2 * (Fintype.card (Idx D) + 1)) := by ring
    _ = _ := by rw [hc]; ring

/-- Telescoping: `∑_{j=a+1}^{m−1} (j+1)⁻³ ≤ 1/(2(a+1)²)`. -/
lemma sum_inv_cube_le (a m : ℕ) :
    ∑ j ∈ Ico (a + 1) m, (1 : ℝ) / ((j : ℝ) + 1) ^ 3 ≤ 1 / (2 * ((a : ℝ) + 1) ^ 2) := by
  have key : ∀ m, ∑ j ∈ Ico (a + 1) m, (1 : ℝ) / ((j : ℝ) + 1) ^ 3 ≤
      1 / (2 * ((a : ℝ) + 1) ^ 2) - 1 / (2 * (max (m : ℝ) ((a : ℝ) + 1)) ^ 2) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.Ico_eq_empty_of_le (Nat.zero_le _), sum_empty]
      have : max ((0 : ℕ) : ℝ) ((a : ℝ) + 1) = (a : ℝ) + 1 := max_eq_right (by simp; positivity)
      rw [this, sub_self]
    | succ m ih =>
      by_cases hm : a + 1 ≤ m
      · rw [sum_Ico_succ_top hm]
        have hm' : ((a : ℝ) + 1) ≤ m := by exact_mod_cast hm
        rw [max_eq_left hm'] at ih
        have hm'' : ((a : ℝ) + 1) ≤ (m : ℝ) + 1 := by linarith
        push_cast
        rw [max_eq_left hm'']
        have hpos : (0 : ℝ) < m := by linarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a]
        have step : (1 : ℝ) / ((m : ℝ) + 1) ^ 3 ≤
            1 / (2 * (m : ℝ) ^ 2) - 1 / (2 * ((m : ℝ) + 1) ^ 2) := by
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith [sq_nonneg (m : ℝ), mul_pos hpos hpos, pow_pos hpos 3, pow_pos hpos 4]
        linarith
      · have : Ico (a + 1) (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [this, sum_empty]
        have h2 : max ((m : ℝ) + 1) ((a : ℝ) + 1) = (a : ℝ) + 1 := by
          push_cast at *
          exact max_eq_right (by exact_mod_cast (by omega : m + 1 ≤ a + 1))
        push_cast
        rw [h2, sub_self]
  refine (key m).trans ?_
  have : 0 ≤ 1 / (2 * (max (m : ℝ) ((a : ℝ) + 1)) ^ 2) := by positivity
  linarith

/-- **Arithmetic core of Proposition 4.1**: if `b_j ≤ 3δ⁴/2` and, for `j ≥ 2`,
`b_j ≤ 8δ⁵/(j+1)³`, then `∑_{j=1}^{δ−1} b_j ≤ 4δ^{13/3}`. -/
theorem sum_layers_le (δ : ℕ) (hδ : 2 ≤ δ) (b : ℕ → ℝ)
    (h1 : ∀ j, 1 ≤ j → b j ≤ 3 / 2 * (δ : ℝ) ^ 4)
    (h2 : ∀ j, 2 ≤ j → b j ≤ 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3) :
    ∑ j ∈ Icc 1 (δ - 1), b j ≤ 4 * (δ : ℝ) ^ (13 / 3 : ℝ) := by
  set x : ℝ := (δ : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) with hx
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hδpos _
  have hx3 : x ^ 3 = δ := Real.rpow_inv_natCast_pow hδpos.le (by norm_num)
  have hx1 : 1 ≤ x := by
    by_contra hlt; push_neg at hlt
    have : x ^ 3 < 1 := pow_lt_one₀ hx0.le hlt (by norm_num)
    rw [hx3] at this
    have : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    linarith
  have h13 : (δ : ℝ) ^ (13 / 3 : ℝ) = x ^ 13 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; norm_num
  set a : ℕ := ⌊2 * x⌋₊ with ha
  have ha_le : (a : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have ha_lt : 2 * x < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha2 : 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  -- split the sum at `a`
  have hsplit : ∑ j ∈ Icc 1 (δ - 1), b j ≤
      ∑ j ∈ Icc 1 a, 3 / 2 * (δ : ℝ) ^ 4 +
        ∑ j ∈ Ico (a + 1) δ, 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3 := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 (δ - 1)) (fun j ↦ j ≤ a)]
    gcongr with j hj j hj
    · refine (sum_le_sum fun j hj ↦ h1 j ?_).trans ?_
      · simp only [mem_filter, mem_Icc] at hj; omega
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro j hj; simp only [mem_filter, mem_Icc] at hj ⊢; omega
    · refine (sum_le_sum fun j hj ↦ h2 j ?_).trans ?_
      · simp only [mem_filter, mem_Icc] at hj; omega
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro j hj; simp only [mem_filter, mem_Icc, mem_Ico] at hj ⊢; omega
  have hA : ∑ j ∈ Icc 1 a, 3 / 2 * (δ : ℝ) ^ 4 = a * (3 / 2 * (δ : ℝ) ^ 4) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hB : ∑ j ∈ Ico (a + 1) δ, 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3 ≤
      8 * (δ : ℝ) ^ 5 * (1 / (2 * ((a : ℝ) + 1) ^ 2)) := by
    have := sum_inv_cube_le a δ
    rw [← mul_sum] at *
    calc ∑ j ∈ Ico (a + 1) δ, 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3
        = 8 * (δ : ℝ) ^ 5 * ∑ j ∈ Ico (a + 1) δ, 1 / ((j : ℝ) + 1) ^ 3 := by
          rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := by gcongr
  have hB' : 8 * (δ : ℝ) ^ 5 * (1 / (2 * ((a : ℝ) + 1) ^ 2)) ≤ x ^ 13 := by
    have hsq : 4 * x ^ 2 ≤ ((a : ℝ) + 1) ^ 2 := by nlinarith
    rw [← hx3]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc 8 * (x ^ 3) ^ 5 = x ^ 13 * (2 * (4 * x ^ 2)) := by ring
      _ ≤ x ^ 13 * (2 * ((a : ℝ) + 1) ^ 2) := by gcongr
  have hA' : (a : ℝ) * (3 / 2 * (δ : ℝ) ^ 4) ≤ 3 * x ^ 13 := by
    rw [← hx3]
    calc (a : ℝ) * (3 / 2 * (x ^ 3) ^ 4) ≤ 2 * x * (3 / 2 * (x ^ 3) ^ 4) := by gcongr
      _ = 3 * x ^ 13 := by ring
  rw [h13]
  linarith

/-- **[CM06, Proposition 4.1]** (parametrized planes, constant `4δ^{13/3}`; see the module
docstring): for `f` absolutely irreducible of degree `δ ≥ 2` in `n = r + 1 ≥ 2` variables,
`∑_t j(t) ≤ 4 δ^{13/3} q^{3n−3}`. -/
theorem cm06_proposition_4_1 (hr : 1 ≤ r) {f : MvPolynomial (Fin (r + 1)) F}
    (hf : AbsIrreducible f) (hδ : 2 ≤ f.totalDegree) :
    ((∑ t : Param r F, planeJ f t : ℕ) : ℝ) ≤
      4 * (f.totalDegree : ℝ) ^ (13 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (3 * r) := by
  classical
  set δ := f.totalDegree with hδdef
  set Q : ℝ := (Fintype.card F : ℝ) ^ (3 * r)
  have hQ : 0 < Q := by positivity
  rw [sum_planeJ_eq f hδ]
  push_cast
  set b : ℕ → ℝ := fun j ↦ (#{t : Param r F | j ≤ planeJ f t} : ℝ) / Q
  have hb : ∀ j, (#{t : Param r F | j ≤ planeJ f t} : ℝ) = b j * Q := fun j ↦ by
    simp only [b]; field_simp
  -- layers `j ≥ 1`: Corollary 3.2
  have hC32 : (#{t : Param r F | ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2)} : ℝ) ≤
      3 / 2 * (δ : ℝ) ^ 4 * Q := by
    have h := cm06_corollary_3_2' hr hf
    rw [← hδdef] at h
    have hcast : (2 * (#{t : Param r F | ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2)} : ℝ) +
        4 * (δ : ℝ) ^ 3 * Q ≤ (3 * (δ : ℝ) ^ 4 + 5 * (δ : ℝ) ^ 2) * Q) := by
      have h' : (((2 * #{t : Param r F | ¬ AbsIrreducible (planePoly f t.1.1 t.1.2 t.2)} +
          4 * δ ^ 3 * Fintype.card F ^ (3 * r) : ℕ)) : ℝ) ≤
          (((3 * δ ^ 4 + 5 * δ ^ 2) * Fintype.card F ^ (3 * r) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      exact h'
    have hd : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    have hnn : (0 : ℝ) ≤ 4 * (δ : ℝ) ^ 3 - 5 * (δ : ℝ) ^ 2 := by nlinarith [sq_nonneg (δ : ℝ)]
    nlinarith [mul_nonneg hnn hQ.le]
  have hb1 : ∀ j, 1 ≤ j → b j ≤ 3 / 2 * (δ : ℝ) ^ 4 := by
    intro j hj
    simp only [b]
    rw [div_le_iff₀ hQ]
    refine le_trans ?_ hC32
    exact_mod_cast card_le_card fun t ht ↦ by
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact not_absIrreducible_of_planeJ (by omega)
  -- layers `j ≥ 2`: Corollary 3.4 with `D = ⌊δ/(j+1)⌋`
  have hb2 : ∀ j, 2 ≤ j → b j ≤ 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3 := by
    intro j hj
    have hrhs : 0 ≤ 8 * (δ : ℝ) ^ 5 / ((j : ℝ) + 1) ^ 3 := by positivity
    by_cases hD : δ / (j + 1) = 0
    · have : #{t : Param r F | j ≤ planeJ f t} = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t _ ht ↦ ?_)
        obtain ⟨g, h, -, hg1, hgD⟩ := factor_of_planeJ hj ht
        rw [← hδdef, hD] at hgD; omega
      simp only [b, this, Nat.cast_zero, zero_div]; exact hrhs
    · set D := δ / (j + 1) with hDdef
      have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD
      have hDlt : D < δ := Nat.div_lt_self (by omega) (by omega)
      have h34 := cm06_corollary_3_4 hr hf hDlt
      have hsub : #{t : Param r F | j ≤ planeJ f t} ≤
          #{t : Param r F | ∃ g h : MvPolynomial (Fin 2) (AlgebraicClosure F),
            MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (planePoly f t.1.1 t.1.2 t.2) =
              g * h ∧ 1 ≤ g.totalDegree ∧ g.totalDegree ≤ D} := by
        refine card_le_card fun t ht ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at ht ⊢
        exact factor_of_planeJ hj ht
      have hsum := cm06_sum_le D δ
      have hcount : (#{t : Param r F | j ≤ planeJ f t} : ℝ) ≤
          (2 * (δ : ℝ) ^ 2 + D * (δ : ℝ) ^ 2 * (D + 1) * (D + 2)) * Q := by
        have h1 : (#{t : Param r F | j ≤ planeJ f t} : ℕ) ≤
            (2 * δ ^ 2 + D * δ ^ 2 * (D + 1) * (D + 2)) * Fintype.card F ^ (3 * r) :=
          hsub.trans (h34.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hsum _)))
        have h1' : ((#{t : Param r F | j ≤ planeJ f t} : ℕ) : ℝ) ≤
            (((2 * δ ^ 2 + D * δ ^ 2 * (D + 1) * (D + 2)) * Fintype.card F ^ (3 * r) : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h1'
        exact h1'
      have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      have hDj : (D : ℝ) * ((j : ℝ) + 1) ≤ δ := by
        have : D * (j + 1) ≤ δ := Nat.div_mul_le_self δ (j + 1)
        exact_mod_cast this
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hD3 : (D : ℝ) ^ 3 * ((j : ℝ) + 1) ^ 3 ≤ (δ : ℝ) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hDj 3
      have hpoly : 2 * (δ : ℝ) ^ 2 + D * (δ : ℝ) ^ 2 * (D + 1) * (D + 2) ≤
          8 * (D : ℝ) ^ 3 * (δ : ℝ) ^ 2 := by
        have hδ2 : 0 ≤ (δ : ℝ) ^ 2 := by positivity
        nlinarith [mul_nonneg hδ2 (sub_nonneg.mpr hDr), mul_nonneg (mul_nonneg hδ2
          (sub_nonneg.mpr hDr)) (by positivity : (0 : ℝ) ≤ 5 * D + 2),
          mul_nonneg hδ2 (pow_le_pow_left₀ zero_le_one hDr 3 |> sub_nonneg.mpr)]
      simp only [b]
      rw [div_le_iff₀ hQ]
      refine hcount.trans ?_
      gcongr
      refine hpoly.trans ?_
      rw [le_div_iff₀ (by positivity)]
      calc 8 * (D : ℝ) ^ 3 * (δ : ℝ) ^ 2 * ((j : ℝ) + 1) ^ 3 =
          8 * (δ : ℝ) ^ 2 * ((D : ℝ) ^ 3 * ((j : ℝ) + 1) ^ 3) := by ring
        _ ≤ 8 * (δ : ℝ) ^ 2 * (δ : ℝ) ^ 3 := by gcongr
        _ = 8 * (δ : ℝ) ^ 5 := by ring
  have hmain := sum_layers_le δ hδ b hb1 hb2
  calc ∑ j ∈ Icc 1 (δ - 1), (#{t : Param r F | j ≤ planeJ f t} : ℝ)
      = (∑ j ∈ Icc 1 (δ - 1), b j) * Q := by
        rw [sum_mul]; exact sum_congr rfl fun j _ ↦ hb j
    _ ≤ 4 * (δ : ℝ) ^ (13 / 3 : ℝ) * Q := by gcongr

end FheSchemes.LangWeil
