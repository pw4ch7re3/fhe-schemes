/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Prop41
import FheSchemes.Common.LangWeil.PlaneVanish
import FheSchemes.Common.LangWeil.LinearCount

/-!
# [CM06, Theorem 5.2]: the explicit Lang–Weil bound for hypersurfaces

For an absolutely irreducible `f ∈ 𝔽_q[X₁, …, X_n]` of degree `δ`,

  `|N − q^{n−1}| ≤ (δ − 1)(δ − 2) q^{n−3/2} + 5 δ^{13/3} q^{n−2}`.

This file assembles the proof of [CM06, §5.1] from
* [CM06, Lemma 5.1] = [Sch74, Lemma 5] (`Sch74Lemma5`, a hypothesis here; it is proved in
  a later file from the Weil bound for plane curves),
* the plane averaging identity (`avg_abs_le`, with only the parametrized planes (10), so the
  term `D` of (21) does not occur),
* [CM06, Proposition 4.1] (`cm06_proposition_4_1`, constant `4δ^{13/3}`),
* the bound for `C` = #planes with `f_L ≡ 0` (`card_planePoly_eq_zero_le`).

The cases `δ = 1` (`zeroCount_of_totalDegree_eq_one`) and `q ≤ 5δ^{10/3}` (where the bound
follows from `N ≤ δ q^{n−1}`, [CM06, Lemma 2.1]) are treated separately; for
`q > 5δ^{10/3}` the averaging gives
`|N − q^{n−1}| ≤ q^{n−2}(ω(q, δ) + δ² + (4δ^{13/3} + δ²)·q^{n−1}/(q^{n−1} − 1))`, which is
at most the right-hand side.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- `ω(q, d) = (d − 1)(d − 2) q^{1/2} + d + 1` ([CM06, Lemma 5.1]). -/
noncomputable def omegaW (q : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt q + d + 1

/-- The number of zeros of `g ∈ 𝔽_q[X, Y]` in `𝔽_q²`. -/
def planeZeros (g : MvPolynomial (Fin 2) F) : ℕ := #{st : F × F | eval ![st.1, st.2] g = 0}

variable (F) in
/-- **[CM06, Lemma 5.1] = [Sch74, Lemma 5]** (statement): for `g ∈ 𝔽_q[X, Y]` of degree
`d > 0` with `ν` distinct absolutely irreducible `𝔽_q`-factors, the number `N` of zeros of `g`
in `𝔽_q²` satisfies `|N − νq| ≤ ω(q, d) + d²`. -/
def Sch74Lemma5 : Prop :=
  ∀ g : MvPolynomial (Fin 2) F, 0 < g.totalDegree →
    |(planeZeros g : ℝ) - nuAbs g * Fintype.card F| ≤
      omegaW (Fintype.card F) g.totalDegree + (g.totalDegree : ℝ) ^ 2

omit [Fintype F] [DecidableEq F] in
lemma nuAbs_C {c : F} (hc : c ≠ 0) : nuAbs (C c : MvPolynomial (Fin 2) F) = 0 := by
  unfold nuAbs
  have : {a : Associates (MvPolynomial (Fin 2) F) |
      ∃ p, Associates.mk p = a ∧ Irreducible p ∧ AbsIrreducible p ∧ p ∣ C c} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun a ↦ ?_
    rintro ⟨p, -, hp, -, hdvd⟩
    exact hp.not_isUnit (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hc).map C))
  rw [this, Set.ncard_empty]

lemma planeZeros_C {c : F} (hc : c ≠ 0) : planeZeros (C c : MvPolynomial (Fin 2) F) = 0 := by
  simp [planeZeros, hc]

lemma planeZeros_zero : planeZeros (0 : MvPolynomial (Fin 2) F) = Fintype.card F ^ 2 := by
  simp [planeZeros, sq]

lemma omegaW_mono {q : ℝ} (_hq : 0 ≤ q) {d δ : ℕ} (hd : 1 ≤ d) (hdδ : d ≤ δ) :
    omegaW q d + (d : ℝ) ^ 2 ≤ omegaW q δ + (δ : ℝ) ^ 2 := by
  unfold omegaW
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdδ' : (d : ℝ) ≤ δ := by exact_mod_cast hdδ
  have hs := Real.sqrt_nonneg q
  have h1 : ((d : ℝ) - 1) * ((d : ℝ) - 2) ≤ ((δ : ℝ) - 1) * ((δ : ℝ) - 2) := by
    rcases Nat.lt_or_ge (d + δ) 3 with h | h
    · have : d = δ := by omega
      rw [this]
    · have h3 : (3 : ℝ) ≤ d + δ := by exact_mod_cast h
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hs]

lemma omegaW_nonneg {q : ℝ} (_hq : 0 ≤ q) {δ : ℕ} (hδ : 1 ≤ δ) : 0 ≤ omegaW q δ := by
  unfold omegaW
  have hδ' : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h : 0 ≤ ((δ : ℝ) - 1) * ((δ : ℝ) - 2) := by
    rcases Nat.lt_or_ge δ 2 with h | h
    · have : δ = 1 := by omega
      subst this; norm_num
    · have : (2 : ℝ) ≤ δ := by exact_mod_cast h
      nlinarith
  have := mul_nonneg h (Real.sqrt_nonneg q)
  linarith

/-- **The estimate for one plane** ([CM06, proof of Theorem 5.2]): `|N(f_L) − q| ≤
ω(q, δ) + δ² + j q` for `f_L ≢ 0` (Lemma 5.1 and `|ν − 1| = j`), and `q² − q` for `f_L ≡ 0`. -/
lemma plane_bound (h51 : Sch74Lemma5 F) {f : MvPolynomial (Fin (r + 1)) F}
    (hδ : 2 ≤ f.totalDegree) (t : Param r F) :
    |(planeZeros (planePoly f t.1.1 t.1.2 t.2) : ℝ) - Fintype.card F| ≤
      omegaW (Fintype.card F) f.totalDegree + (f.totalDegree : ℝ) ^ 2 +
        Fintype.card F * planeJ f t +
        ((Fintype.card F : ℝ) ^ 2 - Fintype.card F) *
          (if planePoly f t.1.1 t.1.2 t.2 = 0 then 1 else 0) := by
  set g := planePoly f t.1.1 t.1.2 t.2 with hg
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hW : 0 ≤ omegaW q f.totalDegree := omegaW_nonneg (by linarith) (by omega)
  have hj0 : (0 : ℝ) ≤ q * planeJ f t := by positivity
  by_cases h0 : g = 0
  · rw [if_pos h0, h0, planeZeros_zero]
    have : |((Fintype.card F ^ 2 : ℕ) : ℝ) - q| = q ^ 2 - q := by
      push_cast; rw [← hqdef, abs_of_nonneg]; nlinarith
    rw [this]
    nlinarith [sq_nonneg (f.totalDegree : ℝ)]
  · rw [if_neg h0, mul_zero, add_zero]
    have hj : planeJ f t = jIdx g := by simp only [planeJ, ← hg, if_neg h0]
    rw [hj]
    rcases Nat.eq_zero_or_pos g.totalDegree with hd | hd
    · -- `f_L` a nonzero constant: no zeros and `ν = 0`
      obtain ⟨c, hc⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hd⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hc, C_0])
      rw [hc, planeZeros_C hc0, jIdx, nuAbs_C hc0, if_pos rfl]
      simp only [Nat.cast_zero, zero_sub, abs_neg, Nat.cast_one, mul_one]
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (f.totalDegree : ℝ)]
    · have h := h51 g hd
      have hmono := omegaW_mono (q := q) (by linarith) hd (totalDegree_planePoly_le f _ _ _)
      have hν : |(nuAbs g : ℝ) - 1| ≤ jIdx g := by
        unfold jIdx
        split_ifs with hν0
        · rw [hν0]; norm_num
        · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hν0), Nat.cast_one,
            abs_of_nonneg (by
              have : (1 : ℝ) ≤ nuAbs g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hν0
              linarith)]
      calc |(planeZeros g : ℝ) - q|
          = |((planeZeros g : ℝ) - nuAbs g * q) + ((nuAbs g : ℝ) - 1) * q| := by ring_nf
        _ ≤ |(planeZeros g : ℝ) - nuAbs g * q| + |((nuAbs g : ℝ) - 1) * q| := abs_add_le _ _
        _ = |(planeZeros g : ℝ) - nuAbs g * q| + |(nuAbs g : ℝ) - 1| * q := by
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q)]
        _ ≤ (omegaW q g.totalDegree + (g.totalDegree : ℝ) ^ 2) + jIdx g * q := by
          gcongr
        _ ≤ omegaW q f.totalDegree + (f.totalDegree : ℝ) ^ 2 + q * jIdx g := by
          linarith

/-- The direction pairs `u = (1, ω)`, `v = (0, η)` of the parametrizations (10). -/
def dirEmb : (Fin r → F) × (Fin r → F) ↪ (Fin (r + 1) → F) × (Fin (r + 1) → F) where
  toFun p := (Fin.cons 1 p.1, Fin.cons 0 p.2)
  inj' a b h := by
    simp only [Prod.mk.injEq] at h
    have h1 := congrArg Fin.tail h.1
    have h2 := congrArg Fin.tail h.2
    simp only [Fin.tail_cons] at h1 h2
    exact Prod.ext h1 h2

/-- **Averaging over the parametrized planes** ([CM06, (21)], without the term `D`):
`q²·q^r(q^r − 1)·|N − q^r| ≤ Σ_{t, η ≠ 0} |N(f_L) − q|`, `n = r + 1`. -/
theorem avg_planes (f : MvPolynomial (Fin (r + 1)) F) :
    (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) ^ r - 1)) *
        |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ r| ≤
      ∑ ν : Fin (r + 1) → F, ∑ p ∈ (univ : Finset (Fin r → F)) ×ˢ (univ.erase 0),
        |(planeZeros (planePoly f ν p.1 p.2) : ℝ) - Fintype.card F| := by
  set S : Finset ((Fin r → F) × (Fin r → F)) := (univ : Finset (Fin r → F)) ×ˢ (univ.erase 0)
  have h := avg_abs_le f (S.map dirEmb) (by omega)
  simp only [Finset.sum_map, Nat.add_sub_cancel] at h
  have hcard : (#(S.map dirEmb) : ℝ) =
      (Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) ^ r - 1) := by
    rw [card_map, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin]
    have : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow _ _ Fintype.card_pos
    push_cast [Nat.cast_sub this]
    ring
  have h' : ((Fintype.card F : ℝ) ^ 2 * #(S.map dirEmb)) *
      |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ r| ≤
      ∑ ν : Fin (r + 1) → F, ∑ p ∈ S,
        |(planeCount f ν (dirEmb p).1 (dirEmb p).2 : ℝ) - Fintype.card F| := by
    exact_mod_cast h
  rw [hcard] at h'
  refine h'.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  show |((planeCount f ν (Fin.cons 1 p.1) (Fin.cons 0 p.2) : ℕ) : ℝ) - _| = _
  rw [planeCount_eq]
  rfl

omit [Field F] [DecidableEq F] in
/-- `∑_t g(t) = ∑_ν ∑_ω ∑_η g(ν, ω, η)`. -/
lemma sum_param (g : Param r F → ℝ) :
    ∑ t : Param r F, g t = ∑ ν : Fin (r + 1) → F, ∑ p : (Fin r → F) × (Fin r → F),
      g ((ν, p.1), p.2) := by
  simp only [Fintype.sum_prod_type]

/-- **[CM06, (21)–(22)]** before the final arithmetic:
`q²·R(R − 1)·|N − R| ≤ qR·R(R − 1)(ω + δ²) + q·Σ_t j(t) + (q² − q)·C`, `R = q^{n−1}`. -/
theorem avg_bound (h51 : Sch74Lemma5 F) {f : MvPolynomial (Fin (r + 1)) F}
    (hδ : 2 ≤ f.totalDegree) :
    (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) ^ r - 1)) *
        |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ r| ≤
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ r *
          ((Fintype.card F : ℝ) ^ r * ((Fintype.card F : ℝ) ^ r - 1)) *
          (omegaW (Fintype.card F) f.totalDegree + (f.totalDegree : ℝ) ^ 2) +
        (Fintype.card F : ℝ) * ((∑ t : Param r F, planeJ f t : ℕ) : ℝ) +
        ((Fintype.card F : ℝ) ^ 2 - Fintype.card F) *
          (#{t : Param r F | planePoly f t.1.1 t.1.2 t.2 = 0} : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  set W := omegaW q f.totalDegree + (f.totalDegree : ℝ) ^ 2
  set S : Finset ((Fin r → F) × (Fin r → F)) := (univ : Finset (Fin r → F)) ×ˢ (univ.erase 0)
  have hq : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  set ind : Param r F → ℝ := fun t ↦ if planePoly f t.1.1 t.1.2 t.2 = 0 then 1 else 0
  refine (avg_planes f).trans ?_
  have hpt : ∀ (ν : Fin (r + 1) → F) (p : (Fin r → F) × (Fin r → F)), |(planeZeros (planePoly f ν p.1 p.2) : ℝ) - q| ≤
      W + q * planeJ f ((ν, p.1), p.2) + (q ^ 2 - q) * ind ((ν, p.1), p.2) := fun ν p ↦
    plane_bound h51 hδ ((ν, p.1), p.2)
  refine (Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun p _ ↦ hpt ν p).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (#S : ℝ) = q ^ r * (q ^ r - 1) := by
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin]
    have : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow _ _ Fintype.card_pos
    push_cast [Nat.cast_sub this]
    ring
  have h1 : ∑ ν : Fin (r + 1) → F, ∑ p ∈ S, W = q * q ^ r * (q ^ r * (q ^ r - 1)) * W := by
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hS, card_univ,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hj : ∑ ν : Fin (r + 1) → F, ∑ p ∈ S, (planeJ f ((ν, p.1), p.2) : ℝ) ≤
      ((∑ t : Param r F, planeJ f t : ℕ) : ℝ) := by
    rw [Nat.cast_sum, sum_param (fun t ↦ (planeJ f t : ℝ))]
    exact Finset.sum_le_sum fun ν _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  have hC : ∑ ν : Fin (r + 1) → F, ∑ p ∈ S, ind ((ν, p.1), p.2) ≤
      (#{t : Param r F | planePoly f t.1.1 t.1.2 t.2 = 0} : ℝ) := by
    rw [Finset.natCast_card_filter, sum_param ind]
    exact Finset.sum_le_sum fun ν _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by
        simp only [ind]; split_ifs <;> norm_num)
  have hq2 : 0 ≤ q ^ 2 - q := by nlinarith
  rw [h1]
  gcongr

/-- The final arithmetic of [CM06, (22)]: for `δ = x³ ≥ 2` and `R > 5x^{10}`,
`4x^{13} + δ² ≤ (R − 1)(x^{13} − δ − 1 − 2δ²)`. -/
lemma key_arith {x R : ℝ} (hx : 1 ≤ x) (hD : 2 ≤ x ^ 3) (hR : 5 * x ^ 10 < R) :
    4 * x ^ 13 + (x ^ 3) ^ 2 ≤ (R - 1) * (x ^ 13 - x ^ 3 - 1 - 2 * (x ^ 3) ^ 2) := by
  have hD0 : 0 ≤ x ^ 3 := by linarith
  have h13 : (x ^ 3) ^ 4 ≤ x ^ 13 := by
    have : x ^ 13 = x * (x ^ 3) ^ 4 := by ring
    rw [this]; nlinarith [pow_nonneg hD0 4]
  have hD4 : 2 * (x ^ 3) ^ 2 + 2 * x ^ 3 + 5 / 4 ≤ (x ^ 3) ^ 4 := by
    set D := x ^ 3
    have hD2 : 4 ≤ D ^ 2 := by nlinarith
    have : D ^ 4 = D ^ 2 * D ^ 2 := by ring
    nlinarith
  have hfac : x ^ 3 + 1 / 4 ≤ x ^ 13 - x ^ 3 - 1 - 2 * (x ^ 3) ^ 2 := by linarith
  have hx10 : 1 ≤ x ^ 10 := one_le_pow₀ hx
  have hR1 : 4 * x ^ 10 ≤ R - 1 := by linarith
  have hx6 : (x ^ 3) ^ 2 ≤ x ^ 10 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hx (by norm_num)
  calc 4 * x ^ 13 + (x ^ 3) ^ 2 ≤ 4 * x ^ 10 * (x ^ 3 + 1 / 4) := by nlinarith
    _ ≤ (R - 1) * (x ^ 13 - x ^ 3 - 1 - 2 * (x ^ 3) ^ 2) :=
      mul_le_mul hR1 hfac (by positivity) (by linarith)

/-- **[CM06, Theorem 5.2]** from [CM06, Lemma 5.1] (`Sch74Lemma5`): for an absolutely
irreducible `f ∈ 𝔽_q[X₁, …, X_n]` (`n ≥ 2`) of degree `δ`,
`|N − q^{n−1}| ≤ (δ − 1)(δ − 2) q^{n−3/2} + 5 δ^{13/3} q^{n−2}`. -/
theorem cm06_theorem_5_2_of_lemma_5_1 (h51 : Sch74Lemma5 F) {n : ℕ} (hn : 2 ≤ n)
    {f : MvPolynomial (Fin n) F} (hf : AbsIrreducible f) :
    |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ (n - 1)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) - 3 / 2) +
        5 * (f.totalDegree : ℝ) ^ (13 / 3 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  simp only [Nat.add_sub_cancel]
  have hf0 : f ≠ 0 := hf.irreducible.ne_zero
  have hδ1 : 1 ≤ f.totalDegree := totalDegree_pos_of_irreducible hf.irreducible
  have hNle0 := zeroCount_le hf0 (by omega : 1 ≤ r + 1)
  simp only [Nat.add_sub_cancel] at hNle0
  set δ := f.totalDegree with hδdef
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by linarith
  set R : ℝ := q ^ r with hRdef
  have hRq : q ≤ R := by rw [hRdef]; exact le_self_pow₀ hq1 (by omega)
  have hR0 : 0 < R := by linarith
  set s := Real.sqrt q with hsdef
  have hs : s ^ 2 = q := Real.sq_sqrt hq0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hA : q ^ (((r + 1 : ℕ) : ℝ) - 3 / 2) = R / s := by
    rw [show ((r + 1 : ℕ) : ℝ) - 3 / 2 = (r : ℝ) - 1 / 2 by push_cast; ring,
      Real.rpow_sub hq0, Real.rpow_natCast, hsdef, Real.sqrt_eq_rpow]
  have hB : q ^ (((r + 1 : ℕ) : ℝ) - 2) = R / q := by
    rw [show ((r + 1 : ℕ) : ℝ) - 2 = (r : ℝ) - 1 by push_cast; ring,
      Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_one]
  rw [hA, hB]
  have hNle : (zeroCount f : ℝ) ≤ δ * R := by
    rw [hRdef, hqdef]; exact_mod_cast hNle0
  have hN0 : (0 : ℝ) ≤ zeroCount f := Nat.cast_nonneg _
  rcases Nat.lt_or_ge δ 2 with hδ | hδ
  · -- `δ = 1`: a hyperplane
    have h1 : δ = 1 := by omega
    have hN := zeroCount_of_totalDegree_eq_one (by rw [← hδdef]; exact h1)
    simp only [Nat.add_sub_cancel] at hN
    rw [hN, h1]
    push_cast
    rw [← hqdef, ← hRdef, sub_self, abs_zero]
    norm_num
    positivity
  -- `δ ≥ 2`
  set x : ℝ := (δ : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) with hx
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hδpos _
  have hx3 : x ^ 3 = δ := Real.rpow_inv_natCast_pow hδpos.le (by norm_num)
  have hD2 : (2 : ℝ) ≤ x ^ 3 := by rw [hx3]; exact_mod_cast hδ
  have hx1 : 1 ≤ x := by
    by_contra hlt; push Not at hlt
    have : x ^ 3 < 1 := pow_lt_one₀ hx0.le hlt (by norm_num)
    linarith
  have h13 : (δ : ℝ) ^ (13 / 3 : ℝ) = x ^ 13 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; norm_num
  rw [h13]
  have hP : 0 ≤ ((δ : ℝ) - 1) * ((δ : ℝ) - 2) := by
    have : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    nlinarith
  have hT1 : 0 ≤ ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (R / s) := by positivity
  rcases le_or_gt q (5 * x ^ 10) with hsmall | hlarge
  · -- small `q`: the trivial bound `N ≤ δ q^{n−1}` ([CM06, Lemma 2.1]) suffices
    have hδR : (δ : ℝ) * R ≤ 5 * x ^ 13 * (R / q) := by
      rw [← hx3, mul_div_assoc', le_div_iff₀ hq0]
      calc x ^ 3 * R * q ≤ x ^ 3 * R * (5 * x ^ 10) := by gcongr
        _ = 5 * x ^ 13 * R := by ring
    have hR1 : R ≤ (δ : ℝ) * R := by
      have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
      nlinarith
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · -- large `q`: averaging over the planes
    have hRbig : 5 * x ^ 10 < R := hlarge.trans_le hRq
    have hR1 : 1 < R := by nlinarith [one_le_pow₀ (n := 10) hx1]
    have hav := avg_bound h51 (f := f) hδ
    have hP41 := cm06_proposition_4_1 hr hf hδ
    have hC := card_planePoly_eq_zero_le hr hf0
    rw [← hqdef, ← hRdef] at hav
    rw [← hqdef, h13] at hP41
    have hq3 : q ^ (3 * r) = R ^ 3 := by rw [hRdef, ← pow_mul, mul_comm]
    have hq3' : q ^ (3 * r - 1) * q = R ^ 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hq3]
    have hC' : (#{t : Param r F | planePoly f t.1.1 t.1.2 t.2 = 0} : ℝ) ≤
        (δ : ℝ) ^ 2 * q ^ (3 * r - 1) := by
      rw [hqdef]; exact_mod_cast hC
    rw [hq3] at hP41
    set SJ := ((∑ t : Param r F, planeJ f t : ℕ) : ℝ)
    set C := (#{t : Param r F | planePoly f t.1.1 t.1.2 t.2 = 0} : ℝ)
    set P := ((δ : ℝ) - 1) * ((δ : ℝ) - 2)
    have hW : omegaW q δ + (δ : ℝ) ^ 2 = P * s + δ + 1 + (δ : ℝ) ^ 2 := by
      simp only [omegaW, P, hsdef]
    rw [hW] at hav
    have hq2 : 0 ≤ q ^ 2 - q := by nlinarith
    have hCq : (q ^ 2 - q) * C ≤ q * ((δ : ℝ) ^ 2 * R ^ 3) := by
      calc (q ^ 2 - q) * C ≤ (q ^ 2 - q) * ((δ : ℝ) ^ 2 * q ^ (3 * r - 1)) := by gcongr
        _ = (q - 1) * ((δ : ℝ) ^ 2 * (q ^ (3 * r - 1) * q)) := by ring
        _ = (q - 1) * ((δ : ℝ) ^ 2 * R ^ 3) := by rw [hq3']
        _ ≤ q * ((δ : ℝ) ^ 2 * R ^ 3) := by
          gcongr; linarith
    have hJ : q * SJ ≤ q * (4 * x ^ 13 * R ^ 3) := by gcongr
    set U := q * R * (R * (R - 1)) * (P * s + δ + 1 + (δ : ℝ) ^ 2) +
      q * (4 * x ^ 13 * R ^ 3) + q * ((δ : ℝ) ^ 2 * R ^ 3)
    have hAU : q ^ 2 * (R * (R - 1)) * |(zeroCount f : ℝ) - R| ≤ U := by linarith
    have hApos : 0 < q ^ 2 * (R * (R - 1)) := by
      have : 0 < R - 1 := by linarith
      positivity
    have hAT : q ^ 2 * (R * (R - 1)) * (P * (R / s) + 5 * x ^ 13 * (R / q)) =
        q * R ^ 2 * (R - 1) * (P * s + 5 * x ^ 13) := by
      rw [← hs]; field_simp
    have key := key_arith hx1 hD2 hRbig
    have hUT : U ≤ q ^ 2 * (R * (R - 1)) * (P * (R / s) + 5 * x ^ 13 * (R / q)) := by
      rw [hAT]
      have hqR : 0 ≤ q * R ^ 2 := by positivity
      have e : q * R ^ 2 * (R - 1) * (P * s + 5 * x ^ 13) - U =
          q * R ^ 2 * ((R - 1) * (x ^ 13 - x ^ 3 - 1 - 2 * (x ^ 3) ^ 2) -
            (4 * x ^ 13 + (x ^ 3) ^ 2)) := by
        simp only [U]; rw [hx3]; ring
      have := mul_nonneg hqR (sub_nonneg.mpr key)
      linarith
    exact le_of_mul_le_mul_left (hAU.trans hUT) hApos

end FheSchemes.LangWeil
