/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Sch74Lemma5

/-!
# [CM06, Theorem 5.2] in every dimension, and the form quoted in [CNT12, Lemma 2]

* `absIrreducible_one_var`: an absolutely irreducible polynomial in one variable is linear
  (so `n = 1` is the case `δ = 1`), and there is none in zero variables.
* `cm06_theorem_5_2'`: the two-sided bound for every `n` (from `WeilPlane`).
* `cafureMatera_upper`: the one-sided bound with real exponents, in the shape of
  `FheSchemes.CafureMatera` ([CNT12, Lemma 2, second part]) over `ZMod q`.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- No polynomial in zero variables is absolutely irreducible. -/
lemma not_absIrreducible_zero_var (P : MvPolynomial (Fin 0) F) : ¬ AbsIrreducible P := by
  intro h
  have hpos := totalDegree_pos_of_irreducible h
  have : (map (algebraMap F (AlgebraicClosure F)) P).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ ↦ ?_)
    simp [Finsupp.sum, Subsingleton.elim s 0]
  omega

omit [Fintype F] [DecidableEq F] in
/-- **An absolutely irreducible polynomial in one variable is linear** (over the algebraically
closed `𝔽̄_q` it has a root `a`, and `X − a` divides it). -/
lemma totalDegree_eq_one_of_absIrreducible_one_var {P : MvPolynomial (Fin 1) F}
    (h : AbsIrreducible P) : P.totalDegree = 1 := by
  set L := AlgebraicClosure F
  set Q := map (algebraMap F L) P
  set e := uniqueAlgEquiv L (Fin 1)
  have hQ : Irreducible (e Q) := (MulEquiv.irreducible_iff e).mpr h
  have hdeg : (e Q).degree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_degree_eq_zero h0] at hQ
    have hc : (e Q).coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hQ; exact hQ.ne_zero rfl
    exact hQ.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (e Q) hdeg
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hQR : Q = (X 0 - C a) * e.symm R := by
    have := congrArg e.symm hR
    rw [AlgEquiv.symm_apply_apply, map_mul] at this
    rw [this]
    congr 1
    simp [e, uniqueAlgEquiv]
  have hlin : (X 0 - C a : MvPolynomial (Fin 1) L).totalDegree = 1 := by
    apply le_antisymm
    · refine (totalDegree_sub _ _).trans ?_
      simp
    · have hc : (X 0 - C a : MvPolynomial (Fin 1) L).coeff (Finsupp.single 0 1) ≠ 0 := by
        have h0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun v ↦ v 0) h; simp at this
        simp [coeff_X, coeff_C, h0]
      have := le_totalDegree (mem_support_iff.mpr hc)
      simpa using this
  have hunit0 : ∀ u : MvPolynomial (Fin 1) L, IsUnit u → u.totalDegree = 0 := by
    intro u hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h0 := congrArg totalDegree hv
    rw [totalDegree_mul_of_isDomain (hu.ne_zero) (by rintro rfl; simp at hv), totalDegree_one]
      at h0
    omega
  have hnu : ¬ IsUnit (X 0 - C a : MvPolynomial (Fin 1) L) := by
    intro hu; have := hunit0 _ hu; omega
  have hQirr : Irreducible Q := h
  rcases hQirr.isUnit_or_isUnit hQR with hu | hu
  · exact absurd hu hnu
  · have hS0 : e.symm R ≠ 0 := hu.ne_zero
    have hX0 : (X 0 - C a : MvPolynomial (Fin 1) L) ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hlin; omega
    have := congrArg totalDegree hQR
    rw [totalDegree_mul_of_isDomain hX0 hS0, hlin, hunit0 _ hu, totalDegree_map_algebraMap]
      at this
    exact this

/-- **[CM06, Theorem 5.2] in every dimension** (from the Weil bound `WeilPlane`): for an
absolutely irreducible `f ∈ 𝔽_q[X₁, …, X_n]` of degree `δ`,
`|N − q^{n−1}| ≤ (δ − 1)(δ − 2) q^{n−3/2} + 5 δ^{13/3} q^{n−2}` (real exponents). -/
theorem cm06_theorem_5_2' (hW : WeilPlane F) {n : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : AbsIrreducible f) :
    |(zeroCount f : ℝ) - (Fintype.card F : ℝ) ^ ((n : ℝ) - 1)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) *
          (Fintype.card F : ℝ) ^ ((n : ℝ) - 3 / 2) +
        5 * (f.totalDegree : ℝ) ^ (13 / 3 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) - 2) := by
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd hf (not_absIrreducible_zero_var f)
    · have h1 := totalDegree_eq_one_of_absIrreducible_one_var hf
      have hN := zeroCount_of_totalDegree_eq_one h1
      rw [hN, h1]
      norm_num
      positivity
  · have h := cm06_theorem_5_2_of_weil hW hn hf
    have he : (Fintype.card F : ℝ) ^ ((n : ℝ) - 1) = (Fintype.card F : ℝ) ^ (n - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    rw [he]
    exact h

/-- **[CNT12, Lemma 2, second part]** (the form of `FheSchemes.CafureMatera`), from the Weil
bound for plane curves over the prime fields: for a prime `q` and an absolutely irreducible
`P ∈ 𝔽_q[x₁, …, x_N]` of total degree `D`,
`#V(𝔽_q) ≤ q^{N−1} + (D−1)(D−2)q^{N−3/2} + 5D^{13/3}q^{N−2}`. -/
theorem cafureMatera_of_weil (hW : ∀ (q : ℕ) [Fact q.Prime], WeilPlane (ZMod q)) :
    ∀ (q : ℕ) [Fact q.Prime] (N : ℕ) (P : MvPolynomial (Fin N) (ZMod q)),
      Irreducible (P.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))) →
        (#{x : Fin N → ZMod q | eval x P = 0} : ℝ) ≤
          (q : ℝ) ^ ((N : ℝ) - 1) +
            ((P.totalDegree : ℝ) - 1) * ((P.totalDegree : ℝ) - 2) * (q : ℝ) ^ ((N : ℝ) - 3 / 2) +
            5 * (P.totalDegree : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((N : ℝ) - 2) := by
  intro q _ N P hP
  have h := cm06_theorem_5_2' (hW q) (f := P) hP
  rw [ZMod.card] at h
  have h' := (abs_le.mp h).2
  have : (#{x : Fin N → ZMod q | eval x P = 0} : ℝ) = zeroCount P := rfl
  rw [this]
  linarith

end FheSchemes.LangWeil
