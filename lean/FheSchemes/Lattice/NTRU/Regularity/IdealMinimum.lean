/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.ModuleLattice
import FheSchemes.Common.NegacyclicIdealLattice
import Mathlib.RingTheory.AdjoinRoot

/-!
# Minimum of the lattices `L_S = I_S + qℤ^n` ([SS11, proof of Lemma 3.2])

[SS11, §3.1]: "We also define `L_S` as the lattice corresponding to the ideal `⟨q, ∏_{i∈S} Φ_i⟩`
of `R`. More explicitly, we have `L_S = {x ∈ R : (x mod q) ∈ I_S}`."

[SS11, proof of Lemma 3.2]: "for any `t ∈ I_{S'}`, we have `N(t) ≥ N(⟨Φ_{S'}, q⟩) = q^{k d_q}` …
It follows from the arithmetic-geometric inequality that `‖t‖ = (1/√n)·√T₂(t) ≥ N(t)^{1/n} ≥
q^{k/k_q}`. By equivalence of norms, we conclude that `‖t‖_∞ ≥ λ ≥ (1/√n)·q^{k/k_q}`."

Here `N(⟨Φ_S, q⟩) = [ℤ^n : L_S] = |R_q/I_S| = q^{deg Φ_S}` (`index_latS`), and
`[ℤ^n : L_S] ≤ ‖t‖₂^n` for `0 ≠ t ∈ L_S` is `index_le_norm_pow` (Hadamard's inequality in place of
AM–GM on `T₂`).

* `redHom` : `ℤ^n → R_q`, `x ↦ x mod q`.
* `latS` : `L_S`. `negShift_mem_latS` : `L_S` is an ideal lattice.
* `card_quotient_idealS`, `index_latS` : `[ℤ^n : L_S] = q^{|S|·d_q}`.
* `pow_le_norm_latS` : `q^{|S| d_q} ≤ ‖t‖₂^n`, `lambda_latS` : `‖t‖_∞ ≥ q^{|S|/k_q}/√n`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-- **Definition.** Reduction `ℤ^n → R_q`, `x ↦ x mod q`. -/
noncomputable def redHom (q n : ℕ) [Fact q.Prime] [NeZero n] : (Fin n → ℤ) →+ Rq q n where
  toFun x := ofCoeffs (modq x)
  map_zero' := by
    have : modq (0 : Fin n → ℤ) = (0 : Fin n → ZMod q) := by funext i; simp [modq]
    rw [this]; apply coeff_injective; simp
  map_add' x y := by
    rw [← ofCoeffs_add]; congr 1; funext i; simp [modq]

lemma redHom_surjective : Function.Surjective (redHom q n) := fun y =>
  ⟨liftZ (coeff y), by simp [redHom, modq_liftZ]⟩

lemma redHom_negShift (x : Fin n → ℤ) :
    redHom q n (negShift x) = AdjoinRoot.root _ * redHom q n x := by
  simp only [redHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, root_mul_ofCoeffs]
  congr 1
  exact (negShift_map (Int.castRingHom (ZMod q)) x).symm

/-- **Definition** ([SS11, §3.1]). `L_S = {x ∈ ℤ^n : (x mod q) ∈ I_S}`. -/
noncomputable def latS (S : Finset (Fin F.k)) : AddSubgroup (Fin n → ℤ) :=
  (idealS F S).toAddSubgroup.comap (redHom q n)

lemma mem_latS {S : Finset (Fin F.k)} {x : Fin n → ℤ} :
    x ∈ latS F S ↔ redHom q n x ∈ idealS F S := Iff.rfl

/-- `L_S` is closed under multiplication by `x`. -/
lemma negShift_mem_latS {S : Finset (Fin F.k)} {x : Fin n → ℤ} (hx : x ∈ latS F S) :
    negShift x ∈ latS F S := by
  rw [mem_latS, redHom_negShift]; exact Ideal.mul_mem_left _ _ hx

omit [NeZero n] in
/-- **Lemma.** `|R_q / I_S| = q^{deg Φ_S}`. -/
theorem card_quotient_idealS (S : Finset (Fin F.k)) :
    Nat.card (Rq q n ⧸ idealS F S) = q ^ (ΦS F S).natDegree := by
  set f := negacyclicPoly (ZMod q) n
  set g := ΦS F S
  have hfg : f ∈ Ideal.span {g} := Ideal.mem_span_singleton'.mpr
    ⟨ΦS F Sᶜ, by rw [mul_comm]; exact ΦS_mul_compl F S⟩
  have hmap : idealS F S = (Ideal.span {g}).map (Ideal.Quotient.mk (Ideal.span {f})) := by
    rw [idealS, Ideal.map_span, Set.image_singleton]; rfl
  have e1 : (Rq q n ⧸ idealS F S) ≃+* AdjoinRoot g := by
    rw [hmap]
    refine (DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq ?_)
    exact sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hfg)
  rw [Nat.card_congr e1.toEquiv,
    Nat.card_congr (AdjoinRoot.powerBasis' (ΦS_monic F S)).basis.equivFun.toEquiv]
  simp [AdjoinRoot.powerBasis', g]

/-- **Lemma.** `[ℤ^n : L_S] = N(⟨Φ_S, q⟩) = q^{deg Φ_S}`. -/
theorem index_latS (S : Finset (Fin F.k)) : (latS F S).index = q ^ (ΦS F S).natDegree := by
  rw [latS, AddSubgroup.index_comap_of_surjective _ redHom_surjective, ← card_quotient_idealS]
  rfl

omit [NeZero n] in
lemma natDegree_ΦS (S : Finset (Fin F.k)) :
    (ΦS F S).natDegree * F.k = S.card * n := by
  rw [ΦS, natDegree_prod_of_monic _ _ fun i _ => F.monic i, Finset.sum_mul,
    Finset.sum_congr rfl fun i _ => F.natDegree_mul i, Finset.sum_const, smul_eq_mul]

/-- **Theorem** ([SS11, proof of Lemma 3.2]). For `0 ≠ t ∈ L_S`, `q^{deg Φ_S} ≤ ‖t‖₂^n`. -/
theorem pow_le_norm_latS (hirr : Irreducible (negacyclicPoly ℚ n)) {S : Finset (Fin F.k)}
    {t : Fin n → ℤ} (htS : t ∈ latS F S) (ht : t ≠ 0) :
    (q : ℝ) ^ (ΦS F S).natDegree ≤ Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) ^ n := by
  have := index_le_norm_pow hirr (latS F S) (fun x hx => negShift_mem_latS F hx) htS ht
  rw [index_latS] at this
  exact_mod_cast this

/-- **Theorem** ([SS11, proof of Lemma 3.2]). `λ_1^∞(L_S) ≥ q^{|S|/k_q}/√n`: every `0 ≠ t ∈ L_S`
has a coordinate with `|t_k| ≥ q^{|S|/k_q}/√n`. -/
theorem lambda_latS (hirr : Irreducible (negacyclicPoly ℚ n)) {S : Finset (Fin F.k)}
    {t : Fin n → ℤ} (htS : t ∈ latS F S) (ht : t ≠ 0) :
    ∃ j, (q : ℝ) ^ ((S.card : ℝ) / F.k) / Real.sqrt n ≤ |((t j : ℤ) : ℝ)| := by
  have hk : 0 < F.k := by
    rcases Nat.eq_zero_or_pos F.k with h | h
    · exfalso
      have h1 := congrArg natDegree F.prod_eq
      have he : IsEmpty (Fin F.k) := by rw [h]; infer_instance
      rw [Finset.univ_eq_empty, Finset.prod_empty, natDegree_one, natDegree_X_pow_add_C] at h1
      exact NeZero.ne n h1.symm
    · exact h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => |((t k : ℤ) : ℝ)|)
    ⟨0, Finset.mem_univ _⟩
  refine ⟨j, ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hmain := pow_le_norm_latS F hirr htS ht
  -- `‖t‖₂² ≤ n·max²`
  have hsum : ∑ k, ((t k : ℤ) : ℝ) ^ 2 ≤ n * |((t j : ℤ) : ℝ)| ^ 2 := by
    calc ∑ k, ((t k : ℤ) : ℝ) ^ 2 ≤ ∑ _k : Fin n, |((t j : ℤ) : ℝ)| ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hj k (Finset.mem_univ _)) 2
      _ = n * |((t j : ℤ) : ℝ)| ^ 2 := by simp
  have hnorm : Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) ≤ Real.sqrt n * |((t j : ℤ) : ℝ)| := by
    rw [← Real.sqrt_sq (abs_nonneg ((t j : ℤ) : ℝ)), ← Real.sqrt_mul hn.le]
    exact Real.sqrt_le_sqrt hsum
  -- `q^{deg/n} ≤ ‖t‖₂`
  have hdeg : ((ΦS F S).natDegree : ℝ) / n = (S.card : ℝ) / F.k := by
    have := natDegree_ΦS F S
    rw [div_eq_div_iff hn.ne' (by exact_mod_cast hk.ne')]
    exact_mod_cast this
  have h2 : (q : ℝ) ^ ((S.card : ℝ) / F.k) ≤ Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) := by
    rw [← hdeg, div_eq_mul_inv, Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc ((q : ℝ) ^ (ΦS F S).natDegree) ^ ((n : ℝ)⁻¹)
        ≤ (Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hmain (by positivity)
      _ = Real.sqrt (∑ k, ((t k : ℤ) : ℝ) ^ 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
            mul_inv_cancel₀ hn.ne', Real.rpow_one]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn), mul_comm]
  exact h2.trans hnorm

end FheSchemes.NTRU.Regularity
