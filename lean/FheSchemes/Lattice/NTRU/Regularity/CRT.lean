/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.IdealMinimum

/-!
# Chinese remaindering in `R_q` ([SS11, proof of Lemma 3.2])

[SS11, proof of Lemma 3.2]: "By the Chinese Remainder Theorem, we know that `R_q` (resp. `R_q^×`)
is isomorphic to `(𝔽_{q^{d_q}})^{k_q}` (resp. `(𝔽_{q^{d_q}}^×)^{k_q}`) via the isomorphism
`t ↦ (t mod Φ_i)_{i ≤ k_q}`."

* `Kfield F j = 𝔽_q[x]/Φ_j`, a field with `q^{d_q}` elements (`card_K`).
* `crt` : `R_q ≃+* ∏_j 𝔽_q[x]/Φ_j`, `crt_mk`.
* `mem_idealS_iff` : `t ∈ I_S ↔ ∀ j ∈ S, t mod Φ_j = 0`.
* `isUnit_iff_crt` : `t ∈ R_q^× ↔ ∀ j, t mod Φ_j ≠ 0`.
* `card_units` : `|R_q^×| = (q^{d_q} − 1)^{k_q}`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-- **Definition.** `d_q = n / k_q`, the common degree of the `Φ_j`. -/
def Factorization.d : ℕ := n / F.k

lemma Factorization.k_pos : 0 < F.k := by
  rcases Nat.eq_zero_or_pos F.k with h | h
  · exfalso
    have h1 := congrArg natDegree F.prod_eq
    have he : IsEmpty (Fin F.k) := by rw [h]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty, natDegree_one, natDegree_X_pow_add_C] at h1
    exact NeZero.ne n h1.symm
  · exact h

lemma Factorization.natDegree_eq (j : Fin F.k) : (F.Φ j).natDegree = F.d := by
  rw [Factorization.d]
  exact (Nat.div_eq_of_eq_mul_left F.k_pos (F.natDegree_mul j).symm).symm

lemma Factorization.d_mul_k : F.d * F.k = n := by
  rw [← F.natDegree_eq ⟨0, F.k_pos⟩, F.natDegree_mul]

lemma Factorization.d_pos : 0 < F.d := by
  rcases Nat.eq_zero_or_pos F.d with h | h
  · have := F.d_mul_k; rw [h, zero_mul] at this; exact absurd this.symm (NeZero.ne n)
  · exact h

omit [NeZero n] in
/-- Distinct factors are coprime. -/
lemma Factorization.isCoprime {i j : Fin F.k} (hij : i ≠ j) : IsCoprime (F.Φ i) (F.Φ j) := by
  rw [(F.irreducible i).coprime_iff_not_dvd]
  intro h
  have ha := (F.irreducible i).associated_of_dvd (F.irreducible j) h
  exact hij (F.injective (eq_of_monic_of_associated (F.monic i) (F.monic j) ha))

/-- **Definition.** `𝔽_q[x]/Φ_j`. -/
abbrev Kfield (j : Fin F.k) := AdjoinRoot (F.Φ j)

instance (j : Fin F.k) : Fact (Irreducible (F.Φ j)) := ⟨F.irreducible j⟩

noncomputable instance (j : Fin F.k) : Fintype (Kfield F j) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasis' (F.monic j)).basis.equivFun.toEquiv.symm

/-- `|𝔽_q[x]/Φ_j| = q^{d_q}`. -/
lemma card_K (j : Fin F.k) : Fintype.card (Kfield F j) = q ^ F.d := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasis' (F.monic j)).basis.equivFun.toEquiv]
  simp [AdjoinRoot.powerBasis', F.natDegree_eq]

omit [NeZero n] in
lemma span_eq_iInf :
    Ideal.span {negacyclicPoly (ZMod q) n} = ⨅ j, Ideal.span {F.Φ j} := by
  rw [Ideal.iInf_span_singleton (fun i j h => F.isCoprime h), F.prod_eq, negacyclicPoly]

/-- **Definition** (CRT). `R_q ≃+* ∏_j 𝔽_q[x]/Φ_j`, `t ↦ (t mod Φ_j)_j`. -/
noncomputable def crt : Rq q n ≃+* ((j : Fin F.k) → Kfield F j) :=
  (Ideal.quotEquivOfEq (span_eq_iInf F)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ fun i j h => by
      rw [Function.onFun, Ideal.isCoprime_span_singleton_iff]; exact F.isCoprime h)

lemma crt_mk (T : (ZMod q)[X]) (j : Fin F.k) :
    crt F (AdjoinRoot.mk _ T) j = AdjoinRoot.mk (F.Φ j) T := rfl

omit [NeZero n] in
lemma Φ_dvd_ΦS {S : Finset (Fin F.k)} {j : Fin F.k} (hj : j ∈ S) : F.Φ j ∣ ΦS F S :=
  Finset.dvd_prod_of_mem _ hj

/-- **Lemma.** `t ∈ I_S ↔ ∀ j ∈ S, t mod Φ_j = 0`. -/
theorem mem_idealS_iff (S : Finset (Fin F.k)) (t : Rq q n) :
    t ∈ idealS F S ↔ ∀ j ∈ S, crt F t j = 0 := by
  induction t using AdjoinRoot.induction_on with
  | ih T =>
  simp only [crt_mk, AdjoinRoot.mk_eq_zero]
  constructor
  · intro h j hj
    rw [idealS, Ideal.mem_span_singleton'] at h
    obtain ⟨r, hr⟩ := h
    induction r using AdjoinRoot.induction_on with
    | ih R =>
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hr
    have h1 : F.Φ j ∣ R * ΦS F S := (Φ_dvd_ΦS F hj).mul_left R
    have h2 : F.Φ j ∣ negacyclicPoly (ZMod q) n := by
      rw [← ΦS_mul_compl F S]; exact (Φ_dvd_ΦS F hj).mul_right _
    have := dvd_sub h1 (h2.trans hr)
    simpa using this
  · intro h
    have hdvd : ΦS F S ∣ T := Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => F.isCoprime hij) h
    obtain ⟨c, rfl⟩ := hdvd
    rw [idealS, Ideal.mem_span_singleton', map_mul]
    exact ⟨AdjoinRoot.mk _ c, mul_comm _ _⟩

/-- **Lemma.** `t ∈ R_q^× ↔ ∀ j, t mod Φ_j ≠ 0`. -/
theorem isUnit_iff_crt (t : Rq q n) : IsUnit t ↔ ∀ j, crt F t j ≠ 0 := by
  rw [← MulEquiv.isUnit_map (crt F).toMulEquiv, Pi.isUnit_iff]
  simp only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, isUnit_iff_ne_zero]

/-- `R_q` is finite (coefficient embedding). -/
noncomputable instance fintypeRq : Fintype (Rq q n) :=
  Fintype.ofEquiv (Fin n → ZMod q)
    { toFun := ofCoeffs, invFun := coeff, left_inv := coeff_ofCoeffs, right_inv := ofCoeffs_coeff }

/-- `|R_q^×| = (q^{d_q} − 1)^{k_q}`. -/
theorem card_units : Fintype.card (Rq q n)ˣ = (q ^ F.d - 1) ^ F.k := by
  classical
  rw [Fintype.card_congr (Units.mapEquiv (crt F).toMulEquiv).toEquiv,
    Fintype.card_congr (MulEquiv.piUnits).toEquiv, Fintype.card_pi]
  simp [Fintype.card_units, card_K]

end FheSchemes.NTRU.Regularity
