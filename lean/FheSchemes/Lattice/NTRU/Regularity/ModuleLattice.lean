/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.PerpPerp
import FheSchemes.Common.NegacyclicAutNeg
import FheSchemes.Common.NegacyclicMulCoeff

/-!
# Random module q-ary lattices over the ideals of `R_q` ([SS11, §3.1], Lemma 3.1)

[SS11] = Stehlé–Steinfeld, "Making NTRU as secure as worst-case problems over ideal lattices",
ePrint 2013/004 (full version of EUROCRYPT 2011).

`R = ℤ[x]/(x^n+1)`, `R_q = R/qR` with `q` prime, and `Φ = x^n + 1 = ∏_{i ≤ k_q} Φ_i mod q`
(`Factorization`). [SS11, §3.1]: "The ideals of `R_q` are of the form
`I_S := (∏_{i∈S} Φ_i)·R_q`." For `a ∈ R_q^m`:

* `a^⊥(I_S) = {(t_1,…,t_m) ∈ R^m : ∀i, (t_i mod q) ∈ I_S and Σ t_i a_i = 0 mod q}`,
* `L(a, I_S) = {(t_1,…,t_m) ∈ R^m : ∃ s ∈ R_q, ∀ i, (t_i mod q) = a_i·s mod I_S}`.

Both contain `qR^m`, so they are q-ary lattices `L_H` (`Common/Gaussian/Qary`) for the subgroups
`aPerp a I_S` and `latA a I_S` of `R_q^m ≅ (ℤ/qℤ)^{mn}` (coefficient embedding, `flatEquiv`).
The dual of `L_H` is `(1/q)·L_{H^⊥}` (`perp`), so

**[SS11, Lemma 3.1].** `(a^⊥(I_S))^ = (1/q)·L(a⋆, I⋆_{S̄})`, with `a⋆_i = a_i(x⁻¹)`,

is the statement `perp (aPerp a I_S) = latA a⋆ I⋆_{S̄}` (`lemma3_1`).

The proof follows the paper: `⟨t, u⟩ = const(Σ t_i·u_i⋆)` (`dot_flat`, the matrix
interpretation of `⋆` in [SS11, §3.1]), the inclusion `L(a⋆, I⋆_{S̄}) ⊆ q·a^⊥(I_S)^` from
`⟨t,a⟩ = 0` and `I_S·I_{S̄} = 0`, and the reverse one by duality (`perp_perp`). For the
reverse one the paper says "it suffices to consider the elements of `L(a⋆, I⋆_S)`
corresponding to `s = 1`"; this only gives the constant coefficient of `Σ t_i a_i`. The proof
here uses all `s` (to get `Σ t_i a_i = 0`) and all `u ∈ (I⋆_{S̄})^m` with `s = 0` (to get
`t_i ∈ I_S`, via `ann(I_{S̄}) = I_S`).

* `coeff_mul_autNeg_zero` : `const(x·y⋆) = Σ_j x_j y_j`.
* `flatEquiv`, `dot_flat` : `R_q^m ≅ ℤ_q^{mn}`, `⟨t, u⟩ = Σ_i const(t_i u_i⋆)`.
* `aPerp`, `latA`, `perp_aPerp` : Lemma 3.1 for ideals `I, J` with `IJ = 0`, `ann J ⊆ I`.
* `Factorization`, `idealS`, `idealStar`, `lemma3_1`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n m : ℕ} [hq : Fact q.Prime] [NeZero n]

/-! ### The pairing `⟨t, u⟩ = const(t·u⋆)` -/

/-- **Lemma** ([SS11, §3.1], matrix interpretation of `a⋆`). `const(x·y(x⁻¹)) = Σ_j x_j y_j`. -/
theorem coeff_mul_autNeg_zero (x y : Rq q n) :
    coeff (x * autNeg y) 0 = ∑ j, coeff x j * coeff y j := by
  have hx : x * autNeg y = ofCoeffs (coeff x) * ofCoeffs (coeff (autNeg y)) := by simp
  rw [hx, ofCoeffs_mul, coeff_ofCoeffs, negConv_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_autNeg]
  by_cases hi : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi
    subst this
    simp [negSign]
  · have hni : ((-i : Fin n) : ℕ) ≠ 0 := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]; omega
    have hs : negSign (0 : Fin n) i = -1 := by
      unfold negSign; simp only [Fin.val_zero]; split_ifs <;> omega
    simp only [zero_sub, hni, ↓reduceIte, hs, neg_neg]
    push_cast; ring

/-- If `const(z·w⋆) = 0` for every `w`, then `z = 0`. -/
theorem eq_zero_of_coeff_mul_autNeg {z : Rq q n} (h : ∀ w, coeff (z * autNeg w) 0 = 0) :
    z = 0 := by
  apply coeff_injective
  funext j
  have := h (ofCoeffs (Pi.single j 1))
  rw [coeff_mul_autNeg_zero, coeff_ofCoeffs] at this
  simpa [Pi.single_apply] using this

/-! ### Coefficient embedding of `R_q^m` -/

/-- **Definition.** The coefficient embedding `R_q^m ≅ (ℤ/qℤ)^{mn}`, `(t_i)_i ↦ (t_{i,j})_{i,j}`. -/
noncomputable def flatEquiv (q n m : ℕ) [Fact q.Prime] [NeZero n] :
    (Fin m → Rq q n) ≃+ (Fin (m * n) → ZMod q) where
  toFun t k := coeff (t (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  invFun x i := ofCoeffs fun j => x (finProdFinEquiv (i, j))
  left_inv t := by funext i; simp
  right_inv x := by
    funext k; simp only [coeff_ofCoeffs]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' t u := by funext k; simp

lemma flatEquiv_apply (t : Fin m → Rq q n) (k : Fin (m * n)) :
    flatEquiv q n m t k = coeff (t (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

/-- **Lemma.** `⟨t, u⟩ = Σ_i const(t_i·u_i⋆)` on `R_q^m`. -/
theorem dot_flat (t u : Fin m → Rq q n) :
    dot (flatEquiv q n m t) (flatEquiv q n m u) = ∑ i, coeff (t i * autNeg (u i)) 0 := by
  simp only [dot, flatEquiv_apply, coeff_mul_autNeg_zero]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => rfl

/-- **Definition.** The q-ary subgroup of `(ℤ/qℤ)^{mn}` of a subgroup of `R_q^m`. -/
noncomputable def toFlat (H : AddSubgroup (Fin m → Rq q n)) :
    AddSubgroup (Fin (m * n) → ZMod q) :=
  H.map (flatEquiv q n m).toAddMonoidHom

lemma mem_toFlat {H : AddSubgroup (Fin m → Rq q n)} {x : Fin (m * n) → ZMod q} :
    x ∈ toFlat H ↔ (flatEquiv q n m).symm x ∈ H :=
  AddSubgroup.mem_map_equiv

/-! ### The modules `a^⊥(I)` and `L(a, I)` -/

/-- **Definition** ([SS11, §3.1]). `a^⊥(I) mod q = {t ∈ R_q^m : ∀ i, t_i ∈ I, Σ t_i a_i = 0}`. -/
def aPerp (a : Fin m → Rq q n) (I : Ideal (Rq q n)) : AddSubgroup (Fin m → Rq q n) where
  carrier := {t | (∀ i, t i ∈ I) ∧ ∑ i, t i * a i = 0}
  add_mem' {t u} ht hu := ⟨fun i => I.add_mem (ht.1 i) (hu.1 i), by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ht.2, hu.2, add_zero]⟩
  zero_mem' := ⟨fun _ => I.zero_mem, by simp⟩
  neg_mem' {t} ht := ⟨fun i => I.neg_mem (ht.1 i), by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ht.2, neg_zero]⟩

/-- **Definition** ([SS11, §3.1]). `L(a, I) mod q = {t ∈ R_q^m : ∃ s, ∀ i, t_i = a_i s mod I}`. -/
def latA (a : Fin m → Rq q n) (I : Ideal (Rq q n)) : AddSubgroup (Fin m → Rq q n) where
  carrier := {t | ∃ s, ∀ i, t i - a i * s ∈ I}
  add_mem' {t u} := fun ⟨s, hs⟩ ⟨s', hs'⟩ => ⟨s + s', fun i => by
    have := I.add_mem (hs i) (hs' i)
    rw [Pi.add_apply]; convert this using 1; ring⟩
  zero_mem' := ⟨0, fun i => by simp⟩
  neg_mem' {t} := fun ⟨s, hs⟩ => ⟨-s, fun i => by
    have := I.neg_mem (hs i)
    rw [Pi.neg_apply]; convert this using 1; ring⟩

/-- **Theorem** (Lemma 3.1 for any ideals `I, J` with `I·J = 0` and `ann(J) ⊆ I`).
`perp (a^⊥(I)) = L(a⋆, J⋆)`, where `J⋆ = {y : y⋆ ∈ J}`. -/
theorem perp_aPerp (a : Fin m → Rq q n) (I J : Ideal (Rq q n))
    (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y = 0) (hann : ∀ t, (∀ y ∈ J, t * y = 0) → t ∈ I) :
    perp (toFlat (aPerp a I)) = toFlat (latA (fun i => autNeg (a i)) (J.comap autNeg)) := by
  set e := flatEquiv q n m
  have hsum : ∀ t u : Fin m → Rq q n,
      ∑ i, coeff (t i * autNeg (u i)) 0 = coeff (∑ i, t i * autNeg (u i)) 0 := by
    intro t u; rw [map_sum, Finset.sum_apply]
  apply le_antisymm
  · -- `perp (a^⊥(I)) ⊆ L(a⋆, J⋆)`, by duality from `perp L(a⋆, J⋆) ⊆ a^⊥(I)`.
    rw [perp_le_iff]
    intro x hx
    rw [mem_toFlat]
    set t := e.symm x
    have hxt : x = e t := (e.apply_symm_apply x).symm
    have hpair : ∀ u ∈ latA (fun i => autNeg (a i)) (J.comap autNeg),
        coeff (∑ i, t i * autNeg (u i)) 0 = 0 := by
      intro u hu
      have := hx (e u) (mem_toFlat.mpr (by rw [e.symm_apply_apply]; exact hu))
      rw [hxt, dot_comm, dot_flat, hsum] at this
      exact this
    refine ⟨fun i => hann _ fun y hy => eq_zero_of_coeff_mul_autNeg fun w => ?_, ?_⟩
    · -- `t_i ∈ I`: pair with `u = (0, …, (y w⋆)⋆, …, 0)`, `s = 0`.
      have hu : Pi.single i (autNeg (y * autNeg w)) ∈
          latA (fun i => autNeg (a i)) (J.comap autNeg) := ⟨0, fun k => by
        rw [mul_zero, sub_zero, Ideal.mem_comap]
        by_cases hk : k = i
        · subst hk; rw [Pi.single_eq_same, autNeg_autNeg]; exact J.mul_mem_right _ hy
        · rw [Pi.single_eq_of_ne hk, map_zero]; exact J.zero_mem⟩
      have := hpair _ hu
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, mul_zero])
        (by simp), Pi.single_eq_same, autNeg_autNeg, ← mul_assoc] at this
      exact this
    · -- `Σ t_i a_i = 0`: pair with `u = a⋆·w`, all `w`.
      refine eq_zero_of_coeff_mul_autNeg fun w => ?_
      have hu : (fun i => autNeg (a i) * w) ∈ latA (fun i => autNeg (a i)) (J.comap autNeg) :=
        ⟨w, fun k => by simp⟩
      have := hpair _ hu
      simp only [map_mul, autNeg_autNeg, ← mul_assoc] at this
      rwa [Finset.sum_mul]
  · -- `L(a⋆, J⋆) ⊆ perp (a^⊥(I))`: `Σ t_i u_i⋆ = s⋆·Σ t_i a_i + Σ t_i b_i⋆ = 0`.
    intro x hx h hh
    rw [mem_toFlat] at hx hh
    obtain ⟨s, hs⟩ := hx
    obtain ⟨ht, hta⟩ := hh
    rw [← e.apply_symm_apply h, ← e.apply_symm_apply x, dot_flat, hsum]
    set t := e.symm h
    set u := e.symm x
    have hb : ∀ i, t i * autNeg (u i - autNeg (a i) * s) = 0 := fun i =>
      hIJ _ (ht i) _ (Ideal.mem_comap.mp (hs i))
    have : ∑ i, t i * autNeg (u i) = (∑ i, t i * a i) * autNeg s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hb i
      rw [map_sub, map_mul, autNeg_autNeg, mul_sub, sub_eq_zero] at this
      rw [this]; ring
    rw [this, hta, zero_mul, map_zero, Pi.zero_apply]

/-! ### The ideals `I_S` of `R_q` -/

/-- **Definition** ([SS11, §3.1]). `x^n + 1 = ∏_{i ≤ k_q} Φ_i mod q`, a product of distinct
monic irreducible factors of common degree `d_q = n/k_q`. -/
structure Factorization (q n : ℕ) [Fact q.Prime] where
  /-- the number `k_q` of factors -/
  k : ℕ
  /-- the factors `Φ_1, …, Φ_{k_q}` -/
  Φ : Fin k → (ZMod q)[X]
  monic : ∀ i, (Φ i).Monic
  irreducible : ∀ i, Irreducible (Φ i)
  injective : Function.Injective Φ
  /-- `d_q · k_q = n` -/
  natDegree_mul : ∀ i, (Φ i).natDegree * k = n
  prod_eq : ∏ i, Φ i = X ^ n + C 1

variable (F : Factorization q n)

/-- **Definition.** `Φ_S = ∏_{i ∈ S} Φ_i`. -/
noncomputable def ΦS (S : Finset (Fin F.k)) : (ZMod q)[X] := ∏ i ∈ S, F.Φ i

omit [NeZero n] in
lemma ΦS_monic (S : Finset (Fin F.k)) : (ΦS F S).Monic :=
  monic_prod_of_monic _ _ fun i _ => F.monic i

omit [NeZero n] in
lemma ΦS_mul_compl (S : Finset (Fin F.k)) : ΦS F S * ΦS F Sᶜ = negacyclicPoly (ZMod q) n := by
  rw [ΦS, ΦS, Finset.prod_mul_prod_compl, F.prod_eq, negacyclicPoly]

/-- **Definition** ([SS11, §3.1]). `I_S = (∏_{i∈S} Φ_i)·R_q`. -/
noncomputable def idealS (S : Finset (Fin F.k)) : Ideal (Rq q n) :=
  Ideal.span {AdjoinRoot.mk _ (ΦS F S)}

/-- **Definition** ([SS11, §3.1]). `I⋆_S = (∏_{i∈S} Φ_i⋆)·R_q`. -/
noncomputable def idealStar (S : Finset (Fin F.k)) : Ideal (Rq q n) :=
  Ideal.span {autNeg (AdjoinRoot.mk _ (ΦS F S))}

/-- `I⋆_S = {y : y⋆ ∈ I_S}`. -/
theorem idealStar_eq_comap (S : Finset (Fin F.k)) :
    idealStar F S = (idealS F S).comap autNeg := by
  ext y
  rw [idealStar, Ideal.mem_comap, idealS, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨autNeg r, by rw [map_mul, autNeg_autNeg]⟩
  · rintro ⟨r, hr⟩
    exact ⟨autNeg r, by rw [← map_mul, hr, autNeg_autNeg]⟩

omit [NeZero n] in
/-- `I_S · I_{S̄} = 0`, since `Φ_S Φ_{S̄} = x^n + 1`. -/
theorem idealS_mul_compl {S : Finset (Fin F.k)} {x y : Rq q n} (hx : x ∈ idealS F S)
    (hy : y ∈ idealS F Sᶜ) : x * y = 0 := by
  rw [idealS, Ideal.mem_span_singleton'] at hx hy
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨r', rfl⟩ := hy
  have : AdjoinRoot.mk (negacyclicPoly (ZMod q) n) (ΦS F S * ΦS F Sᶜ) = 0 := by
    rw [ΦS_mul_compl]; exact AdjoinRoot.mk_self
  rw [map_mul] at this
  calc r * AdjoinRoot.mk _ (ΦS F S) * (r' * AdjoinRoot.mk _ (ΦS F Sᶜ))
      = r * r' * (AdjoinRoot.mk _ (ΦS F S) * AdjoinRoot.mk _ (ΦS F Sᶜ)) := by ring
    _ = 0 := by rw [this, mul_zero]

omit [NeZero n] in
/-- `ann(I_{S̄}) ⊆ I_S`: `t·Φ_{S̄} = 0` in `R_q` forces `Φ_S | t`. -/
theorem mem_idealS_of_ann {S : Finset (Fin F.k)} (t : Rq q n)
    (ht : ∀ y ∈ idealS F Sᶜ, t * y = 0) : t ∈ idealS F S := by
  have h := ht _ (Ideal.subset_span rfl)
  induction t using AdjoinRoot.induction_on with
  | ih T =>
    rw [← map_mul, AdjoinRoot.mk_eq_zero, ← ΦS_mul_compl] at h
    have hne : ΦS F Sᶜ ≠ 0 := (ΦS_monic F _).ne_zero
    obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_right hne).mp h
    rw [idealS, Ideal.mem_span_singleton']
    exact ⟨AdjoinRoot.mk _ c, by rw [hc, map_mul, mul_comm]⟩

/-- **Lemma 3.1** ([SS11]). `(a^⊥(I_S))^ = (1/q)·L(a⋆, I⋆_{S̄})`: in q-ary form,
`perp (a^⊥(I_S) mod q) = L(a⋆, I⋆_{S̄}) mod q`. -/
theorem lemma3_1 (S : Finset (Fin F.k)) (a : Fin m → Rq q n) :
    perp (toFlat (aPerp a (idealS F S))) =
      toFlat (latA (fun i => autNeg (a i)) (idealStar F Sᶜ)) := by
  rw [idealStar_eq_comap]
  exact perp_aPerp a _ _ (fun x hx y hy => idealS_mul_compl F hx hy)
    (fun t ht => mem_idealS_of_ann F t ht)

end FheSchemes.NTRU.Regularity
