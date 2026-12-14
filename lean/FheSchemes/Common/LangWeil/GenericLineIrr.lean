import FheSchemes.Common.LangWeil.GenericLine

/-!
# Irreducibility and separability of the generic line restriction

[Kal95, Lemmas 3–4] / [CM06, §3, condition (9)].

* `irreducible_gLine`: `Λ = f(X + V₁, W₂X + V₂, …)` is irreducible in `L[V, W][X]`: it is the
  image of `f(V)` under the automorphism `V₁ ↦ X + V₁`, `V_i ↦ W_iX + V_i` of `L[X, V, W]`.
* `derivative_gLine_ne_zero`: `Λ' ≠ 0` over an algebraically closed field. At `X = 0`,
  `Λ'(0) = (∂₁f)(V) + ∑ᵢ Wᵢ (∂ᵢf)(V)`; if it vanished then every `∂ᵢf = 0`, which is
  impossible for an irreducible `f` (`exists_pderiv_ne_zero`).
-/

namespace FheSchemes.LangWeil

open Polynomial

variable {L : Type*} [Field L] {r : ℕ}

/-- An irreducible constant stays irreducible in a multivariate polynomial ring. -/
lemma irreducible_C_mv {R S : Type*} [CommRing R] [IsDomain R] {a : R} (ha : Irreducible a) :
    Irreducible (MvPolynomial.C a : MvPolynomial S R) := by
  classical
  refine ⟨fun hu ↦ ha.not_isUnit ?_, fun b c hbc ↦ ?_⟩
  · have := hu.map (MvPolynomial.constantCoeff (R := R) (σ := S))
    simpa using this
  · have hb0 : b ≠ 0 := by rintro rfl; rw [zero_mul] at hbc; exact ha.ne_zero (by simpa using hbc)
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hbc; exact ha.ne_zero (by simpa using hbc)
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hb0 hc0
    rw [← hbc, MvPolynomial.totalDegree_C] at hdeg
    have hb := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := b)).mp (by omega)
    have hc := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := c)).mp (by omega)
    rw [hb, hc, ← map_mul] at hbc
    have hbc' := MvPolynomial.C_injective S R hbc
    rcases ha.isUnit_or_isUnit hbc' with h | h
    · left; rw [hb]; exact h.map _
    · right; rw [hc]; exact h.map _

/-- Variables of `L[X, V, W]`: `none` is `X`. -/
abbrev GB (r : ℕ) (L : Type*) [Field L] : Type _ := MvPolynomial (Option (GV r)) L

/-- The substitution `V₁ ↦ X + V₁`, `V_i ↦ W_iX + V_i`. -/
noncomputable def gB : Option (GV r) → GB r L
  | none => MvPolynomial.X none
  | some (Sum.inl i) => Fin.cases (MvPolynomial.X none + MvPolynomial.X (some (Sum.inl 0)))
      (fun k ↦ MvPolynomial.X (some (Sum.inr k)) * MvPolynomial.X none +
        MvPolynomial.X (some (Sum.inl k.succ))) i
  | some (Sum.inr k) => MvPolynomial.X (some (Sum.inr k))

/-- Its inverse `V₁ ↦ V₁ − X`, `V_i ↦ V_i − W_iX`. -/
noncomputable def gBinv : Option (GV r) → GB r L
  | none => MvPolynomial.X none
  | some (Sum.inl i) => Fin.cases (MvPolynomial.X (some (Sum.inl 0)) - MvPolynomial.X none)
      (fun k ↦ MvPolynomial.X (some (Sum.inl k.succ)) -
        MvPolynomial.X (some (Sum.inr k)) * MvPolynomial.X none) i
  | some (Sum.inr k) => MvPolynomial.X (some (Sum.inr k))

/-- The automorphism of `L[X, V, W]`. -/
noncomputable def gSubst : GB r L ≃ₐ[L] GB r L :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval gB) (MvPolynomial.aeval gBinv)
    (by
      refine MvPolynomial.algHom_ext fun x ↦ ?_
      rcases x with _ | i | k
      · simp [gB, gBinv]
      · refine Fin.cases ?_ (fun i ↦ ?_) i
        · simp [gB, gBinv]
        · simp [gB, gBinv]
      · simp [gB, gBinv])
    (by
      refine MvPolynomial.algHom_ext fun x ↦ ?_
      rcases x with _ | i | k
      · simp [gB, gBinv]
      · refine Fin.cases ?_ (fun i ↦ ?_) i
        · simp [gB, gBinv]
        · simp [gB, gBinv]
      · simp [gB, gBinv])

lemma gLine_eq_subst (f : MvPolynomial (Fin (r + 1)) L) :
    gLine f = MvPolynomial.optionEquivLeft L (GV r)
      (gSubst (MvPolynomial.rename (fun i ↦ some (Sum.inl i)) f)) := by
  have : ((MvPolynomial.optionEquivLeft L (GV r)).toAlgHom.comp
      ((gSubst (r := r) (L := L)).toAlgHom.comp (MvPolynomial.rename fun i ↦ some (Sum.inl i)))) =
      MvPolynomial.aeval gLineGen := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [gSubst, gB, gLineGen, MvPolynomial.optionEquivLeft_X_some,
        MvPolynomial.optionEquivLeft_X_none]
    · simp [gSubst, gB, gLineGen, MvPolynomial.optionEquivLeft_X_some,
        MvPolynomial.optionEquivLeft_X_none]
  exact (congrArg (fun φ ↦ φ f) this).symm

/-- Reordering the variables of `L[X, V, W]` to put `V` last. -/
def gReorder : Option (GV r) ≃ Option (Fin r) ⊕ Fin (r + 1) where
  toFun
    | none => Sum.inl none
    | some (Sum.inl i) => Sum.inr i
    | some (Sum.inr k) => Sum.inl (some k)
  invFun
    | Sum.inl none => none
    | Sum.inl (some k) => some (Sum.inr k)
    | Sum.inr i => some (Sum.inl i)
  left_inv x := by rcases x with _ | i | k <;> rfl
  right_inv x := by rcases x with (_ | k) | i <;> rfl

/-- **[Kal95, Lemma 5]-type statement for lines**: `Λ` is irreducible. -/
theorem irreducible_gLine {f : MvPolynomial (Fin (r + 1)) L} (hf : Irreducible f) :
    Irreducible (gLine f) := by
  set x := MvPolynomial.rename (fun i ↦ some (Sum.inl i)) f with hx
  have h1 : MvPolynomial.sumAlgEquiv L (Option (Fin r)) (Fin (r + 1))
      (MvPolynomial.renameEquiv L (gReorder (r := r)) x) = MvPolynomial.C f := by
    have h := DFunLike.congr_fun
      (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := L) (S₁ := Option (Fin r)) (S₂ := Fin (r + 1))) f
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq] at h
    rw [← h, hx, show MvPolynomial.renameEquiv L (gReorder (r := r)) _ =
      MvPolynomial.rename (gReorder (r := r)) _ from rfl, MvPolynomial.rename_rename]
    rfl
  have h2 : Irreducible x := by
    have h3 : Irreducible (MvPolynomial.sumAlgEquiv L (Option (Fin r)) (Fin (r + 1))
        (MvPolynomial.renameEquiv L (gReorder (r := r)) x)) := by
      rw [h1]; exact irreducible_C_mv hf
    exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv L (gReorder (r := r))).toMulEquiv).mp
      ((MulEquiv.irreducible_iff (MvPolynomial.sumAlgEquiv L (Option (Fin r))
        (Fin (r + 1))).toMulEquiv).mp h3)
  rw [gLine_eq_subst]
  exact (MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft L (GV r)).toMulEquiv).mpr
    ((MulEquiv.irreducible_iff (gSubst (r := r) (L := L)).toMulEquiv).mpr h2)

/-! ### The derivative -/

/-- **Chain rule** for `d/dX` of `f(g₁(X), …, g_n(X))`. -/
theorem derivative_aeval {ι R : Type*} [Fintype ι] [CommRing R] [Algebra L R]
    (g : ι → Polynomial R) (f : MvPolynomial ι L) :
    derivative (MvPolynomial.aeval g f) =
      ∑ i, MvPolynomial.aeval g (MvPolynomial.pderiv i f) * derivative (g i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, derivative_mul, hp]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [MvPolynomial.aeval_X]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply]

lemma pderiv_inr_rename_inl (j : Fin r) (h : MvPolynomial (Fin (r + 1)) L) :
    MvPolynomial.pderiv (Sum.inr j : GV r) (MvPolynomial.rename Sum.inl h) = 0 := by
  classical
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.pderiv_X]

/-- **[Kal95, Lemma 4]**: `Λ' ≠ 0` (char `p` included). -/
theorem derivative_gLine_ne_zero [IsAlgClosed L] {f : MvPolynomial (Fin (r + 1)) L}
    (hf : Irreducible f) : derivative (gLine f) ≠ 0 := by
  classical
  intro h0
  have hev : ∀ h : MvPolynomial (Fin (r + 1)) L,
      (MvPolynomial.aeval (gLineGen (L := L) (r := r)) h).eval 0 =
        MvPolynomial.rename Sum.inl h := by
    intro h
    have key := map_aeval_of_comm (Polynomial.evalRingHom (0 : GA r L))
      (fun c ↦ by simp [Polynomial.algebraMap_apply]) (gLineGen (L := L) (r := r)) h
    have hg : ⇑(Polynomial.evalRingHom (0 : GA r L)) ∘ gLineGen (L := L) (r := r) =
        fun i ↦ MvPolynomial.X (Sum.inl i) := by
      funext i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp [gLineGen]
      · simp [gLineGen]
    rw [← coe_evalRingHom, key, hg]
    clear key hg
    induction h using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have hE := congrArg (Polynomial.eval 0) h0
  rw [gLine, derivative_aeval, eval_finsetSum, Fin.sum_univ_succ] at hE
  simp only [eval_mul, hev, gLineGen, Fin.cases_zero, Fin.cases_succ, derivative_add,
    derivative_X, derivative_C, derivative_mul, zero_mul, zero_add, add_zero, mul_one,
    eval_C, eval_zero] at hE
  -- `∂_{i+1} f = 0` by differentiating in `W_i`
  have hsucc : ∀ j : Fin r, MvPolynomial.pderiv j.succ f = 0 := by
    intro j
    have h1 := congrArg (MvPolynomial.pderiv (Sum.inr j : GV r)) hE
    simp only [map_add, map_sum, Derivation.leibniz, pderiv_inr_rename_inl, smul_eq_mul,
      mul_zero, add_zero, zero_add, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inr.injEq,
      mul_ite, mul_one, Finset.mem_univ, if_true, map_zero] at h1
    have h1' : MvPolynomial.rename (Sum.inl : Fin (r + 1) → GV r) (MvPolynomial.pderiv j.succ f) = 0 := by
      simpa using h1
    exact MvPolynomial.rename_injective _ Sum.inl_injective (by rw [h1', map_zero])
  have h0' : MvPolynomial.pderiv 0 f = 0 := by
    simp only [hsucc, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at hE
    exact MvPolynomial.rename_injective _ Sum.inl_injective (by rw [hE, map_zero])
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero hf
  refine hi (Fin.cases h0' (fun j ↦ hsucc j) i)

end FheSchemes.LangWeil
