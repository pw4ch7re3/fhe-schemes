/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMod3
import FheSchemes.Common.NegacyclicMul

/-!
# Invertibility of the decomposed accumulators  ([DM15, §5.2, proof of Fact 12])

DM15 assume `Q = B_g^{d_g}` with `B_g` a power of `3` ([DM15, §5.1]) and decompose
`u⁻¹ ACC = ∑_j B_g^{j−1} D_j` with `D_j` having coefficients in `{(1−B_g)/2, …, (B_g−1)/2}`
(`R[B_g]`). In the proof of Fact 12 they show by induction on `ℓ` that, if the `C^{(i)}` are
uniform:

1. "for `1 ≤ i ≤ ℓ`, the `D^{(i)}`'s follow independent uniform distributions in
   `R[B_g]^{2d_g×2d_g}`" (`ACC^{(ℓ)} = D^{(ℓ−1)} · C^{(ℓ)}` is uniform when `D^{(ℓ−1)}` is invertible,
   and "the decomposition step is a bijective map `R_Q^{2d_g×2} → R[B_g]^{2d_g×2d_g}`");
2. "for `0 ≤ i ≤ ℓ`, `D^{(i)}` is invertible with overwhelming probability" — "The implication
   1. ⇒ 2. follows from Lemma 4. Indeed the uniform distribution over `R[B_g]` is still a uniform
   distribution when taken mod 3 since 3 divides `B_g`".

Here, with `B = 3^b`, `Q = B^{d_g}`, `N = 2^K`, `n` columns (`n = 2` in DM15) and rows/columns
of `D` indexed by `ι = Fin d_g × Fin n`:

* `recomb_bijective` : balanced base-`B` digits `(d_j) ↦ ∑_j d_j B^j` are a bijection
  `ℤ_B^{d_g} → ℤ_Q`; `decEquiv` lifts it to matrices (`dec` is the decomposition, `recombMat`
  its inverse `D ↦ ∑_j B^j D_j`).
* `step_bijective` : for `D` invertible over `R_Q` and `u ∈ ℤ_Q^×`,
  `C ↦ D' = dec(u⁻¹ · D · C)` is a bijection (item 1, one step).
* `card_not_isUnit_digits_mul_le` : item 1 ⇒ 2 for one matrix: a uniform `D ∈ R[B]^{ι×ι}` is
  singular over `R_Q` with probability `≤ 2/(3^{N/2} − 1)` ([DM15, Lemma 4]).
* `card_badSeq_mul_le` : the induction: for uniform `C^{(1)}, …, C^{(ℓ)}` and an invertible
  `D^{(0)}`, `Pr[∃ i ≤ ℓ, D^{(i)} singular] ≤ 2ℓ/(3^{N/2} − 1)`.
* `monoDiag`, `isUnit_toRQ_monoDiag`, `dec_monomial_gadget` : "`D^{(0)} = Y^{v_0} · I_{2d_g}` is
  invertible" — the decomposition of `u⁻¹ · (u Y^{v_0} G) = ±X^w G` is `±X^w · I`, a unit.
-/

namespace FheSchemes.DM15

open NegacyclicRing
open scoped Classical

/-! ### Balanced base-`B` digits -/

section Digits

variable {b : ℕ}

theorem three_pow_odd (b : ℕ) : (3 ^ b) / 2 * 2 + 1 = 3 ^ b := by
  have := Nat.odd_iff.1 (Odd.pow (by decide : Odd 3) : Odd (3 ^ b))
  omega

/-- Integer value of a digit vector: `∑_j d_j B^j` with the balanced lifts `d_j ∈ [−(B−1)/2, (B−1)/2]`. -/
def digitSum : ∀ dg : ℕ, (Fin dg → ZMod (3 ^ b)) → ℤ
  | 0, _ => 0
  | dg + 1, d => (d 0).valMinAbs + 3 ^ b * digitSum dg (Fin.tail d)

theorem digitSum_eq (dg : ℕ) (d : Fin dg → ZMod (3 ^ b)) :
    digitSum dg d = ∑ j : Fin dg, (d j).valMinAbs * (3 ^ b : ℤ) ^ (j : ℕ) := by
  induction dg with
  | zero => simp [digitSum]
  | succ dg ih =>
    rw [digitSum, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem two_mul_abs_digitSum_le (dg : ℕ) (d : Fin dg → ZMod (3 ^ b)) :
    2 * |digitSum dg d| ≤ (3 ^ b : ℤ) ^ dg - 1 := by
  induction dg with
  | zero => simp [digitSum]
  | succ dg ih =>
    rw [digitSum]
    have h0 : 2 * |(d 0).valMinAbs| ≤ (3 : ℤ) ^ b - 1 := by
      have := ZMod.natAbs_valMinAbs_le (d 0)
      have h2 := three_pow_odd b
      rw [Int.abs_eq_natAbs]
      have : ((d 0).valMinAbs.natAbs : ℤ) ≤ ((3 ^ b / 2 : ℕ) : ℤ) := by exact_mod_cast this
      have h3 : ((3 ^ b / 2 : ℕ) : ℤ) * 2 + 1 = (3 : ℤ) ^ b := by exact_mod_cast h2
      linarith
    have h1 := ih (Fin.tail d)
    have hB : (0 : ℤ) ≤ 3 ^ b := by positivity
    calc 2 * |(d 0).valMinAbs + 3 ^ b * digitSum dg (Fin.tail d)|
        ≤ 2 * |(d 0).valMinAbs| + 3 ^ b * (2 * |digitSum dg (Fin.tail d)|) := by
          rw [mul_left_comm]
          have := abs_add_le ((d 0).valMinAbs) (3 ^ b * digitSum dg (Fin.tail d))
          rw [abs_mul, abs_of_nonneg hB] at this
          linarith
      _ ≤ ((3 : ℤ) ^ b - 1) + 3 ^ b * ((3 ^ b : ℤ) ^ dg - 1) := by gcongr
      _ = (3 ^ b : ℤ) ^ (dg + 1) - 1 := by ring

theorem digitSum_injective (dg : ℕ) : Function.Injective (digitSum (b := b) dg) := by
  induction dg with
  | zero => intro d d' _; funext j; exact j.elim0
  | succ dg ih =>
    intro d d' h
    rw [digitSum, digitSum] at h
    have h0 : d 0 = d' 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod (3 ^ b))) h
      simp only [Int.cast_add, Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_pow] at this
      have h3 : (3 : ZMod (3 ^ b)) ^ b = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ b)
      simpa [h3] using this
    rw [h0, add_right_inj] at h
    have ht : Fin.tail d = Fin.tail d' :=
      ih (mul_left_cancel₀ (by positivity) h)
    funext j
    refine Fin.cases h0 (fun i => ?_) j
    exact congrFun ht i

/-- **Definition.** Recombination `(d_j) ↦ ∑_j d_j B^j ∈ ℤ_Q`, `Q = B^{d_g} = 3^{b d_g}`. -/
def recomb (dg : ℕ) (d : Fin dg → ZMod (3 ^ b)) : ZMod (3 ^ (b * dg)) := (digitSum dg d : ℤ)

/-- **Theorem** ([DM15, §5.2]: "the decomposition step is a bijective map"). -/
theorem recomb_bijective (dg : ℕ) : Function.Bijective (recomb (b := b) dg) := by
  have hQ : NeZero (3 ^ (b * dg)) := ⟨by positivity⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun d d' h => digitSum_injective dg ?_, ?_⟩
  · have hdvd : ((3 ^ (b * dg) : ℕ) : ℤ) ∣ digitSum dg d - digitSum dg d' :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
    have h1 := two_mul_abs_digitSum_le dg d
    have h2 := two_mul_abs_digitSum_le dg d'
    have hlt : |digitSum dg d - digitSum dg d'| < ((3 ^ (b * dg) : ℕ) : ℤ) := by
      have := abs_sub (digitSum dg d) (digitSum dg d')
      push_cast
      rw [pow_mul]
      linarith
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hlt)
  · simp [pow_mul]

/-- The bijection of `recomb_bijective`. -/
noncomputable def recombEquiv (dg : ℕ) : (Fin dg → ZMod (3 ^ b)) ≃ ZMod (3 ^ (b * dg)) :=
  Equiv.ofBijective _ (recomb_bijective dg)

end Digits

/-! ### Decomposition of accumulators -/

/-- `R_Q` is finite: it is in bijection with its coefficient vectors `ℤ_Q^N`. -/
@[reducible] noncomputable def fintypeRq {Q N : ℕ} [NeZero N] [Fact (1 < Q)] : Fintype (Rq Q N) :=
  Fintype.ofEquiv (Fin N → ZMod Q)
    { toFun := ofCoeffs, invFun := coeff, left_inv := coeff_ofCoeffs, right_inv := ofCoeffs_coeff }

section Matrices

variable {b dg n N : ℕ} [NeZero N]

/-- Digit matrices `D = [D_1 … D_{d_g}] ∈ R[B]^{ι×ι}`, `ι = Fin d_g × Fin n`; column `(j, c)` is
column `c` of `D_{j+1}`. -/
abbrev Dig (b dg n N : ℕ) := Matrix (Fin dg × Fin n) (Fin dg × Fin n) (Fin N → ZMod (3 ^ b))

/-- Accumulators `ACC ∈ R_Q^{ι×n}`, `Q = 3^{b d_g}`. -/
abbrev Acc (b dg n N : ℕ) := Matrix (Fin dg × Fin n) (Fin n) (Rq (3 ^ (b * dg)) N)

/-- **Definition.** `D ↦ ∑_j B^j D_j` (coefficientwise `recomb`). -/
noncomputable def recombMat (D : Dig b dg n N) : Acc b dg n N :=
  fun r c => ofCoeffs fun t => recomb dg (fun j => D r (j, c) t)

/-- **Definition** ([DM15, §5.1] `Incr`, first line). The balanced base-`B` decomposition
`A = ∑_j B^j D_j` with digit coefficients. -/
noncomputable def dec (A : Acc b dg n N) : Dig b dg n N :=
  fun r jc t => (recombEquiv dg).symm (coeff (A r jc.2) t) jc.1

variable [Fact (1 < 3 ^ (b * dg))]

theorem recombMat_dec (A : Acc b dg n N) : recombMat (dec A) = A := by
  ext r c : 2
  simp only [recombMat, dec]
  conv_rhs => rw [← ofCoeffs_coeff (A r c)]
  congr 1
  funext t
  exact (recombEquiv dg).apply_symm_apply _

theorem dec_recombMat (D : Dig b dg n N) : dec (recombMat D) = D := by
  ext r ⟨j, c⟩ t
  simp only [dec, recombMat, coeff_ofCoeffs]
  exact congrFun ((recombEquiv dg).symm_apply_apply (fun j => D r (j, c) t)) j

/-- The decomposition as an equivalence `R_Q^{ι×n} ≃ R[B]^{ι×ι}`. -/
noncomputable def decEquiv : Acc b dg n N ≃ Dig b dg n N where
  toFun := dec
  invFun := recombMat
  left_inv := recombMat_dec
  right_inv := dec_recombMat

/-- **Definition.** The digit matrix as a matrix over `R_Q` (`R[B] ⊂ R`, reduced mod `Q`). -/
noncomputable def toRQ (D : Dig b dg n N) :
    Matrix (Fin dg × Fin n) (Fin dg × Fin n) (Rq (3 ^ (b * dg)) N) :=
  D.map fun v => ofCoeffs fun t => (((v t).valMinAbs : ℤ) : ZMod (3 ^ (b * dg)))

/-- **Definition** ([DM15, §5.1] `ACC ←⁺ C`, on decomposed accumulators). Given
`D^{(i−1)} = dec(u⁻¹ ACC^{(i−1)})`, the next accumulator is `ACC^{(i)} = D^{(i−1)} · C^{(i)}` and
`D^{(i)} = dec(u⁻¹ ACC^{(i)})`. -/
noncomputable def step (u : (ZMod (3 ^ (b * dg)))ˣ) (D : Dig b dg n N) (C : Acc b dg n N) :
    Dig b dg n N :=
  dec (((u⁻¹ : (ZMod (3 ^ (b * dg)))ˣ) : ZMod (3 ^ (b * dg))) • (toRQ D * C))

/-- **Theorem** ([DM15, proof of Fact 12], item 1, one step). If `D^{(i−1)}` is invertible, then
`C^{(i)} ↦ D^{(i)}` is a bijection, so a uniform `C^{(i)}` gives a uniform `D^{(i)}`. -/
theorem step_bijective (u : (ZMod (3 ^ (b * dg)))ˣ) {D : Dig b dg n N} (hD : IsUnit (toRQ D)) :
    Function.Bijective (step u D) := by
  have hdet : IsUnit (toRQ D).det := (Matrix.isUnit_iff_isUnit_det _).1 hD
  set M := toRQ D
  set w : ZMod (3 ^ (b * dg)) := ((u⁻¹ : (ZMod (3 ^ (b * dg)))ˣ) : ZMod (3 ^ (b * dg)))
  set w' : ZMod (3 ^ (b * dg)) := ((u : (ZMod (3 ^ (b * dg)))ˣ) : ZMod (3 ^ (b * dg)))
  have hw : w' * w = 1 := u.mul_inv
  have hw' : w * w' = 1 := u.inv_mul
  have he : step u D = decEquiv ∘ fun C => w • (M * C) := rfl
  rw [he]
  refine decEquiv.bijective.comp ?_
  refine Function.bijective_iff_has_inverse.2 ⟨fun A => M⁻¹ * (w' • A), fun C => ?_, fun A => ?_⟩
  · simp only
    rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, hw, one_smul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  · simp only
    rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, hw', one_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end Matrices

/-! ### [DM15, Lemma 4] for digit matrices -/

section Lemma4

theorem card_filter_comp_bijective {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a => P (f a)).card = (Finset.univ.filter P).card := by
  rw [← Finset.card_map ⟨f, hf.1⟩]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hy; obtain ⟨a, rfl⟩ := hf.2 y; exact ⟨a, hy, rfl⟩

variable {b dg n K : ℕ}

/-- **Theorem** ([DM15, Lemma 4] applied in the proof of Fact 12: "the uniform distribution over
`R[B_g]` is still a uniform distribution when taken mod 3 since 3 divides `B_g`"). A uniformly
random digit matrix `D ∈ R[B]^{ι×ι}` is singular over `R_Q` with probability
`≤ 2/(3^{N/2} − 1)`. -/
theorem card_not_isUnit_digits_mul_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hdg : 1 ≤ dg) :
    ((Finset.univ.filter fun D : Dig b dg n (2 ^ K) => ¬ IsUnit (toRQ D)).card : ℝ) *
      ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤ 2 * Fintype.card (Dig b dg n (2 ^ K)) := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbd : 1 ≤ b * dg := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have : Fact (1 < 3 ^ (b * dg)) := ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
  set k := Fintype.card (Fin dg × Fin n)
  set e : (Fin dg × Fin n) ≃ Fin k := Fintype.equivFin _
  have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
  set c := ZMod.castHom h3b (ZMod 3)
  let ψ : Dig b dg n (2 ^ K) →+ Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) :=
    { toFun := fun D => Matrix.reindex e e (D.map fun v t => c (v t))
      map_zero' := by ext; simp
      map_add' := by intro D D'; ext; simp }
  have hψ : Function.Surjective ψ := by
    intro E
    refine ⟨((Matrix.reindex e e).symm E).map fun v t => ((v t).val : ZMod (3 ^ b)), ?_⟩
    ext i j t
    show c (((((Matrix.reindex e e).symm E) (e.symm i) (e.symm j)) t).val : ZMod (3 ^ b)) = E i j t
    rw [map_natCast, ZMod.natCast_zmod_val]
    simp
  set T := Finset.univ.filter fun E : Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3) =>
    ¬ IsUnit (E.map ofCoeffs : Matrix (Fin k) (Fin k) (NegacyclicRing (ZMod 3) (2 ^ K)))
  have hsub : (Finset.univ.filter fun D : Dig b dg n (2 ^ K) => ¬ IsUnit (toRQ D)) ⊆
      Finset.univ.filter fun D => ψ D ∈ T := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hD ⊢
    intro hU
    apply hD
    refine Rq.isUnit_of_isUnit_map_reduce (p := 3) (e := b * dg) hbd ?_
    have hre : (ψ D).map ofCoeffs = Matrix.reindex e e ((toRQ D).map
        (Rq.reduce (N := 2 ^ K) (dvd_pow_self 3 (by omega : b * dg ≠ 0)))) := by
      ext i j
      simp only [ψ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, toRQ,
        Rq.reduce, NegacyclicRing.map_ofCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      funext t
      rw [map_intCast]
      conv_lhs => rw [← ZMod.coe_valMinAbs (D (e.symm i) (e.symm j) t)]
      rw [map_intCast]
    rw [hre, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self,
      ← Matrix.isUnit_iff_isUnit_det] at hU
    exact hU
  have h1 := card_filter_mem_mul ψ hψ T
  have h2 := card_not_isUnit_R3_mul_le hK k
  have cH : Fintype.card (Matrix (Fin k) (Fin k) (Fin (2 ^ K) → ZMod 3)) =
      3 ^ (2 ^ K * (k * k)) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod, ← pow_mul]
  rw [cH] at h1
  have hT2 : (T.card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤ 2 * (3 : ℝ) ^ (2 ^ K * (k * k)) := by
    convert h2
  have h1' : ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * (3 : ℝ) ^ (2 ^ K * (k * k)) =
      (T.card : ℝ) * Fintype.card (Dig b dg n (2 ^ K)) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) h1
    push_cast at this
    convert this
  have hq : (1 : ℝ) < (3 : ℝ) ^ 2 ^ (K - 1) := one_lt_pow₀ (by norm_num) (by positivity)
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 ^ K * (k * k)) := by positivity
  have hG : (0 : ℝ) ≤ Fintype.card (Dig b dg n (2 ^ K)) := by positivity
  have hF : ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤
      2 * Fintype.card (Dig b dg n (2 ^ K)) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc ((Finset.univ.filter fun D => ψ D ∈ T).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) *
          (3 : ℝ) ^ (2 ^ K * (k * k))
        = ((T.card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1)) * Fintype.card (Dig b dg n (2 ^ K)) := by
          rw [mul_right_comm, h1']; ring
      _ ≤ (2 * (3 : ℝ) ^ (2 ^ K * (k * k))) * Fintype.card (Dig b dg n (2 ^ K)) :=
          mul_le_mul_of_nonneg_right hT2 hG
      _ = 2 * Fintype.card (Dig b dg n (2 ^ K)) * (3 : ℝ) ^ (2 ^ K * (k * k)) := by ring
  refine le_trans ?_ hF
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact_mod_cast Finset.card_le_card hsub

end Lemma4

/-! ### The induction of [DM15, proof of Fact 12] -/

section Induction

theorem card_filter_cons {X : Type*} [Fintype X] (ℓ : ℕ) (P : (Fin (ℓ + 1) → X) → Prop) :
    (Finset.univ.filter P).card =
      ∑ x : X, (Finset.univ.filter fun r : Fin ℓ → X => P (Fin.cons x r)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  rfl

attribute [local instance] fintypeRq

variable {b dg n N : ℕ} [NeZero N]

/-- **Definition.** Starting from `D^{(0)} = D`, the inputs `C^{(1)}, …, C^{(ℓ)}` make some
`D^{(i)}` (`1 ≤ i ≤ ℓ`) singular over `R_Q`. -/
def badSeq (u : (ZMod (3 ^ (b * dg)))ˣ) : ∀ ℓ : ℕ, Dig b dg n N → (Fin ℓ → Acc b dg n N) → Prop
  | 0, _, _ => False
  | ℓ + 1, D, cs => ¬ IsUnit (toRQ (step u D (cs 0))) ∨ badSeq u ℓ (step u D (cs 0)) (Fin.tail cs)

variable {K : ℕ}

/-- **Theorem** ([DM15, proof of Fact 12], item 2). If `D^{(0)}` is invertible over `R_Q` and
`C^{(1)}, …, C^{(ℓ)}` are uniform and independent, then all of `D^{(1)}, …, D^{(ℓ)}` are invertible
except with probability `≤ 2ℓ/(3^{N/2} − 1)`, `N = 2^K`. -/
theorem card_badSeq_mul_le [Fact (1 < 3 ^ (b * dg))] (hK : 2 ≤ K)
    (u : (ZMod (3 ^ (b * dg)))ˣ) : ∀ (ℓ : ℕ) (D : Dig b dg n (2 ^ K)), IsUnit (toRQ D) →
    ((Finset.univ.filter fun cs : Fin ℓ → Acc b dg n (2 ^ K) => badSeq u ℓ D cs).card : ℝ) *
      ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤
      2 * ℓ * (Fintype.card (Acc b dg n (2 ^ K)) : ℝ) ^ ℓ := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hbd : b * dg ≠ 0 := by
    intro h; have := (Fact.out : 1 < 3 ^ (b * dg)); rw [h] at this; norm_num at this
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hbd)
  have hdg : 1 ≤ dg := Nat.one_le_iff_ne_zero.2 (right_ne_zero_of_mul hbd)
  have hq : (1 : ℝ) < (3 : ℝ) ^ 2 ^ (K - 1) := one_lt_pow₀ (by norm_num) (by positivity)
  set q' : ℝ := (3 : ℝ) ^ 2 ^ (K - 1) - 1
  have hq' : 0 < q' := by simp only [q']; linarith
  set A := Fintype.card (Acc b dg n (2 ^ K))
  have hDA : Fintype.card (Dig b dg n (2 ^ K)) = A :=
    (Fintype.card_congr (decEquiv (b := b) (dg := dg) (n := n) (N := 2 ^ K))).symm
  intro ℓ
  induction ℓ with
  | zero => intro D _; simp [badSeq, Finset.filter_false]
  | succ ℓ ih =>
    intro D hD
    rw [card_filter_cons]
    push_cast
    rw [Finset.sum_mul]
    have hx : ∀ x : Acc b dg n (2 ^ K),
        ((Finset.univ.filter fun r : Fin ℓ → Acc b dg n (2 ^ K) =>
            badSeq u (ℓ + 1) D (Fin.cons x r)).card : ℝ) * q' ≤
          (if ¬ IsUnit (toRQ (step u D x)) then (A : ℝ) ^ ℓ * q' else 0) +
            2 * ℓ * (A : ℝ) ^ ℓ := by
      intro x
      by_cases hs : IsUnit (toRQ (step u D x))
      · have he : (Finset.univ.filter fun r : Fin ℓ → Acc b dg n (2 ^ K) =>
            badSeq u (ℓ + 1) D (Fin.cons x r)) =
            Finset.univ.filter fun r => badSeq u ℓ (step u D x) r := by
          ext r
          simp [badSeq, hs]
        rw [he, ite_eq_right_iff.2 (fun h => absurd hs h), zero_add]
        exact ih _ hs
      · rw [ite_eq_left_iff.2 (fun h => absurd hs h)]
        have hc : ((Finset.univ.filter fun r : Fin ℓ → Acc b dg n (2 ^ K) =>
            badSeq u (ℓ + 1) D (Fin.cons x r)).card : ℝ) ≤ (A : ℝ) ^ ℓ := by
          have := Finset.card_le_univ (Finset.univ.filter fun r : Fin ℓ → Acc b dg n (2 ^ K) =>
            badSeq u (ℓ + 1) D (Fin.cons x r))
          rw [Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
        have : (0 : ℝ) ≤ 2 * ℓ * (A : ℝ) ^ ℓ := by positivity
        nlinarith
    have hB := card_not_isUnit_digits_mul_le (n := n) hK hb hdg
    have hc := card_filter_comp_bijective (step u D) (step_bijective u hD)
      (fun D' => ¬ IsUnit (toRQ D'))
    have hB' : ((Finset.univ.filter fun x => ¬ IsUnit (toRQ (step u D x))).card : ℝ) * q' ≤
        2 * A := by
      rw [hc, ← hDA]
      convert hB using 4
      ext D'
      simp only [Finset.mem_filter]
    calc ∑ x : Acc b dg n (2 ^ K), ((Finset.univ.filter fun r : Fin ℓ → Acc b dg n (2 ^ K) =>
            badSeq u (ℓ + 1) D (Fin.cons x r)).card : ℝ) * q'
        ≤ ∑ x : Acc b dg n (2 ^ K), ((if ¬ IsUnit (toRQ (step u D x)) then (A : ℝ) ^ ℓ * q'
            else 0) + 2 * ℓ * (A : ℝ) ^ ℓ) := Finset.sum_le_sum fun x _ => hx x
      _ = ((Finset.univ.filter fun x => ¬ IsUnit (toRQ (step u D x))).card : ℝ) * q' * A ^ ℓ +
            A * (2 * ℓ * (A : ℝ) ^ ℓ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ 2 * A * A ^ ℓ + A * (2 * ℓ * (A : ℝ) ^ ℓ) := by
          gcongr
      _ = 2 * ((ℓ : ℝ) + 1) * (A : ℝ) ^ (ℓ + 1) := by ring

end Induction

/-! ### The initial accumulator ([DM15, proof of Fact 12]: "`D^{(0)} = Y^{v_0} · I_{2d_g}`") -/

section Init

variable {b dg n N : ℕ} [NeZero N]

theorem isUnit_root {R : Type*} [CommRing R] : IsUnit (AdjoinRoot.root (negacyclicPoly R N)) := by
  have h : AdjoinRoot.root (negacyclicPoly R N) ^ N + 1 = 0 := by
    have : AdjoinRoot.mk (negacyclicPoly R N) (Polynomial.X ^ N + Polynomial.C 1) = 0 :=
      AdjoinRoot.mk_self
    rwa [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at this
  refine isUnit_iff_exists_inv.2 ⟨-AdjoinRoot.root (negacyclicPoly R N) ^ (N - 1), ?_⟩
  have h2 : AdjoinRoot.root (negacyclicPoly R N) ^ N =
      AdjoinRoot.root (negacyclicPoly R N) ^ (N - 1) * AdjoinRoot.root (negacyclicPoly R N) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))]
  linear_combination (-1 : AdjoinRoot (negacyclicPoly R N)) * h + h2

/-- `±X^w` as a coefficient vector of digits. -/
def monoDig (s : ZMod (3 ^ b)) (w : Fin N) : Fin N → ZMod (3 ^ b) := Pi.single w s

/-- `D^{(0)} = Y^{v_0} · I` with `Y^{v_0} = s X^w`, `s = ±1`. -/
def monoDiag (s : ZMod (3 ^ b)) (w : Fin N) : Dig b dg n N :=
  Matrix.diagonal fun _ => monoDig s w

theorem valMinAbs_pm_one (hb : 1 ≤ b) {s : ZMod (3 ^ b)} (hs : s = 1 ∨ s = -1) :
    s.valMinAbs = 1 ∨ s.valMinAbs = -1 := by
  have h3 : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h1 : (1 : ZMod (3 ^ b)).valMinAbs = 1 := by
    have := ZMod.valMinAbs_natCast_of_le_half (n := 3 ^ b) (a := 1) (by omega)
    simpa using this
  have hv : (1 : ZMod (3 ^ b)).val = 1 := by
    have : Fact (1 < 3 ^ b) := ⟨by omega⟩
    exact ZMod.val_one _
  rcases hs with rfl | rfl
  · exact Or.inl h1
  · right
    rw [ZMod.valMinAbs_neg_of_ne_half (by rw [hv]; intro h; omega), h1]

/-- **Theorem** ([DM15, proof of Fact 12]: "`D^{(0)} = Y^{v_0} · I_{2d_g}` is invertible"). -/
theorem isUnit_toRQ_monoDiag [Fact (1 < 3 ^ (b * dg))] (hb : 1 ≤ b) {s : ZMod (3 ^ b)}
    (hs : s = 1 ∨ s = -1) (w : Fin N) : IsUnit (toRQ (monoDiag (dg := dg) (n := n) s w)) := by
  have h0 : (fun v : Fin N → ZMod (3 ^ b) =>
      (ofCoeffs fun t => (((v t).valMinAbs : ℤ) : ZMod (3 ^ (b * dg))) : Rq (3 ^ (b * dg)) N)) 0
      = 0 := by
    simp only [Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero]
    rw [ofCoeffs_eq_sum]; simp
  rw [toRQ, monoDiag, Matrix.diagonal_map h0, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro _
  rw [ofCoeffs_eq_sum, Finset.sum_eq_single w]
  · simp only [monoDig, Pi.single_eq_same]
    refine IsUnit.mul ?_ (isUnit_root.pow _)
    rcases valMinAbs_pm_one hb hs with h | h <;> rw [h] <;> simp
  · intro t _ ht
    simp [monoDig, Pi.single_eq_of_ne ht]
  · simp

theorem recomb_single (j0 : Fin dg) (x : ZMod (3 ^ b)) :
    recomb dg (Pi.single j0 x) = ((x.valMinAbs : ℤ) : ZMod (3 ^ (b * dg))) * (3 ^ b) ^ (j0 : ℕ) := by
  rw [recomb, digitSum_eq, Finset.sum_eq_single j0]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem recomb_zero : recomb (b := b) dg 0 = 0 := by
  simp [recomb, digitSum_eq]

/-- The gadget matrix `G = (I, B I, …, B^{d_g−1} I)` ([DM15, §5.1]), rows indexed by `(j, c)`. -/
noncomputable def gadget : Acc b dg n N :=
  fun r c => if r.2 = c then ((3 ^ b) ^ (r.1 : ℕ) : ℕ) else 0

/-- **Theorem** ([DM15, proof of Fact 12]). The decomposition of `u⁻¹ · ACC^{(0)} = s X^w · G`
(`Init`: `ACC^{(0)} = u Y^{v_0} G`) is `D^{(0)} = s X^w · I`. -/
theorem dec_monomial_gadget [Fact (1 < 3 ^ (b * dg))] (s : ZMod (3 ^ b)) (w : Fin N) :
    dec ((ofCoeffs (Pi.single w ((s.valMinAbs : ℤ) : ZMod (3 ^ (b * dg)))) :
      Rq (3 ^ (b * dg)) N) • (gadget : Acc b dg n N)) = monoDiag s w := by
  rw [← dec_recombMat (monoDiag s w)]
  congr 1
  ext r c : 2
  apply coeff_injective
  funext t
  simp only [recombMat, coeff_ofCoeffs, Matrix.smul_apply, smul_eq_mul, gadget]
  by_cases hc : r.2 = c
  · rw [show (if r.2 = c then (((3 ^ b) ^ (r.1 : ℕ) : ℕ) : Rq (3 ^ (b * dg)) N) else 0) = (((3 ^ b) ^ (r.1 : ℕ) : ℕ) : Rq (3 ^ (b * dg)) N) by simp [hc], ← nsmul_eq_mul', map_nsmul, coeff_ofCoeffs]
    have hv : (fun j => monoDiag (dg := dg) (n := n) s w r (j, c) t) =
        Pi.single r.1 (monoDig s w t) := by
      funext j
      by_cases hj : j = r.1
      · subst hj; subst hc; simp [monoDiag]
      · rw [Pi.single_eq_of_ne hj]
        have : r ≠ (j, c) := fun h => hj (by rw [h])
        simp [monoDiag, Matrix.diagonal_apply_ne _ this]
    rw [hv, recomb_single]
    by_cases ht : t = w
    · subst ht
      simp only [monoDig, Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    · simp [monoDig, Pi.single_eq_of_ne ht]
  · rw [show (if r.2 = c then (((3 ^ b) ^ (r.1 : ℕ) : ℕ) : Rq (3 ^ (b * dg)) N) else 0) = 0 by simp [hc], mul_zero, map_zero]
    have hv : (fun j => monoDiag (dg := dg) (n := n) s w r (j, c) t) = 0 := by
      funext j
      have : r ≠ (j, c) := fun h => hc (by rw [h])
      simp [monoDiag, Matrix.diagonal_apply_ne _ this]
    rw [hv, recomb_zero]
    rfl

/-- **Theorem** ([DM15, proof of Fact 12], items 1–2 together). Starting from
`D^{(0)} = s X^w · I` (`s = ±1`), the decomposed accumulators `D^{(1)}, …, D^{(ℓ)}` are all invertible
over `R_Q` except with probability `≤ 2ℓ/(3^{N/2} − 1)`. -/
theorem card_badSeq_init_mul_le {K : ℕ} [Fact (1 < 3 ^ (b * dg))] (hK : 2 ≤ K)
    (u : (ZMod (3 ^ (b * dg)))ˣ) {s : ZMod (3 ^ b)} (hs : s = 1 ∨ s = -1) (w : Fin (2 ^ K))
    (ℓ : ℕ) :
    letI := fintypeRq (Q := 3 ^ (b * dg)) (N := 2 ^ K)
    ((Finset.univ.filter fun cs : Fin ℓ → Acc b dg n (2 ^ K) =>
        badSeq u ℓ (monoDiag s w) cs).card : ℝ) * ((3 : ℝ) ^ 2 ^ (K - 1) - 1) ≤
      2 * ℓ * (Fintype.card (Acc b dg n (2 ^ K)) : ℝ) ^ ℓ := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hbd : b * dg ≠ 0 := by
    intro h; have := (Fact.out : 1 < 3 ^ (b * dg)); rw [h] at this; norm_num at this
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hbd)
  exact card_badSeq_mul_le hK u ℓ _ (isUnit_toRQ_monoDiag hb hs w)

end Init

end FheSchemes.DM15
