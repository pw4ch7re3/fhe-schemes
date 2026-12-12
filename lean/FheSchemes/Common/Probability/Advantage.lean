/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Distinguishing advantage for finite-support experiments

Security statements in this project are *concrete*: an adversary is any function returning
a probability distribution (`PMF`), with no bound on its running time, and theorems bound
one advantage by a sum of other advantages for explicitly constructed reductions.

## Main definitions

* `probTrue p` : `Pr[p = true]` as a real number.
* `distAdv D P Q` : `|Pr[D(x) = true : x ← P] - Pr[D(x) = true : x ← Q]|`.
* `iid n p` : `n` independent samples from `p`.

## Main results

* `distAdv_triangle` : hybrid argument step.
* `distAdv_bind` : post-processing a sample with a (randomized) map `K` and then running
  `D` is the same as running the distinguisher `K ≫ D` on the original sample. Every
  reduction in the project is an instance of this.
* `bind_uniform_equiv` : a uniform sample stays uniform under a bijection.
-/

namespace FheSchemes

open PMF

/-- **Definition.** `Pr[p = true]`, as a real number. -/
noncomputable def probTrue (p : PMF Bool) : ℝ := (p true).toReal

/-- **Definition** (distinguishing advantage). -/
noncomputable def distAdv {α : Type*} (D : α → PMF Bool) (P Q : PMF α) : ℝ :=
  |probTrue (P.bind D) - probTrue (Q.bind D)|

variable {α β : Type*}

@[simp] lemma distAdv_self (D : α → PMF Bool) (P : PMF α) : distAdv D P P = 0 := by
  simp [distAdv]

lemma distAdv_comm (D : α → PMF Bool) (P Q : PMF α) : distAdv D P Q = distAdv D Q P :=
  abs_sub_comm _ _

lemma distAdv_nonneg (D : α → PMF Bool) (P Q : PMF α) : 0 ≤ distAdv D P Q := abs_nonneg _

/-- **Theorem** (hybrid step). -/
lemma distAdv_triangle (D : α → PMF Bool) (P Q R : PMF α) :
    distAdv D P R ≤ distAdv D P Q + distAdv D Q R :=
  abs_sub_le _ _ _

/-- **Theorem** (reductions by post-processing). -/
lemma distAdv_bind (K : α → PMF β) (D : β → PMF Bool) (P Q : PMF α) :
    distAdv D (P.bind K) (Q.bind K) = distAdv (fun a => (K a).bind D) P Q := by
  simp [distAdv, bind_bind]

/-- **Definition.** `n` independent samples from `p`. -/
noncomputable def iid (p : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => p.bind fun x => (iid p n).bind fun xs => PMF.pure (Fin.cons x xs)

/-- **Definition.** The uniform distribution on a finite nonempty type. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp))

@[simp] lemma uniform_apply [Fintype α] [Nonempty α] (a : α) :
    uniform α a = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- **Theorem.** A uniform sample stays uniform under a bijection. -/
theorem bind_uniform_equiv [Fintype α] [Nonempty α] (e : α ≃ α) (f : α → PMF β) :
    (uniform α).bind (fun a => f (e a)) = (uniform α).bind f := by
  ext b
  simp only [bind_apply, uniform_apply, tsum_fintype]
  exact Equiv.sum_comp e (fun a => (Fintype.card α : ENNReal)⁻¹ * f a b)

/-- A uniform sample in an additive group is invariant under translation. -/
theorem bind_uniform_add [AddGroup α] [Fintype α] [Nonempty α] (x : α)
    (f : α → PMF β) :
    (uniform α).bind (fun a => f (a + x)) = (uniform α).bind f :=
  bind_uniform_equiv (Equiv.addRight x) f

/-- A uniform sample in an additive group is invariant under negation. -/
theorem bind_uniform_neg [AddGroup α] [Fintype α] [Nonempty α] (f : α → PMF β) :
    (uniform α).bind (fun a => f (-a)) = (uniform α).bind f :=
  bind_uniform_equiv (Equiv.neg α) f

/-! ### Computing `probTrue` as a finite average -/

lemma probTrue_nonneg (p : PMF Bool) : 0 ≤ probTrue p := ENNReal.toReal_nonneg

lemma probTrue_le_one (p : PMF Bool) : probTrue p ≤ 1 := by
  unfold probTrue
  have := p.coe_le_one true
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

@[simp] lemma probTrue_pure_bind (x : α) (D : α → PMF Bool) :
    probTrue ((PMF.pure x).bind D) = probTrue (D x) := by
  simp [PMF.pure_bind]

/-- **Theorem.** `Pr[F(a) = true : a ← U(α)] = (1/|α|) Σ_a Pr[F(a) = true]`. -/
theorem probTrue_bind_uniform [Fintype α] [Nonempty α] (F : α → PMF Bool) :
    probTrue ((uniform α).bind F) = (∑ a, probTrue (F a)) / Fintype.card α := by
  unfold probTrue
  rw [PMF.bind_apply, tsum_fintype]
  simp only [uniform_apply]
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (by simp [Fintype.card_ne_zero])
    (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

/-- **Definition.** `U` behaves like the uniform distribution on `β`, pushed forward along
`φ : β → γ`, as far as Boolean experiments are concerned. -/
def IsUniformVia {β γ : Type*} [Fintype β] (U : PMF γ) (φ : β → γ) : Prop :=
  ∀ F : γ → PMF Bool, probTrue (U.bind F) = (∑ y, probTrue (F (φ y))) / Fintype.card β

lemma isUniformVia_uniform [Fintype α] [Nonempty α] : IsUniformVia (uniform α) id :=
  probTrue_bind_uniform

lemma iid_succ_bind (p : PMF α) (n : ℕ) (F : (Fin (n + 1) → α) → PMF β) :
    (iid p (n + 1)).bind F = p.bind fun x => (iid p n).bind fun xs => F (Fin.cons x xs) := by
  simp [iid, bind_bind, PMF.pure_bind]

/-- Applying `f` to each of `n` independent samples gives `n` independent samples of the
image distribution. -/
theorem iid_bind_pure_comp (p : PMF α) (f : α → β) (n : ℕ) :
    (iid p n).bind (fun xs => PMF.pure fun i => f (xs i))
      = iid (p.bind fun x => PMF.pure (f x)) n := by
  induction n with
  | zero =>
    simp only [FheSchemes.iid, PMF.pure_bind]
    congr 1; funext i; exact i.elim0
  | succ n ih =>
    rw [iid_succ_bind]
    conv_rhs => rw [FheSchemes.iid, ← ih]
    simp only [bind_bind, PMF.pure_bind]
    congr 1; funext x; congr 1; funext xs; congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **Theorem.** Independent uniform samples are uniform on the product. -/
theorem isUniformVia_iid {β γ : Type*} [Fintype β] {U : PMF γ} {φ : β → γ}
    (hU : IsUniformVia U φ) (n : ℕ) :
    IsUniformVia (iid U n) (fun g : Fin n → β => fun i => φ (g i)) := by
  induction n with
  | zero =>
    intro F
    simp only [FheSchemes.iid, probTrue_pure_bind, Fintype.card_unique, Nat.cast_one, div_one,
      Finset.univ_unique, Finset.sum_singleton]
    congr 2
    funext i; exact i.elim0
  | succ n ih =>
    intro F
    rw [iid_succ_bind, hU]
    unfold IsUniformVia at ih
    simp_rw [ih]
    rw [← Finset.sum_div, div_div]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, pow_succ]
    push_cast
    rw [mul_comm ((Fintype.card β : ℝ) ^ n)]
    congr 1
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun yg => ?_
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]

end FheSchemes
