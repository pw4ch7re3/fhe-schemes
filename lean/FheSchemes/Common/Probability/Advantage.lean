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

end FheSchemes
