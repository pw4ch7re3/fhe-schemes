/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Counting zeros over a finite field

Two elementary counting facts used in the proof of [CNT12, Theorem 2] (§4.1):

* `card_ker_one`, `card_ker_two`: for a matrix `M : O × κ → F` over a finite field, the
  common zeros `{x | ∀ o, Σ_k x_k·M_{o,k} = 0}` number at most `|F|^{|κ|−1}` if `M ≠ 0` and at
  most `|F|^{|κ|−2}` if some `2 × 2` minor of `M` is nonzero (stated without subtraction:
  `|F|·# ≤ |F|^{|κ|}`, `|F|²·# ≤ |F|^{|κ|}`).
* `card_eval_eq_zero_le` (**[CNT12, Lemma 2, first part]**; the Schwartz–Zippel bound):
  a nonzero `P ∈ F[x_σ]` of total degree `D` has at most `D·|F|^{|σ|−1}` zeros in `F^σ`.
  Mathlib's `MvPolynomial.schwartz_zippel_totalDegree` (variables `Fin n`) is transported
  along `σ ≃ Fin |σ|`.
-/

namespace FheSchemes.LinearZeros

open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {κ O : Type*} [Fintype κ] [DecidableEq κ] [Fintype O]

omit [Fintype F] [DecidableEq F] [Fintype O] in
lemma lin_add_single (M : O → κ → F) (o : O) (x : κ → F) (t : F) (k : κ) :
    ∑ l, (x l + t * (Pi.single k (1 : F) : κ → F) l) * M o l = ∑ l, x l * M o l + t * M o k := by
  simp only [add_mul, sum_add_distrib, mul_assoc]
  congr 1
  rw [← mul_sum]
  congr 1
  simp [Pi.single_apply]

/-- A nonzero entry `M_{o,k}`: `|F|·#{x | ∀ o, Σ_k x_k M_{o,k} = 0} ≤ |F|^{|κ|}`. -/
theorem card_ker_one (M : O → κ → F) {o : O} {k : κ} (h : M o k ≠ 0) :
    Fintype.card F * #{x : κ → F | ∀ o, ∑ l, x l * M o l = 0} ≤ Fintype.card (κ → F) := by
  classical
  set s := ({x : κ → F | ∀ o, ∑ l, x l * M o l = 0} : Finset _)
  have := card_le_card_of_injOn (s := s ×ˢ (univ : Finset F)) (t := univ)
    (fun xt => fun l => xt.1 l + xt.2 * (Pi.single k (1 : F) : κ → F) l) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  · rw [card_product, card_univ, card_univ, mul_comm] at this; exact this
  rintro ⟨x, t⟩ hx ⟨x', t'⟩ hx' he
  simp only [coe_product, Set.mem_prod, mem_coe, s, mem_filter, mem_univ, true_and] at hx hx'
  have e1 := congrArg (fun f => ∑ l, f l * M o l) he
  simp only [lin_add_single, hx.1 o, hx'.1 o, zero_add] at e1
  have ht : t = t' := mul_right_cancel₀ h e1
  subst ht
  refine Prod.ext (funext fun l => ?_) rfl
  have := congrFun he l
  simpa using this

/-- A nonzero `2 × 2` minor: `|F|²·#{x | ∀ o, Σ_k x_k M_{o,k} = 0} ≤ |F|^{|κ|}`. -/
theorem card_ker_two (M : O → κ → F) {o₁ o₂ : O} {k₁ k₂ : κ}
    (h : M o₁ k₁ * M o₂ k₂ - M o₁ k₂ * M o₂ k₁ ≠ 0) :
    Fintype.card F ^ 2 * #{x : κ → F | ∀ o, ∑ l, x l * M o l = 0} ≤
      Fintype.card (κ → F) := by
  classical
  set s := ({x : κ → F | ∀ o, ∑ l, x l * M o l = 0} : Finset _)
  have := card_le_card_of_injOn (s := s ×ˢ (univ : Finset (F × F))) (t := univ)
    (fun xt => fun l => (xt.1 l + xt.2.1 * (Pi.single k₁ (1 : F) : κ → F) l) + xt.2.2 * (Pi.single k₂ (1 : F) : κ → F) l)
    (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  · rw [card_product, card_univ, card_univ, Fintype.card_prod, mul_comm, ← sq] at this
    exact this
  rintro ⟨x, s₁, t₁⟩ hx ⟨x', s₂, t₂⟩ hx' he
  simp only [coe_product, Set.mem_prod, mem_coe, s, mem_filter, mem_univ, true_and] at hx hx'
  have e1 := congrArg (fun f => ∑ l, f l * M o₁ l) he
  have e2 := congrArg (fun f => ∑ l, f l * M o₂ l) he
  simp only [lin_add_single, hx.1 o₁, hx'.1 o₁, hx.1 o₂, hx'.1 o₂, zero_add] at e1 e2
  have hs : s₁ = s₂ := by
    have : (s₁ - s₂) * (M o₁ k₁ * M o₂ k₂ - M o₁ k₂ * M o₂ k₁) = 0 := by
      linear_combination M o₂ k₂ * e1 - M o₁ k₂ * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h)
  have ht : t₁ = t₂ := by
    have : (t₁ - t₂) * (M o₁ k₁ * M o₂ k₂ - M o₁ k₂ * M o₂ k₁) = 0 := by
      linear_combination M o₁ k₁ * e2 - M o₂ k₁ * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h)
  subst hs ht
  refine Prod.ext (funext fun l => ?_) rfl
  have := congrFun he l
  simpa using this

/-- Renaming the variables along `σ ≃ τ` keeps the number of zeros. -/
lemma card_zeros_rename {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (p : MvPolynomial σ F) :
    #{u : σ → F | eval u p = 0} = #{f : τ → F | eval f (rename e p) = 0} := by
  refine card_bij' (fun u _ => u ∘ e.symm) (fun f _ => f ∘ e) ?_ ?_ ?_ ?_
  · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [eval_rename]; convert hu using 3; funext s; simp
  · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rwa [eval_rename] at hf
  · intro u _; funext s; simp
  · intro f _; funext s; simp

/-- **[CNT12, Lemma 2, first part]** (Schwartz–Zippel): a nonzero polynomial of total degree
`D` over `F` has at most `D·|F|^{|σ|−1}` zeros in `F^σ`. -/
theorem card_eval_eq_zero_le {σ : Type*} [Fintype σ] [DecidableEq σ] {p : MvPolynomial σ F}
    (hp : p ≠ 0) :
    Fintype.card F * #{u : σ → F | eval u p = 0} ≤ p.totalDegree * Fintype.card (σ → F) := by
  classical
  set e := Fintype.equivFin σ
  set p' := rename e p
  have hp' : p' ≠ 0 := by
    intro h; apply hp; exact rename_injective _ e.injective (by rw [map_zero]; exact h)
  have sz := schwartz_zippel_totalDegree hp' (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at sz
  have hcard : #{u : σ → F | eval u p = 0} = #{f : Fin (Fintype.card σ) → F | eval f p' = 0} := by
    refine card_bij' (fun u _ => u ∘ e.symm) (fun f _ => f ∘ e) ?_ ?_ ?_ ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [eval_rename]; convert hu using 3; funext s; simp
    · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢
      rwa [eval_rename] at hf
    · intro u _; funext s; simp
    · intro f _; funext s; simp
  have hdeg : (p'.totalDegree : ℚ≥0) ≤ p.totalDegree := by
    exact_mod_cast totalDegree_rename_le _ _
  have hF : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [hcard, Fintype.card_fun]
  have hpow : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) ^ Fintype.card σ := pow_pos hF _
  rw [div_le_div_iff₀ hpow hF] at sz
  have : ((Fintype.card F * #{f : Fin (Fintype.card σ) → F | eval f p' = 0} : ℕ) : ℚ≥0) ≤
      ((p.totalDegree * Fintype.card F ^ Fintype.card σ : ℕ) : ℚ≥0) := by
    push_cast
    calc _ = (#{f : Fin (Fintype.card σ) → F | eval f p' = 0} : ℚ≥0) * Fintype.card F := by ring
      _ ≤ _ := sz
      _ ≤ _ := by gcongr
  exact_mod_cast this

end FheSchemes.LinearZeros
