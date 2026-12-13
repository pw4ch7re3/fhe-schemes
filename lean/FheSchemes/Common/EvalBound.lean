/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.MvPolyBound

/-!
# Size bounds for integer polynomials built as circuits

[DGHV10, §3.2] measures a polynomial by its degree `d` and the `ℓ₁` norm `|f⃗|` of its
coefficients, through `|f(x)| ≤ |f⃗|·B^d` for inputs `|x_i| ≤ B` (`MvPoly.abs_eval_le`). For
a polynomial given by a circuit it is easier to carry this bound through the circuit than to
compute coefficients. `EvalBound f L d` says: inputs of size `≤ B` (with `B ≥ 1`) give an
output of size `≤ L·B^d`. Every polynomial has `EvalBound f |f⃗| (deg f)` (`evalBound_l1`),
and the bound is closed under the circuit operations: constants, variables, `+`, `−`, `·`,
finite sums and products, renaming variables and substitution (`bind₁`).

We also give the multilinear interpolation `boolPoly f` of a boolean function
`f : (ι → ZMod 2) → ZMod 2`, which agrees with `f` on bit inputs and, reduced mod 2, on any
integer inputs with the same parities ([DGHV10, §6.2] composes boolean sub-circuits this way).
-/

namespace FheSchemes.MvPoly

open MvPolynomial Finset

variable {σ τ ι : Type*}

/-- **Definition** (`|f(x)| ≤ L·B^d` for all inputs `|x_i| ≤ B`, `B ≥ 1`). -/
def EvalBound (f : MvPolynomial σ ℤ) (L : ℝ) (d : ℕ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ x : σ → ℤ, (∀ i, |(x i : ℝ)| ≤ B) → |((eval x f : ℤ) : ℝ)| ≤ L * B ^ d

theorem evalBound_l1 (f : MvPolynomial σ ℤ) : EvalBound f (l1 f) f.totalDegree :=
  fun _ hB x hx => abs_eval_le f x hB hx

theorem EvalBound.mono {f : MvPolynomial σ ℤ} {L L' : ℝ} {d d' : ℕ} (h : EvalBound f L d)
    (hL : L ≤ L') (hd : d ≤ d') : EvalBound f L' d' := fun B hB x hx => by
  have h1 := h B hB x hx
  have h0 : 0 ≤ L * B ^ d := (abs_nonneg _).trans h1
  have hB0 : 0 < B ^ d := by positivity
  have hL0 : 0 ≤ L := nonneg_of_mul_nonneg_left h0 hB0
  exact h1.trans (mul_le_mul hL (pow_le_pow_right₀ hB hd) hB0.le (hL0.trans hL))

theorem evalBound_X (i : σ) : EvalBound (X i : MvPolynomial σ ℤ) 1 1 :=
  fun _ _ x hx => by simpa using hx i

theorem evalBound_C (a : ℤ) : EvalBound (C a : MvPolynomial σ ℤ) |(a : ℝ)| 0 :=
  fun _ _ _ _ => by simp

theorem EvalBound.add {f g : MvPolynomial σ ℤ} {L₁ L₂ : ℝ} {d₁ d₂ : ℕ} (hf : EvalBound f L₁ d₁)
    (hg : EvalBound g L₂ d₂) : EvalBound (f + g) (L₁ + L₂) (max d₁ d₂) := fun B hB x hx => by
  have e1 := (hf.mono le_rfl (le_max_left d₁ d₂)) B hB x hx
  have e2 := (hg.mono le_rfl (le_max_right d₁ d₂)) B hB x hx
  rw [map_add, Int.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

theorem EvalBound.sub {f g : MvPolynomial σ ℤ} {L₁ L₂ : ℝ} {d₁ d₂ : ℕ} (hf : EvalBound f L₁ d₁)
    (hg : EvalBound g L₂ d₂) : EvalBound (f - g) (L₁ + L₂) (max d₁ d₂) := fun B hB x hx => by
  have e1 := (hf.mono le_rfl (le_max_left d₁ d₂)) B hB x hx
  have e2 := (hg.mono le_rfl (le_max_right d₁ d₂)) B hB x hx
  rw [map_sub, Int.cast_sub, add_mul]
  exact (abs_sub _ _).trans (add_le_add e1 e2)

theorem EvalBound.mul {f g : MvPolynomial σ ℤ} {L₁ L₂ : ℝ} {d₁ d₂ : ℕ} (hf : EvalBound f L₁ d₁)
    (hg : EvalBound g L₂ d₂) : EvalBound (f * g) (L₁ * L₂) (d₁ + d₂) := fun B hB x hx => by
  have e1 := hf B hB x hx
  have e2 := hg B hB x hx
  rw [map_mul, Int.cast_mul, abs_mul, pow_add,
    show L₁ * L₂ * (B ^ d₁ * B ^ d₂) = (L₁ * B ^ d₁) * (L₂ * B ^ d₂) by ring]
  exact mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)

theorem evalBound_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) (L : κ → ℝ) (d : ℕ)
    (h : ∀ k ∈ s, EvalBound (f k) (L k) d) : EvalBound (∑ k ∈ s, f k) (∑ k ∈ s, L k) d :=
  fun B hB x hx => by
    rw [map_sum, Int.cast_sum, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => h k hk B hB x hx)

theorem evalBound_prod {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) (L : κ → ℝ)
    (d : κ → ℕ) (h : ∀ k ∈ s, EvalBound (f k) (L k) (d k)) :
    EvalBound (∏ k ∈ s, f k) (∏ k ∈ s, L k) (∑ k ∈ s, d k) := fun B hB x hx => by
  rw [map_prod, Int.cast_prod, abs_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => h k hk B hB x hx

theorem EvalBound.rename {f : MvPolynomial σ ℤ} {L : ℝ} {d : ℕ} (hf : EvalBound f L d)
    (e : σ → τ) : EvalBound (rename e f) L d := fun B hB x hx => by
  rw [eval_rename]; exact hf B hB _ fun i => hx (e i)

lemma eval_bind₁ (x : τ → ℤ) (g : σ → MvPolynomial τ ℤ) (f : MvPolynomial σ ℤ) :
    eval x (bind₁ g f) = eval (fun i => eval x (g i)) f := by
  have := eval₂Hom_bind₁ (RingHom.id ℤ) x g f
  simpa [coe_eval₂Hom] using this

/-- Substitution: `f(g_1, …, g_m)` with `f` bounded by `(L, d)` and every `g_j` by
`(L', d')`, `L' ≥ 1`, is bounded by `(L·L'^d, d'·d)`. -/
theorem EvalBound.bind₁ {f : MvPolynomial σ ℤ} {g : σ → MvPolynomial τ ℤ} {L L' : ℝ}
    {d d' : ℕ} (hf : EvalBound f L d) (hg : ∀ i, EvalBound (g i) L' d') (hL' : 1 ≤ L') :
    EvalBound (bind₁ g f) (L * L' ^ d) (d' * d) := fun B hB x hx => by
  rw [eval_bind₁]
  have hB' : 1 ≤ L' * B ^ d' := one_le_mul_of_one_le_of_one_le hL' (one_le_pow₀ hB)
  refine (hf _ hB' _ fun i => hg i B hB x hx).trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, mul_assoc]

/-- `e_k` over a `Θ`-element set is bounded by `(Θ choose k, k)`. -/
theorem evalBound_esymm [Fintype σ] (k : ℕ) :
    EvalBound (esymm σ ℤ k) ((Fintype.card σ).choose k) k := by
  rw [esymm]
  have := evalBound_sum (powersetCard k (univ : Finset σ)) (fun t => ∏ i ∈ t, X i) (fun _ => 1) k
    fun t ht => by
      have h := evalBound_prod t (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) (fun _ => 1)
        fun i _ => evalBound_X i
      simpa [(mem_powersetCard.mp ht).2] using h
  simpa [card_powersetCard] using this

/-! ### Boolean functions as multilinear polynomials -/

variable [Fintype ι] [DecidableEq ι]

/-- `∏_i (x_i if T_i = 1 else 1 − x_i)`: the indicator of the point `T` on bit inputs. -/
noncomputable def indPoly (T : ι → ZMod 2) : MvPolynomial ι ℤ :=
  ∏ i, if T i = 1 then X i else 1 - X i

/-- **Definition** (multilinear interpolation of a boolean function). -/
noncomputable def boolPoly (f : (ι → ZMod 2) → ZMod 2) : MvPolynomial ι ℤ :=
  ∑ T : ι → ZMod 2, C ((f T).val : ℤ) * indPoly T

lemma zmod2_val_eq (a : ZMod 2) : a.val = 0 ∨ a.val = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma eval_indPoly (T x : ι → ZMod 2) :
    eval (fun i => ((x i).val : ℤ)) (indPoly T) = if x = T then 1 else 0 := by
  rw [indPoly, map_prod]
  have hf : ∀ i, eval (fun i => ((x i).val : ℤ)) (if T i = 1 then X i else 1 - X i) =
      if x i = T i then 1 else 0 := fun i => by
    rw [apply_ite (eval _), eval_X, map_sub, map_one, eval_X]
    generalize x i = a
    generalize T i = b
    fin_cases a <;> fin_cases b <;> decide
  simp only [hf, prod_boole]
  congr 1
  exact propext ⟨fun h => funext fun i => h i (mem_univ _), fun h i _ => h ▸ rfl⟩

/-- `boolPoly f` computes `f` on bit inputs. -/
theorem eval_boolPoly (f : (ι → ZMod 2) → ZMod 2) (x : ι → ZMod 2) :
    eval (fun i => ((x i).val : ℤ)) (boolPoly f) = (f x).val := by
  rw [boolPoly, map_sum, sum_eq_single x]
  · rw [map_mul, eval_C, eval_indPoly, if_pos rfl, mul_one]
  · intro T _ hT; rw [map_mul, eval_indPoly, if_neg (Ne.symm hT), mul_zero]
  · simp

/-- Reduction mod `n` of `f(y)` only depends on the `y_i` mod `n`. -/
lemma cast_eval_congr {n : ℕ} (f : MvPolynomial σ ℤ) {y y' : σ → ℤ}
    (h : ∀ i, (y i : ZMod n) = (y' i : ZMod n)) :
    ((eval y f : ℤ) : ZMod n) = ((eval y' f : ℤ) : ZMod n) := by
  have e : ∀ d : σ → ℤ, ((eval d f : ℤ) : ZMod n) =
      eval₂ (Int.castRingHom (ZMod n)) (fun i => (d i : ZMod n)) f := fun d =>
    eval₂_comp (Int.castRingHom (ZMod n)) d f
  rw [e, e]; congr 1; funext i; exact h i

/-- `boolPoly f` computes `f` mod 2 on any integer inputs with the given parities. -/
theorem cast_eval_boolPoly (f : (ι → ZMod 2) → ZMod 2) (y : ι → ℤ) :
    ((eval y (boolPoly f) : ℤ) : ZMod 2) = f fun i => (y i : ZMod 2) := by
  rw [cast_eval_congr (y' := fun i => (((y i : ZMod 2)).val : ℤ)) _ (fun i => by simp),
    eval_boolPoly]
  simp

theorem evalBound_boolPoly (f : (ι → ZMod 2) → ZMod 2) :
    EvalBound (boolPoly f) (4 ^ Fintype.card ι) (Fintype.card ι) := by
  have hT : ∀ T : ι → ZMod 2, EvalBound (C ((f T).val : ℤ) * indPoly T) (2 ^ Fintype.card ι)
      (Fintype.card ι) := fun T => by
    have hi : EvalBound (indPoly T) (2 ^ Fintype.card ι) (Fintype.card ι) := by
      have := evalBound_prod univ (fun i => if T i = 1 then (X i : MvPolynomial ι ℤ) else 1 - X i)
        (fun _ => 2) (fun _ => 1) fun i _ => by
          split_ifs
          · exact (evalBound_X i).mono (by norm_num) le_rfl
          · have := (evalBound_C (σ := ι) 1).sub (evalBound_X i)
            simp only [map_one, Int.cast_one, abs_one] at this
            exact this.mono (by norm_num) le_rfl
      simpa [indPoly] using this
    have hc : |(((f T).val : ℤ) : ℝ)| ≤ 1 := by
      rcases zmod2_val_eq (f T) with h | h <;> simp [h]
    have := (evalBound_C (σ := ι) ((f T).val : ℤ)).mul hi
    simpa using this.mono (by nlinarith [pow_pos (two_pos (α := ℝ)) (Fintype.card ι)]) le_rfl
  have := evalBound_sum univ _ _ _ fun T _ => hT T
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul] at this
  push_cast at this
  rwa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] at this

end FheSchemes.MvPoly
