/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Approx.VarianceMin

/-!
# Error variance-minimizing EvalMod polynomial ([LLKKNK22, §4.4, §5.1])

[LLKKNK22, §4.4] approximate the scaled modular reduction directly:
`f_mod(t) = t − i` for `t ∈ I_i = [i − ε, i + ε]`, `−K < i < K`, i.e. `f_mod(t) = t − round(t)`
on `⋃ I_i` (`ε < 1/2`). The polynomial is written in the Chebyshev basis (`φ_i = T_i`,
[LLKKNK22, §4.3, Algorithm 1]) and its coefficients minimize `Var[p − f_mod] + Σ w_i c_i²`.

* `evalModProblem`: the instance of `VarMin.Problem` for `f_mod` and `T_0, …, T_{n−1}`;
* `evalMod_theorem1`: the optimal coefficients exist, are unique and solve `(T + W)c = y`;
* `evalMod_theorem2`: for an even input distribution supported in `⋃ I_i`, the optimal
  polynomial has no even-degree Chebyshev terms ([LLKKNK22, Theorem 2], used in §5.1 to halve
  the lazy-BSGS work).

The distribution of `I` (Irwin–Hall, [LLKKNK22, §4.5]) only enters through the weights `P`.
-/

namespace FheSchemes.CKKS.Bootstrapping

open FheSchemes.Approx Polynomial
open Polynomial.Chebyshev (T T_eval_neg)

/-- **Definition** (`f_mod(t) = t − i` on `I_i`, [LLKKNK22, §4.4]). -/
noncomputable def fmod (t : ℝ) : ℝ := t - round t

lemma round_neg_of_near {t : ℝ} (ht : |t - round t| < 1 / 2) : round (-t) = -round t := by
  rw [round_eq_iff]
  rcases abs_lt.1 ht with ⟨h1, h2⟩
  push_cast
  constructor <;> linarith

/-- `f_mod` is odd away from half-integers. -/
lemma fmod_neg {t : ℝ} (ht : |t - round t| < 1 / 2) : fmod (-t) = -fmod t := by
  rw [fmod, fmod, round_neg_of_near ht]; push_cast; ring

/-- `f_mod(i + r) = r` for `|r| < 1/2`. -/
lemma fmod_near (i : ℤ) {r : ℝ} (hr : |r| < 1 / 2) : fmod (i + r) = r := by
  have : round ((i : ℝ) + r) = i := by
    rw [round_eq_iff]; rcases abs_lt.1 hr with ⟨h1, h2⟩; constructor <;> linarith
  rw [fmod, this]; ring

/-- The problem of [LLKKNK22, Eq. 3] for EvalMod in the Chebyshev basis `T_0, …, T_{n−1}`. -/
noncomputable def evalModProblem (n : ℕ) (S : Finset ℝ) (P : ℝ → ℝ) (w : Fin n → ℝ) :
    VarMin.Problem n :=
  ⟨S, P, fmod, fun i t => (T ℝ (i : ℕ)).eval t, w⟩

/-- **[LLKKNK22, Theorem 1]** for EvalMod. -/
theorem evalMod_theorem1 {n : ℕ} {S : Finset ℝ} {P : ℝ → ℝ} {w : Fin n → ℝ}
    (hP : ∀ t ∈ S, 0 ≤ P t) (hw : ∀ i, 0 < w i) :
    ∃! c, ∀ c', VarMin.J (evalModProblem n S P w) c ≤ VarMin.J (evalModProblem n S P w) c' ∧
      (VarMin.gram (evalModProblem n S P w)).mulVec c = VarMin.rhs (evalModProblem n S P w) :=
  VarMin.theorem1 hP hw

/-- **[LLKKNK22, Theorem 2]** for EvalMod: the optimal polynomial is odd. -/
theorem evalMod_theorem2 {n : ℕ} {S : Finset ℝ} {P : ℝ → ℝ} {w : Fin n → ℝ}
    (hP : ∀ t ∈ S, 0 ≤ P t) (hw : ∀ i, 0 < w i) (hS : ∀ t ∈ S, -t ∈ S)
    (hPe : ∀ t, P (-t) = P t) (hnear : ∀ t ∈ S, |t - round t| < 1 / 2) {c : Fin n → ℝ}
    (hmin : ∀ c', VarMin.J (evalModProblem n S P w) c ≤ VarMin.J (evalModProblem n S P w) c') :
    ∀ i : Fin n, Even (i : ℕ) → c i = 0 :=
  VarMin.theorem2_odd (Q := evalModProblem n S P w) hP hw hS hPe
    (fun t ht => fmod_neg (hnear t ht))
    (fun i t => by
      simp only [evalModProblem]
      rw [T_eval_neg]
      simp [Int.negOnePow_def])
    hmin

end FheSchemes.CKKS.Bootstrapping
