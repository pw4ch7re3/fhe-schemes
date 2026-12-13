/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.StagedEvaluation

/-!
# The evaluation map ([GV23, §5.1], E-linear stages)

[GV23, §5.1] factors `m = m₁ ⋯ m_t`, sets `ζ_i = ζ^{m/m_i}`, `ζ_{i,e} = ζ_i^{g̃_i^e}`, and writes
`α ∈ R` in the powerful basis as `α'(x₁, …, x_t) = Σ_j c_j x₁^{j₁} ⋯ x_t^{j_t}`. "For
`h = CRT(h₁, …, h_t)` … we have that `α(ζ^h) = α'(ζ₁^{h₁}, …, ζ_t^{h_t})`" (`zeta_pow_crt`), and
the evaluation map moves the coefficients `c_j` into the slots by `t` one-dimensional stages with
matrices `m_{j,k} = ζ_{i,j}^k`; "the correctness … follows from the fact that `β_t(x) = α(x)`"
(`evalMap_correct`).

Stage 1 of the general (fully packed) case is `ℤ_{p^r}`-linear with the normal element `θ`; for
sparsely packed slots (thin bootstrapping) "the matrix entries … can be simplified to
`m_{j+1,k+1} : η ↦ ζ_{1,j}^k · η`", so all stages have the form treated here.
-/

namespace FheSchemes

namespace Bootstrapping

open Finset StagedEval

variable {E : Type*} [CommRing E]

/-- `ζ_i^h = ζ_i^{h_i}` when `h ≡ h_i (mod m_i)` and `ζ_i = ζ^{m/m_i}` with `ζ^m = 1`: the step
behind `α(ζ^h) = α'(ζ₁^{h₁}, …, ζ_t^{h_t})` ([GV23, §5.1]). -/
theorem zeta_pow_crt {ζ : E} {m mi : ℕ} (hm : ζ ^ m = 1) (hmi : mi ∣ m) {h hi : ℕ}
    (hh : h ≡ hi [MOD mi]) : (ζ ^ (m / mi)) ^ h = (ζ ^ (m / mi)) ^ hi := by
  have hz : (ζ ^ (m / mi)) ^ mi = 1 := by rw [← pow_mul, Nat.div_mul_cancel hmi, hm]
  rw [← Nat.mod_add_div h mi, ← Nat.mod_add_div hi mi, pow_add, pow_add, pow_mul, pow_mul, hz,
    one_pow, one_pow, hh]

variable {t : ℕ} {L : Fin t → ℕ}

/-- The stage weights `ζ_{i,e}^k` of [GV23, §5.1]. -/
def evalWeights (z : ∀ i : Fin t, Fin (L i) → E) : ∀ i : Fin t, Fin (L i) → Fin (L i) → E :=
  fun i e k => z i e ^ (k : ℕ)

/-- **Theorem** ([GV23, §5.1], correctness of the evaluation map). Running the stages with
matrices `ζ_{i,j}^k` on the powerful-basis coefficients `c` puts
`α'(ζ_{1,e₁}, …, ζ_{t,e_t}) = Σ_j c_j Π_i ζ_{i,e_i}^{j_i}` in the slot `(e₁, …, e_t)`. -/
theorem evalMap_correct (z : ∀ i : Fin t, Fin (L i) → E) (c : Idx L → E) (e : Idx L) :
    stages (evalWeights z) t c e = ∑ j, c j * ∏ i : Fin t, z i (e i) ^ (j i : ℕ) :=
  stages_all _ c e

end Bootstrapping

end FheSchemes
