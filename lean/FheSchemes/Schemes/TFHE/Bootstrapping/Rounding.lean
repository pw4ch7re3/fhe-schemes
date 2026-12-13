import FheSchemes.Schemes.TFHE.TLWE
import FheSchemes.Common.Torus

/-!
# Rescaling the phase to `ℤ/2Nℤ`  ([CGGI20, Algorithm 9 line 2, equation (2)])

`b̃ = ⌊2N b⌉`, `ã_i = ⌊2N a_i⌉` and `φ̃ = b̃ - ∑ ã_i K_i`. Equation (2) of [CGGI20]:
`|φ - φ̃/(2N)| ≤ 1/(4N) + n/(4N) = (n+1)/(4N) = δ` (in the torus norm), for a binary key `K`.
-/

namespace FheSchemes

namespace TFHE

open Torus

variable {n : ℕ}

/-- **Algorithm.** `φ̃ = b̃ - ∑ ã_i K_i ∈ ℤ` with `b̃ = ⌊2N b⌉`, `ã_i = ⌊2N a_i⌉`. -/
noncomputable def roundedPhase (N : ℕ) (K : Fin n → ℤ) (c : Fin (n + 1) → Torus) : ℤ :=
  roundScale (2 * N) (c (Fin.last n)) - ∑ i, K i * roundScale (2 * N) (c i.castSucc)

/-- **Theorem.** [CGGI20, equation (2)]: `‖φ_K(c) - φ̃/(2N)‖ ≤ (n+1)/(4N)`. -/
theorem norm_phase_sub_roundedPhase_le {N : ℕ} (hN : 0 < N) (K : Fin n → ℤ)
    (hK : ∀ i, K i = 0 ∨ K i = 1) (c : Fin (n + 1) → Torus) :
    ‖phase K c - (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus)‖ ≤ (n + 1) / (4 * N) := by
  have h2N : 0 < 2 * N := by omega
  set r : Torus → Torus := fun x => (((roundScale (2 * N) x : ℝ) / ((2 * N : ℕ) : ℝ) : ℝ) : Torus)
  have hr : ∀ x, ‖x - r x‖ ≤ 1 / (4 * N) := fun x => by
    rw [← norm_neg, neg_sub]
    have := norm_roundScale_sub_le h2N x
    simpa [r, show (2 : ℝ) * (2 * N) = 4 * N by ring] using this
  have hcoe : (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus) =
      r (c (Fin.last n)) - ∑ i, K i • r (c i.castSucc) := by
    simp only [roundedPhase, r]
    push_cast
    rw [sub_div, Finset.sum_div, AddCircle.coe_sub, Torus.coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [hcoe, phase_apply,
    show ∀ (b rb : Torus) (S T : Torus), b - S - (rb - T) = (b - rb) - (S - T) by
      intro b rb S T; abel, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hr (c (Fin.last n))
  have h2 : ‖∑ i, K i • (c i.castSucc - r (c i.castSucc))‖ ≤ n * (1 / (4 * N)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖K i • (c i.castSucc - r (c i.castSucc))‖ ≤ ∑ _i : Fin n, 1 / (4 * (N : ℝ)) :=
          Finset.sum_le_sum fun i _ => by
            rcases hK i with h | h <;> simp only [h, zero_smul, one_smul, norm_zero]
            · positivity
            · exact hr _
      _ = _ := by simp
  have : (n + 1 : ℝ) / (4 * N) = 1 / (4 * N) + n * (1 / (4 * N)) := by ring
  rw [this]; linarith

end TFHE

end FheSchemes
