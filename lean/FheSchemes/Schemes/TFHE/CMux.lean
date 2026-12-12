import FheSchemes.Schemes.TFHE.ExternalProduct

/-!
# The CMux gate  ([CGGI20, §3.4])

`CMux(C, d₁, d₀) = C ⊡ (d₁ - d₀) + d₀` ([CGGI20, §3.4]); for `C` a TGSW sample of a bit
`μ_C ∈ {0, 1}` it outputs a sample of `μ_C ? μ_{d₁} : μ_{d₀} = μ_{d₀} + μ_C (μ_{d₁} - μ_{d₀})`
(Fig. 1) with error `≤ max(η₀, η₁) + η(C)` ([CGGI20, Lemma 3.16], worst case), where
`η(C) = (k+1) ℓ N β ‖Err(C)‖∞ + (kN + 1) ε`.
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

/-- **Algorithm.** `CMux(C, d₁, d₀) = C ⊡ (d₁ - d₀) + d₀`. -/
def cmux (D : GadgetDecomp R M k ℓ g) (C : TGSWSample M k ℓ) (d₁ d₀ : Fin (k + 1) → M) :
    Fin (k + 1) → M :=
  extProd D C (d₁ - d₀) + d₀

/-- **Theorem.** [CGGI20, Lemma 3.16] (worst case). The noise term is the `max`, not the sum, of the input
errors, as explained in the paper's proof. -/
theorem IsSample.cmux (D : GadgetDecomp R M k ℓ g) {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs)
    (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) {C : TGSWSample M k ℓ} {μC : R} {ηC : ℝ}
    (hμC : μC = 0 ∨ μC = 1) (hC : IsTGSW s g C μC ηC)
    {d₁ d₀ : Fin (k + 1) → M} {μ₁ μ₀ : M} {η₁ η₀ : ℝ}
    (h₁ : IsSample s d₁ μ₁ η₁) (h₀ : IsSample s d₀ μ₀ η₀) :
    IsSample s (TFHE.cmux D C d₁ d₀) (μ₀ + μC • (μ₁ - μ₀))
      (max η₀ η₁ + ((k + 1) * ℓ * D.κ * ηC + (1 + k * κs) * D.ε)) := by
  unfold IsSample TFHE.cmux
  rw [map_add, phase_extProd D s C μC]
  set E := ∑ r, D.dec (d₁ - d₀) r • phase s (C r - μC • gadgetRow g r)
  set F := phase s ((∑ r, D.dec (d₁ - d₀) r • gadgetRow g r) - (d₁ - d₀))
  have hE : ‖E‖ ≤ (k + 1) * ℓ * D.κ * ηC := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.dec (d₁ - d₀) r • phase s (C r - μC • gadgetRow g r)‖
        ≤ ∑ _r : Fin (k + 1) × Fin ℓ, D.κ * ηC := Finset.sum_le_sum fun r _ => by
          refine (D.norm_dec_smul_le _ _ _).trans ?_
          have := hC r; unfold IsSample at this; rw [sub_zero] at this
          exact mul_le_mul_of_nonneg_left this D.κ_nonneg
      _ = (k + 1) * ℓ * D.κ * ηC := by simp; ring
  have hF : ‖F‖ ≤ (1 + k * κs) * D.ε :=
    (norm_phase_le s hκs hs _).trans
      (mul_le_mul_of_nonneg_left (D.norm_sum_sub_le _) (by positivity))
  have hεF : 0 ≤ (1 + k * κs) * D.ε := mul_nonneg (by positivity) D.ε_nonneg
  rcases hμC with rfl | rfl
  · simp only [zero_smul, add_zero]
    rw [show E + phase s d₀ - μ₀ = E + (phase s d₀ - μ₀) by abel]
    refine (norm_add_le _ _).trans ?_
    have := le_max_left η₀ η₁
    have h0' : ‖phase s d₀ - μ₀‖ ≤ η₀ := h₀
    linarith
  · simp only [one_smul]
    rw [map_sub, show E + F + (phase s d₁ - phase s d₀) + phase s d₀ - (μ₀ + (μ₁ - μ₀)) =
      E + F + (phase s d₁ - μ₁) by abel]
    refine (norm_add_le _ _).trans ?_
    have := (norm_add_le E F)
    have := le_max_right η₀ η₁
    have h1' : ‖phase s d₁ - μ₁‖ ≤ η₁ := h₁
    linarith

end TFHE

end FheSchemes
