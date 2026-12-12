import FheSchemes.Schemes.TFHE.TGSW

/-!
# External product  ([CGGI20, §3.3])

* `extProd` : [CGGI20, Definition 3.12], `A ⊡ b = Dec_{H,β,ε}(b) · A`.
* `phase_extProd` : the phase identity in the proof of [CGGI20, Theorem 3.13],
  `φ(A ⊡ b) = u · Err(A) + μ_A · φ(ε_dec) + μ_A · φ(b)`.
* `IsSample.extProd` : [CGGI20, Theorem 3.13] (worst-case external product).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

/-- **Algorithm.** [CGGI20, Definition 3.12]: `A ⊡ b = Dec_{H,β,ε}(b) · A = ∑_r u_r A_r`. -/
def extProd (D : GadgetDecomp R M k ℓ g) (A : TGSWSample M k ℓ) (b : Fin (k + 1) → M) :
    Fin (k + 1) → M :=
  ∑ r, D.dec b r • A r

/-- **Theorem.** Phase identity from the proof of [CGGI20, Theorem 3.13]. -/
theorem phase_extProd (D : GadgetDecomp R M k ℓ g) (s : Fin k → R) (A : TGSWSample M k ℓ)
    (μA : R) (b : Fin (k + 1) → M) :
    phase s (extProd D A b) =
      (∑ r, D.dec b r • phase s (A r - μA • gadgetRow g r)) +
      μA • phase s ((∑ r, D.dec b r • gadgetRow g r) - b) + μA • phase s b := by
  have hA : ∀ r, A r = (A r - μA • gadgetRow g r) + μA • gadgetRow g r := fun r => by abel
  rw [extProd, map_sum]
  conv_lhs => arg 2; ext r; rw [hA r, map_smul, map_add, smul_add, map_smul]
  rw [Finset.sum_add_distrib, add_assoc, ← smul_add, map_sub, sub_add_cancel, map_sum,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_comm]

/-- **Theorem.** The TGSW-error term in `phase_extProd` is at most `(k+1) ℓ κ η_A`
(first estimate in the proof of [CGGI20, Theorem 3.13]). -/
theorem norm_sum_dec_smul_err_le (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {A : TGSWSample M k ℓ} {μA : R} {ηA : ℝ} (hA : IsTGSW s g A μA ηA) (b : Fin (k + 1) → M) :
    ‖∑ r, D.dec b r • phase s (A r - μA • gadgetRow g r)‖ ≤ (k + 1) * ℓ * D.κ * ηA := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r, ‖D.dec b r • phase s (A r - μA • gadgetRow g r)‖
      ≤ ∑ _r : Fin (k + 1) × Fin ℓ, D.κ * ηA := Finset.sum_le_sum fun r _ => by
        refine (D.norm_dec_smul_le _ _ _).trans ?_
        have := hA r; unfold IsSample at this; rw [sub_zero] at this
        exact mul_le_mul_of_nonneg_left this D.κ_nonneg
    _ = (k + 1) * ℓ * D.κ * ηA := by simp; ring

/-- **Theorem.** The decomposition-error term in `phase_extProd` is at most `(1 + k κs) ε`
(second estimate in the proof of [CGGI20, Theorem 3.13], via Fact 3.10). -/
theorem norm_phase_dec_sub_le (D : GadgetDecomp R M k ℓ g) {s : Fin k → R} {κs : ℝ}
    (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (b : Fin (k + 1) → M) :
    ‖phase s ((∑ r, D.dec b r • gadgetRow g r) - b)‖ ≤ (1 + k * κs) * D.ε :=
  (norm_phase_le s hκs hs _).trans
    (mul_le_mul_of_nonneg_left (D.norm_sum_sub_le b) (by positivity))

/-- **Theorem.** [CGGI20, Theorem 3.13] (worst-case external product). Let `A` be a TGSW sample of `μ_A` with
error `≤ η_A`, `b` a TLWE sample of `μ_b` with error `≤ η_b`, `μ_A` acting with operator norm
`≤ L` (`L = ‖μ_A‖₁`) and the key components with operator norm `≤ κs` (`κs = N` for binary
keys). Then `A ⊡ b` is a TLWE sample of `μ_A · μ_b` with
`‖Err‖∞ ≤ (k+1) ℓ κ η_A + L (1 + k κs) ε + L η_b` (`κ = N β` in the paper). -/
theorem IsSample.extProd (D : GadgetDecomp R M k ℓ g) {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs)
    (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) {A : TGSWSample M k ℓ} {μA : R} {ηA : ℝ}
    (hA : IsTGSW s g A μA ηA) {L : ℝ} (hL : 0 ≤ L) (hμA : ∀ m : M, ‖μA • m‖ ≤ L * ‖m‖)
    {b : Fin (k + 1) → M} {μb : M} {ηb : ℝ} (hb : IsSample s b μb ηb) :
    IsSample s (TFHE.extProd D A b) (μA • μb)
      ((k + 1) * ℓ * D.κ * ηA + L * ((1 + k * κs) * D.ε) + L * ηb) := by
  unfold IsSample
  rw [phase_extProd D s A μA b,
    show ∀ x y z : M, x + y + μA • z - μA • μb = x + y + μA • (z - μb) by
      intro x y z; rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.dec b r • phase s (A r - μA • gadgetRow g r)‖
        ≤ ∑ _r : Fin (k + 1) × Fin ℓ, D.κ * ηA := Finset.sum_le_sum fun r _ => by
          refine (D.norm_dec_smul_le _ _ _).trans ?_
          have := hA r; unfold IsSample at this; rw [sub_zero] at this
          exact mul_le_mul_of_nonneg_left this D.κ_nonneg
      _ = (k + 1) * ℓ * D.κ * ηA := by simp; ring
  · refine (hμA _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    exact (norm_phase_le s hκs hs _).trans
      (mul_le_mul_of_nonneg_left (D.norm_sum_sub_le b) (by positivity))
  · exact (hμA _).trans (mul_le_mul_of_nonneg_left hb hL)

end TFHE

end FheSchemes
