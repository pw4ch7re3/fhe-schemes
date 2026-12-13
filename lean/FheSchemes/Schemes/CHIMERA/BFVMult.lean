/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.TFHE.Bootstrapping.LWEMultPacked
import FheSchemes.Schemes.TFHE.ExternalProduct

/-!
# B/FV multiplication on `𝕋_N[X]` through the TRGSW external product  ([BGGJ20, §3])

[BGGJ20, §3]: the native plaintext space for `P ∈ ℝ_ℤ` is `M = P⁻¹ℝ_ℤ/ℝ_ℤ ⊂ 𝕋_R`, with the
product `μ₁ ⊙_P μ₂ = P μ₁ μ₂` computed on any lifts (Definition 2). The B/FV product of two TRLWE
ciphertexts (Definition 3) is

  `c₁ ⊡_{P,α} c₂ = (C₁, C₀) − RK ⊡_α (C₂, 0)`,  `C₀ = P b̃₁b̃₂`, `C₁ = P(ã₁b̃₂ + ã₂b̃₁)`,
  `C₂ = P ã₁ã₂`, `RK = TRGSW_s(s)`,

where `(ã, b̃)` are the lifts with coefficients in `[−1/2, 1/2)`. We take `P = γ ∈ ℕ` (the B/FV
case `P(X) = p` of [BGGJ20, §3.1]) and the lifts `cliftR` of `TFHE/Bootstrapping/LWEMultPacked`.

* `nativeProd`, `nativeProd_lift` : [BGGJ20, Definition 2] and its independence of the lifts.
* `bfvMult` : [BGGJ20, Definition 3] (with `(a, b)` stored as `Fin.snoc a b`; the tensor part
  `(C₁, C₀)` and `C₂` are `linCtG` and `quadP` of `LWEMultPacked` for `k = 1`).
* `IsSample.bfvMult` : [BGGJ20, Proposition 1] (worst case; our bound
  `γ N((1+N)/2 (A₁+A₂) + 3A₁A₂) + 2ℓ κ η_RK + N(1+N) ε`; the paper's variance bound
  `(1+N+N²)/2 ‖P‖₂² max Var + (2ℓN + (N²+N)/4) α²` is its average-case analogue).
-/

namespace FheSchemes

namespace CHIMERA

open TFHE Polynomial Torus

variable {N : ℕ} [NeZero N]

/-- **Definition** ([BGGJ20, Definition 2]). `μ₁ ⊙_P μ₂ = P μ₁ μ₂` on lifts `x₁, x₂`. -/
noncomputable def nativeProd (γ : ℕ) (x₁ x₂ : RN N) : TN N := coeP ((γ : RN N) * x₁ * x₂)

/-- **Theorem** ([BGGJ20, Definition 2]: "independent of the choices of these lifts"). For
`x_i ∈ P⁻¹ℝ_ℤ` (i.e. `γ x_i` integral) and integral `K_i`, the product does not see `K_i`. -/
theorem nativeProd_lift {γ : ℕ} {x₁ x₂ K₁ K₂ : RN N} (hx₁ : IsIntP ((γ : RN N) * x₁))
    (hx₂ : IsIntP ((γ : RN N) * x₂)) (hK₁ : IsIntP K₁) (hK₂ : IsIntP K₂) :
    nativeProd γ (x₁ + K₁) (x₂ + K₂) = nativeProd γ x₁ x₂ := by
  have hγ : IsIntP (γ : RN N) := by
    have := isIntP_of (N := N) (γ : ℤ)
    simpa [map_natCast] using this
  have hI : IsIntP ((γ : RN N) * x₁ * K₂ + K₁ * ((γ : RN N) * x₂) + (γ : RN N) * K₁ * K₂) :=
    ((hx₁.mul hK₂).add (hK₁.mul hx₂)).add ((hγ.mul hK₁).mul hK₂)
  unfold nativeProd
  rw [show (γ : RN N) * (x₁ + K₁) * (x₂ + K₂) = ((γ : RN N) * x₁ * K₂ + K₁ * ((γ : RN N) * x₂) +
      (γ : RN N) * K₁ * K₂) + (γ : RN N) * x₁ * x₂ by ring, coeP_add_of_isInt hI]

/-- A sample of `coeP x` splits its real phase as `Φ̂ = x + K + E`, `K` integral, `‖E‖∞ ≤ A`. -/
theorem IsSample.split' {k : ℕ} {sc : Fin k → Fin N → ℤ} {c : Fin (k + 1) → TN N} {x : RN N}
    {A : ℝ} (h : IsSample (keyP sc) c (coeP x) A) :
    ∃ K E : RN N, IsIntP K ∧ (∀ l, |NegacyclicRing.coeff E l| ≤ A) ∧ phiR sc c = x + K + E := by
  set D := phiR sc c - x
  set K : RN N := NegacyclicRing.ofCoeffs fun l => ((round (NegacyclicRing.coeff D l) : ℤ) : ℝ)
  refine ⟨K, D - K, fun l => ⟨round (NegacyclicRing.coeff D l), by
    rw [NegacyclicRing.coeff_ofCoeffs]⟩, fun l => ?_, by simp only [D]; abel⟩
  have hD : coeP D = phase (keyP sc) c - coeP x := by rw [coeP_sub, coeP_phiR]
  have hn : ‖(coeP D).coeff l‖ ≤ A := (NegacyclicPoly.norm_coeff_le _ l).trans (hD ▸ h)
  rw [coeP_coeff, norm_coe_eq] at hn
  rw [map_sub, Pi.sub_apply, NegacyclicRing.coeff_ofCoeffs]
  exact hn

/-- **Theorem** (the tensor step of [BGGJ20, Proposition 1], worst case). For messages
`coeP x_i` with `γ x_i` integral, `γ Φ̂₁ Φ̂₂` is within `γ N((1+kN)/2 (A₁+A₂) + 3A₁A₂)` of
`x₁ ⊙_γ x₂`. -/
theorem norm_coeP_tensor_sub_le' {k : ℕ} {γ : ℕ} {sc : Fin k → Fin N → ℤ}
    (hsc : ∀ i j, sc i j = 0 ∨ sc i j = 1) {c₁ c₂ : Fin (k + 1) → TN N} {x₁ x₂ : RN N}
    (hx₁ : IsIntP ((γ : RN N) * x₁)) (hx₂ : IsIntP ((γ : RN N) * x₂)) {A₁ A₂ : ℝ}
    (h₁ : IsSample (keyP sc) c₁ (coeP x₁) A₁) (h₂ : IsSample (keyP sc) c₂ (coeP x₂) A₂) :
    ‖coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) - nativeProd γ x₁ x₂‖ ≤
      γ * (N * ((1 + k * N) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂))) := by
  obtain ⟨K₁, E₁, hK₁, hE₁, hΦ₁⟩ := CHIMERA.IsSample.split' h₁
  obtain ⟨K₂, E₂, hK₂, hE₂, hΦ₂⟩ := CHIMERA.IsSample.split' h₂
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (hE₁ 0)
  have hA₂ : 0 ≤ A₂ := (abs_nonneg _).trans (hE₂ 0)
  set P₁ := phiR sc c₁ - E₁
  set P₂ := phiR sc c₂ - E₂
  set R := P₁ * E₂ + E₁ * P₂ + E₁ * E₂
  have hγ : IsIntP (γ : RN N) := by
    have := isIntP_of (N := N) (γ : ℤ)
    simpa [map_natCast] using this
  set I : RN N := (γ : RN N) * x₁ * K₂ + K₁ * ((γ : RN N) * x₂) + (γ : RN N) * K₁ * K₂
  have hI : IsIntP I := ((hx₁.mul hK₂).add (hK₁.mul hx₂)).add ((hγ.mul hK₁).mul hK₂)
  have hdec : (γ : RN N) * phiR sc c₁ * phiR sc c₂ =
      (γ : RN N) * x₁ * x₂ + (I + (γ : RN N) * R) := by
    simp only [R, P₁, P₂, I]
    rw [hΦ₁, hΦ₂]
    ring
  rw [hdec, nativeProd, ← coeP_sub, add_sub_cancel_left, coeP_add_of_isInt hI]
  set Bφ : ℝ := (1 + k * N) / 2
  have hP₁ : ∀ l, |NegacyclicRing.coeff P₁ l| ≤ Bφ + A₁ := fun l => by
    simp only [P₁, map_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_coeff_phiR_le hsc c₁ l) (hE₁ l))
  have hP₂ : ∀ l, |NegacyclicRing.coeff P₂ l| ≤ Bφ + A₂ := fun l => by
    simp only [P₂, map_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_coeff_phiR_le hsc c₂ l) (hE₂ l))
  have hB0 : 0 ≤ Bφ := by positivity
  refine norm_coeP_le (by positivity) fun l => ?_
  rw [TFHE.coeff_natCast_mul, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have t₁ := abs_coeff_mul_le hP₁ hE₂ l
  have t₂ := abs_coeff_mul_le hE₁ hP₂ l
  have t₃ := abs_coeff_mul_le hE₁ hE₂ l
  simp only [R, map_add, Pi.add_apply]
  calc _ ≤ |NegacyclicRing.coeff (P₁ * E₂) l + NegacyclicRing.coeff (E₁ * P₂) l| +
        |NegacyclicRing.coeff (E₁ * E₂) l| := abs_add_le _ _
    _ ≤ |NegacyclicRing.coeff (P₁ * E₂) l| + |NegacyclicRing.coeff (E₁ * P₂) l| +
        |NegacyclicRing.coeff (E₁ * E₂) l| := by gcongr; exact abs_add_le _ _
    _ ≤ N * (Bφ + A₁) * A₂ + N * A₁ * (Bφ + A₂) + N * A₁ * A₂ := by linarith
    _ = _ := by ring

variable {ℓ : ℕ} {g : Fin ℓ → TN N}

/-- **Algorithm** ([BGGJ20, Definition 3]). `(C₁, C₀) − RK ⊡ (C₂, 0)`. -/
noncomputable def bfvMult (D : GadgetDecomp ℤ[X] (TN N) 1 ℓ g) (γ : ℕ)
    (RK : TGSWSample (TN N) 1 ℓ) (c₁ c₂ : Fin 2 → TN N) : Fin 2 → TN N :=
  linCtG γ c₁ c₂ - TFHE.extProd D RK (Fin.snoc (fun _ => quadP γ c₁ c₂ 0) 0)

/-- **Theorem** ([BGGJ20, Proposition 1], worst case). With a binary key `s`,
`RK = TRGSW_s(s)` with error `≤ η_RK` and inputs encrypting `coeP x_i` (`γ x_i` integral),
`bfvMult` encrypts `x₁ ⊙_γ x₂`. -/
theorem IsSample.bfvMult (D : GadgetDecomp ℤ[X] (TN N) 1 ℓ g) {γ : ℕ} {sc : Fin 1 → Fin N → ℤ}
    (hsc : ∀ i j, sc i j = 0 ∨ sc i j = 1) {RK : TGSWSample (TN N) 1 ℓ} {ηRK : ℝ}
    (hRK : IsTGSW (keyP sc) g RK (keyP sc 0) ηRK) {c₁ c₂ : Fin 2 → TN N} {x₁ x₂ : RN N}
    (hx₁ : IsIntP ((γ : RN N) * x₁)) (hx₂ : IsIntP ((γ : RN N) * x₂)) {A₁ A₂ : ℝ}
    (h₁ : IsSample (keyP sc) c₁ (coeP x₁) A₁) (h₂ : IsSample (keyP sc) c₂ (coeP x₂) A₂) :
    IsSample (keyP sc) (CHIMERA.bfvMult D γ RK c₁ c₂) (nativeProd γ x₁ x₂)
      (γ * (N * ((1 + 1 * N) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂))) +
        ((1 + 1) * ℓ * D.κ * ηRK + N * ((1 + 1 * N) * D.ε) + N * 0)) := by
  set C₂ := quadP γ c₁ c₂ 0
  set b : Fin 2 → TN N := Fin.snoc (fun _ => C₂) 0
  have hs : ∀ i (m : TN N), ‖keyP sc i • m‖ ≤ N * ‖m‖ := fun i m =>
    norm_binary_smul_le _ (hsc i) m
  have hb : IsSample (keyP sc) b (-(keyP sc 0 • C₂)) 0 := by
    unfold IsSample
    rw [phase_apply]
    simp [b, Fin.snoc]
  have hext := IsSample.extProd D (Nat.cast_nonneg N) hs hRK (Nat.cast_nonneg N) (hs 0) hb
  -- phase of the tensor part
  have hlin : phase (keyP sc) (linCtG γ c₁ c₂) + keyP sc 0 • (keyP sc 0 • C₂) =
      coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) := by
    have := phase_linCtG_add_quad γ sc c₁ c₂
    have h0 : (finProdFinEquiv.symm (0 : Fin (1 * 1))) = ((0 : Fin 1), (0 : Fin 1)) :=
      Subsingleton.elim _ _
    rw [Fin.sum_univ_one, quadKeyG, mul_smul, h0] at this
    simpa [C₂] using this
  have hT := norm_coeP_tensor_sub_le' hsc hx₁ hx₂ h₁ h₂
  unfold IsSample at hext ⊢
  have hid : phase (keyP sc) (CHIMERA.bfvMult D γ RK c₁ c₂) - nativeProd γ x₁ x₂ =
      (coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) - nativeProd γ x₁ x₂) -
        (phase (keyP sc) (TFHE.extProd D RK b) - keyP sc 0 • -(keyP sc 0 • C₂)) := by
    rw [CHIMERA.bfvMult, map_sub, ← hlin, smul_neg]
    abel
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add hT hext)

end CHIMERA

end FheSchemes
