/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.MatrixEncoding
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# The concrete base ring `ℤ[i][W]/Φ_p(W)` of GL25 ([GL25, §2.1, §3.1, §3.4, §4.1])

[GL25, §2.1] fixes `n = 2^m`, an odd `p`, and

  `R = ℤ[i][X, W]/⟨Xⁿ − i, Φ_p(W)⟩`,  `R' = ℤ[i][X, Y, W]/⟨Xⁿ − i, Yⁿ − i, Φ_p(W)⟩`.

In `Common/TracePairing` these are `RX i n` and `RY i n` over the base ring
`S_p = ℤ[i][W]/Φ_p(W)` (`BaseRing p`). This file instantiates the abstract data:

* `iS = i`, `iS_mul_iS : i·i = −1`;
* `sigma`: `i ↦ −i`, `W ↦ W⁻¹ = W^{p−1}` (the `S`-part of the map `ψ` of [GL25, Obs. 3.1,
  Thm 3.8]: `b ↦ b(Y⁻¹, X⁻¹, W⁻¹)` with complex conjugation of the Gaussian coefficients),
  well defined because `Φ_p(W) ∣ Φ_p(W^{p−1})` (`cyclotomic_dvd_comp`, via the minimal polynomial
  of `e^{2πi/p}`); `sigma_i`, `sigma_sigma` (`σ ∘ σ = id`);
* `phi g η`: the evaluation `S_p → K`, `(a ∈ ℤ[i]) ↦ g(a)`, `W ↦ η`, for a primitive `p`-th root
  `η`; with `η_ℓ = η^{γ^ℓ}` ([GL25, §3.6, §4.1]: `γ` a generator of `ℤ_p^*`; only
  `gcd(γ, p) = 1` is used) it picks the `ℓ`-th matrix.

**Complex matrices.** `ζ = e^{2πi/4n}`, `η = e^{2πi/p}`: `phiC_comp_sigma` is the hypothesis
`φ ∘ σ = conj ∘ φ` of `dec_tmul`, so `decC_tmul` is [GL25, Theorem 3.8] for each `ℓ`.

**Integer matrices.** A field `K` (e.g. `ℤ_t` with `4np ∣ t − 1`) with a primitive `4n`-th root
`ζ` and a primitive `p`-th root `η`: `i ↦ ζⁿ` (`ζⁿ·ζⁿ = −1`, `zeta_pow_mul_self`). Then
`decPlusK_tmul`, `decMinusK_tmul` are [GL25, Theorem 4.1, Eq. (5)] for each `ℓ`.
-/

namespace FheSchemes.GL

open Polynomial GaussianInt TracePairing

/-- **Definition** ([GL25, §2.1]). `S_p = ℤ[i][W]/Φ_p(W)`, with `Φ_p` written as the image of
`cyclotomic p ℤ` (equal to `cyclotomic p ℤ[i]` by `map_cyclotomic`). -/
abbrev BaseRing (p : ℕ) := AdjoinRoot (map (Int.castRingHom GaussianInt) (cyclotomic p ℤ))

namespace BaseRing

variable {p : ℕ}

/-- `W`, the image of the variable. -/
noncomputable def W : BaseRing p := AdjoinRoot.root _

/-- `i ∈ S_p`. -/
noncomputable def iS : BaseRing p := AdjoinRoot.of _ ⟨0, 1⟩

lemma iS_mul_iS : (iS : BaseRing p) * iS = -1 := by
  have h : (⟨0, 1⟩ * ⟨0, 1⟩ : GaussianInt) = -1 := rfl
  rw [iS, ← map_mul, h, map_neg, map_one]

instance [NeZero p] : Nontrivial (BaseRing p) :=
  AdjoinRoot.nontrivial _ (by
    rw [map_cyclotomic, degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))).ne')

lemma eval₂_cyclotomic_W : eval₂ (Int.castRingHom (BaseRing p)) W (cyclotomic p ℤ) = 0 := by
  have h := AdjoinRoot.eval₂_root (map (Int.castRingHom GaussianInt) (cyclotomic p ℤ))
  rw [eval₂_map] at h
  rwa [show (AdjoinRoot.of _).comp (Int.castRingHom GaussianInt) = Int.castRingHom (BaseRing p)
    from RingHom.ext_int _ _] at h

/-- `W^p = 1` in `S_p`, since `Φ_p ∣ X^p − 1`. -/
lemma W_pow_p : (W : BaseRing p) ^ p = 1 := by
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one p ℤ
  have h := congrArg (eval₂ (Int.castRingHom (BaseRing p)) W) hg
  rw [eval₂_mul, eval₂_cyclotomic_W, zero_mul, eval₂_sub, eval₂_X_pow, eval₂_one] at h
  exact sub_eq_zero.1 h

/-- `Φ_p(X) ∣ Φ_p(X^{p−1})` in `ℤ[X]`: `μ = e^{2πi/p}` is a root of the right side (`μ^{p−1}` is
again primitive) and `Φ_p` is the minimal polynomial of `μ` over `ℤ`. -/
lemma cyclotomic_dvd_comp (hp : 0 < p) :
    cyclotomic p ℤ ∣ (cyclotomic p ℤ).comp (X ^ (p - 1)) := by
  have hμ := Complex.isPrimitiveRoot_exp p hp.ne'
  have hcop : (p - 1).Coprime p := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp [Nat.coprime_self_add_right]
  have hd := minpoly.isIntegrallyClosed_dvd (hμ.isIntegral hp)
    (p := (cyclotomic p ℤ).comp (X ^ (p - 1))) ?_
  · rwa [← cyclotomic_eq_minpoly hμ hp] at hd
  have hroot := (hμ.pow_of_coprime (p - 1) hcop).isRoot_cyclotomic hp
  rw [aeval_comp, aeval_X_pow, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hroot

/-- **Definition** ([GL25, Obs. 3.1, Thm 3.8]). `σ : S_p → S_p`, `i ↦ −i`, `W ↦ W⁻¹ = W^{p−1}`. -/
noncomputable def sigma (hp : 0 < p) : BaseRing p →+* BaseRing p :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (starRingEnd GaussianInt)) (W ^ (p - 1)) (by
    obtain ⟨g, hg⟩ := cyclotomic_dvd_comp hp
    have h := congrArg (eval₂ (Int.castRingHom (BaseRing p)) W) hg
    rw [eval₂_mul, eval₂_cyclotomic_W, zero_mul, eval₂_comp, eval₂_X_pow] at h
    rwa [eval₂_map, show ((AdjoinRoot.of _).comp (starRingEnd GaussianInt)).comp
      (Int.castRingHom GaussianInt) = Int.castRingHom (BaseRing p) from RingHom.ext_int _ _])

lemma sigma_of (hp : 0 < p) (a : GaussianInt) :
    sigma hp (AdjoinRoot.of _ a) = AdjoinRoot.of _ (star a) := by
  simp [sigma, starRingEnd_apply]

lemma sigma_W (hp : 0 < p) : sigma hp (W : BaseRing p) = W ^ (p - 1) := by
  simp [sigma, W]

lemma sigma_i (hp : 0 < p) : sigma hp (iS : BaseRing p) = -iS := by
  rw [iS, sigma_of, ← map_neg]
  rfl

/-- `σ ∘ σ = id` (needed for [GL25, Theorem 4.1, `−` part]). -/
lemma sigma_sigma (hp : 0 < p) : (sigma hp).comp (sigma hp) = RingHom.id (BaseRing p) := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    simp [sigma_of]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← W, sigma_W, map_pow, sigma_W, ← pow_mul]
    rcases Nat.lt_or_ge p 2 with h | h
    · obtain rfl : p = 1 := by omega
      have h1 : (W : BaseRing 1) = 1 := by simpa using (W_pow_p (p := 1))
      simp [h1]
    · obtain ⟨k, hk⟩ : ∃ k, (p - 1) * (p - 1) = p * k + 1 :=
        ⟨p - 2, by zify [show 1 ≤ p by omega, h]; ring⟩
      rw [hk, pow_add, pow_mul, W_pow_p, one_pow, one_mul, pow_one]

/-! ### Evaluations `S_p → K` -/

section Eval

variable {K : Type*} [Field K]

/-- **Definition** ([GL25, §3.1, §4.1]). `φ_{g,η} : S_p → K`, `a ↦ g(a)` on `ℤ[i]`, `W ↦ η`, for
a primitive `p`-th root of unity `η`. -/
noncomputable def phi (hp : 0 < p) (g : GaussianInt →+* K) {η : K} (hη : IsPrimitiveRoot η p) :
    BaseRing p →+* K :=
  AdjoinRoot.lift g η (by
    rw [eval₂_eq_eval_map, map_cyclotomic, map_cyclotomic]
    exact hη.isRoot_cyclotomic hp)

lemma phi_of (hp : 0 < p) (g : GaussianInt →+* K) {η : K} (hη : IsPrimitiveRoot η p)
    (a : GaussianInt) :
    phi hp g hη (AdjoinRoot.of _ a) = g a := by
  simp [phi]

lemma phi_W (hp : 0 < p) (g : GaussianInt →+* K) {η : K} (hη : IsPrimitiveRoot η p) :
    phi hp g hη W = η := by
  simp [phi, W]

lemma phi_i (hp : 0 < p) (g : GaussianInt →+* K) {η : K} (hη : IsPrimitiveRoot η p) :
    phi hp g hη iS = g ⟨0, 1⟩ :=
  phi_of hp g hη _

/-- `η_ℓ = η^{γ^ℓ}` ([GL25, §3.6, §4.1]); a primitive `p`-th root when `gcd(γ, p) = 1`. -/
lemma isPrimitiveRoot_eta {η : K} (hη : IsPrimitiveRoot η p) {γ : ℕ} (hγ : γ.Coprime p)
    (ℓ : ℕ) : IsPrimitiveRoot (η ^ (γ ^ ℓ)) p :=
  hη.pow_of_coprime _ (Nat.Coprime.pow_left ℓ hγ)

end Eval

/-! ### Complex matrices ([GL25, Theorem 3.8]) -/

section Complex

open Complex ComplexConjugate

variable (m : ℕ) (hp : 0 < p)

/-- `ζ = e^{2πi/4n}`, `n = 2^m`. -/
noncomputable def zetaC : ℂ := exp (2 * Real.pi * I / ((4 * 2 ^ m : ℕ) : ℂ))

lemma isPrimitiveRoot_zetaC : IsPrimitiveRoot (zetaC m) (4 * 2 ^ m) :=
  isPrimitiveRoot_exp _ (by positivity)

/-- `ζⁿ = i`. -/
lemma zetaC_pow : zetaC m ^ (2 ^ m) = I := by
  rw [zetaC, ← exp_nat_mul]
  have : ((2 ^ m : ℕ) : ℂ) * (2 * Real.pi * I / ((4 * 2 ^ m : ℕ) : ℂ))
      = (Real.pi / 2 : ℝ) * I := by
    push_cast
    field_simp
    ring
  rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `η = e^{2πi/p}`. -/
noncomputable def etaC (p : ℕ) : ℂ := exp (2 * Real.pi * I / (p : ℂ))

lemma isPrimitiveRoot_etaC (hp : 0 < p) : IsPrimitiveRoot (etaC p) p := isPrimitiveRoot_exp p hp.ne'

variable {γ : ℕ} (hγ : γ.Coprime p) (ℓ : ℕ)

/-- `φ_ℓ : S_p → ℂ`, `a ↦ a` on `ℤ[i]`, `W ↦ η_ℓ = η^{γ^ℓ}`. -/
noncomputable def phiC : BaseRing p →+* ℂ :=
  phi hp toComplex (isPrimitiveRoot_eta (isPrimitiveRoot_etaC hp) hγ ℓ)

lemma phiC_i : phiC hp hγ ℓ iS = zetaC m ^ (2 ^ m) := by
  rw [phiC, phi_i, zetaC_pow, toComplex_def']
  simp

/-- `φ_ℓ ∘ σ = conj ∘ φ_ℓ`: `conj` on Gaussian coefficients and `η_ℓ^{p−1} = η_ℓ⁻¹ = conj η_ℓ`. -/
lemma phiC_comp_sigma : (phiC hp hγ ℓ).comp (sigma hp) = (starRingEnd ℂ).comp (phiC hp hγ ℓ) := by
  have hη := isPrimitiveRoot_eta (isPrimitiveRoot_etaC hp) hγ ℓ
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, sigma_of, phiC, phi_of, toComplex_star]
  · simp only [RingHom.comp_apply]
    rw [← W, sigma_W, map_pow, phiC, phi_W]
    have h1 : ‖etaC p ^ (γ ^ ℓ)‖ = 1 := hη.norm'_eq_one hp.ne'
    rw [← Complex.inv_eq_conj h1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hp, hη.pow_eq_one]

/-- **Theorem** ([GL25, Theorem 3.8], `ℓ`-th matrix). For `a, b ∈ R' = ℤ[i][X, Y, W]/⟨…⟩`,
`n·σ(a ⊛ b)^{(ℓ)} = A^{(ℓ)}·(B^{(ℓ)})*`. -/
theorem decC_tmul [NeZero p] (a b : RY (iS : BaseRing p) (2 ^ m)) (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : ℂ) * dec (isPrimitiveRoot_zetaC m) (phiC_i m hp hγ ℓ)
        (tmul iS_mul_iS (sigma_i hp) a b) j k
      = ∑ ν, dec (isPrimitiveRoot_zetaC m) (phiC_i m hp hγ ℓ) a j ν
          * (starRingEnd ℂ) (dec (isPrimitiveRoot_zetaC m) (phiC_i m hp hγ ℓ) b k ν) :=
  dec_tmul iS_mul_iS (sigma_i hp) (isPrimitiveRoot_zetaC m) (phiC_i m hp hγ ℓ)
    (phiC_comp_sigma hp hγ ℓ) a b j k

end Complex

/-! ### Integer matrices ([GL25, Theorem 4.1]) -/

section Integer

variable {K : Type*} [Field K] {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m))

include hζ in
/-- `ζⁿ·ζⁿ = −1`: `ζ^{2n}` is a primitive square root of unity. -/
lemma zeta_pow_mul_self : ζ ^ (2 ^ m) * ζ ^ (2 ^ m) = -1 := by
  have h2 : IsPrimitiveRoot (ζ ^ (2 * 2 ^ m)) 2 :=
    hζ.pow (by positivity) (by ring)
  rw [← pow_add, ← two_mul]
  exact h2.eq_neg_one_of_two_right

/-- `ℤ[i] → K`, `i ↦ ζⁿ`. -/
noncomputable def gaussK : GaussianInt →+* K :=
  Zsqrtd.lift ⟨ζ ^ (2 ^ m), by rw [zeta_pow_mul_self hζ]; simp⟩

variable (hp : 0 < p) {η : K} (hη : IsPrimitiveRoot η p) {γ : ℕ} (hγ : γ.Coprime p) (ℓ : ℕ)

/-- `φ_ℓ : S_p → K`, `i ↦ ζⁿ`, `W ↦ η_ℓ = η^{γ^ℓ}` ([GL25, §4.1, Eq. (5)]). -/
noncomputable def phiK : BaseRing p →+* K :=
  phi hp (gaussK hζ) (isPrimitiveRoot_eta hη hγ ℓ)

lemma phiK_i : phiK hζ hp hη hγ ℓ iS = ζ ^ (2 ^ m) := by
  rw [phiK, phi_i, gaussK]
  simp

/-- **Theorem** ([GL25, Theorem 4.1], `+` part, `ℓ`-th matrices). -/
theorem decPlusK_tmul [NeZero p] (u v : RY (iS : BaseRing p) (2 ^ m)) (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : K) * decPlus hζ (phiK_i hζ hp hη hγ ℓ) (tmul iS_mul_iS (sigma_i hp) u v) j k
      = ∑ ν, decPlus hζ (phiK_i hζ hp hη hγ ℓ) u j ν
          * decMinus iS_mul_iS (sigma_i hp) hζ (phiK_i hζ hp hη hγ ℓ) v k ν :=
  decPlus_tmul iS_mul_iS (sigma_i hp) hζ (phiK_i hζ hp hη hγ ℓ) u v j k

/-- **Theorem** ([GL25, Theorem 4.1], `−` part, `ℓ`-th matrices). -/
theorem decMinusK_tmul [NeZero p] (u v : RY (iS : BaseRing p) (2 ^ m)) (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : K)
        * decMinus iS_mul_iS (sigma_i hp) hζ (phiK_i hζ hp hη hγ ℓ)
          (tmul iS_mul_iS (sigma_i hp) u v) j k
      = ∑ ν, decMinus iS_mul_iS (sigma_i hp) hζ (phiK_i hζ hp hη hγ ℓ) u j ν
          * decPlus hζ (phiK_i hζ hp hη hγ ℓ) v k ν :=
  decMinus_tmul iS_mul_iS (sigma_i hp) hζ (phiK_i hζ hp hη hγ ℓ) (sigma_sigma hp) u v j k

end Integer

end BaseRing

end FheSchemes.GL
