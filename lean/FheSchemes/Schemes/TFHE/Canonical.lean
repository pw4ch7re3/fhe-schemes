import FheSchemes.Schemes.TFHE.BlindRotate
import FheSchemes.Common.NegacyclicPoly
import FheSchemes.Common.Gadget

/-!
# The canonical TRLWE / TRGSW instantiation  ([CGGI20, Definition 3.2, Lemma 3.7, Algorithm 1])

* `TN N` : `T_N[X]`, a `ℤ[X]`-module (`ℤ[X]` acting through `ℤ_N[X]`).
* `canonicalDecomp` : [CGGI20, Algorithm 1], with [CGGI20, Lemma 3.7]: a valid gadget
  decomposition with `β = B_g/2` (here as operator bound `κ = N B_g/2`) and
  `ε = 1/(2 B_g^ℓ)`.
* `norm_binary_smul_le` : a binary key polynomial acts with operator norm `≤ N`
  (used for [CGGI20, Fact 3.10] with `κs = N`).
* `monoAction` : the rotations `X^m`, `m ∈ ℤ`, on `T_N[X]`.
* `trlweKey` : the TRLWE interpretation `K ∈ B_N[X]^k` of a TLWE key `K ∈ B^{kN}`
  ([CGGI20, §3.4, Notations]): `K_i = ∑_j K_{N(i-1)+j+1} X^j`.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Gadget

/-- **Definition.** `T_N[X]`. -/
abbrev TN (N : ℕ) := NegacyclicPoly Torus N

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- **Definition.** The canonical gadget values `1/B_g^p ∈ T ⊆ T_N[X]`, `p = 1, …, ℓ`. -/
noncomputable def gadget (B ℓ : ℕ) : Fin ℓ → TN N := fun p => const (gadgetVal B p)

/-- **Algorithm.** [CGGI20, Algorithm 1]: decompose every coefficient `a_{i,j}` of every component `a_i` into
balanced base-`B_g` digits `ā_{i,j,p}` and return `u_{i,p} = ∑_j ā_{i,j,p} X^j`. -/
noncomputable def decAlg (B ℓ : ℕ) (v : Fin (k + 1) → TN N) : Fin (k + 1) × Fin ℓ → ℤ[X] :=
  fun r => ofCoeffs fun j => torusDecomp B ((B : ℤ) / 2) ℓ ((v r.1).coeff j) r.2

theorem sum_decAlg_smul_gadgetRow_apply (B ℓ : ℕ) (v : Fin (k + 1) → TN N) (i : Fin (k + 1)) :
    (∑ r, decAlg B ℓ v r • gadgetRow (gadget (N := N) B ℓ) r) i =
      ∑ p : Fin ℓ, decAlg B ℓ v (i, p) • gadget B ℓ p := by
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, gadgetRow, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg (Ne.symm hj), smul_zero]
  · simp

/-- **Theorem.** [CGGI20, Lemma 3.7]: Algorithm 1 is a valid gadget decomposition. -/
noncomputable def canonicalDecomp (B : ℕ) (hB : 0 < B) (ℓ : ℕ) :
    GadgetDecomp ℤ[X] (TN N) k ℓ (gadget B ℓ) where
  dec := decAlg B ℓ
  κ := N * ((B : ℝ) / 2)
  ε := 1 / (2 * (B : ℝ) ^ ℓ)
  κ_nonneg := by positivity
  norm_dec_smul_le v r m := by
    have := norm_ofCoeffs_smul_le_of_bound
      (fun j => torusDecomp B ((B : ℤ) / 2) ℓ ((v r.1).coeff j) r.2)
      (fun j => abs_torusDecomp_le B hB ℓ _ _) m
    simpa [decAlg, mul_assoc] using this
  norm_sum_sub_le v := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, sum_decAlg_smul_gadgetRow_apply]
    refine norm_le_of_forall (by positivity) fun j => ?_
    rw [sub_coeff, sum_coeff]
    simp only [decAlg, gadget, ofCoeffs_smul_const]
    exact torusDecomp_spec B hB _ ℓ _

/-- **Theorem.** A polynomial with coefficients in `{0, 1}` acts on `T_N[X]` with operator norm `≤ N`. -/
theorem norm_binary_smul_le (c : Fin N → ℤ) (hc : ∀ j, c j = 0 ∨ c j = 1) (m : TN N) :
    ‖ofCoeffs c • m‖ ≤ N * ‖m‖ := by
  have := norm_ofCoeffs_smul_le_of_bound c (β := 1)
    (fun j => by rcases hc j with h | h <;> simp [h]) m
  simpa using this

/-- **Definition.** The rotations `X^m` (`m ∈ ℤ`, exponent taken mod `2N`) acting on `T_N[X]`. -/
noncomputable def monoAction (N : ℕ) [NeZero N] : MonoAction ℤ[X] (TN N) where
  mono := NegacyclicPoly.mono N
  mono_smul_mono_smul := NegacyclicPoly.mono_smul_mono_smul
  mono_zero_smul := NegacyclicPoly.mono_zero_smul
  norm_mono_smul_le := NegacyclicPoly.norm_mono_smul_le

/-- **Definition.** The TRLWE interpretation `K ∈ B_N[X]^k` of a TLWE key `K ∈ B^{kN}`
([CGGI20, §3.4, Notations]): `K_i = ∑_{j<N} K_{Ni + j} X^j` (0-based indices). -/
noncomputable def trlweKey (K : Fin (k * N) → ℤ) : Fin k → ℤ[X] :=
  fun i => ofCoeffs fun j => K (finProdFinEquiv (i, j))

theorem norm_trlweKey_smul_le (K : Fin (k * N) → ℤ) (hK : ∀ x, K x = 0 ∨ K x = 1)
    (i : Fin k) (m : TN N) : ‖trlweKey K i • m‖ ≤ N * ‖m‖ :=
  norm_binary_smul_le _ (fun _ => hK _) m

end TFHE

end FheSchemes
