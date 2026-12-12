import FheSchemes.Schemes.TFHE.TLWE

/-!
# Gadget decomposition and TGSW samples  ([CGGI20, §3.2])

* `gadgetRow g r` : the row `r = (i, p)` of the gadget matrix `H ∈ M_{(k+1)ℓ, k+1}`,
  i.e. `g_p` in column `i` and `0` elsewhere ([CGGI20, Lemma 3.7, equation (1)], where
  `g_p = 1/B_g^p`; here the values `g : Fin ℓ → M` are a parameter).
* `GadgetDecomp` : [CGGI20, Definition 3.6] (abstract gadget decomposition `Dec_{H,β,ε}`).
* `IsTGSW` : [CGGI20, Definition 3.8] (valid TGSW sample of `μ ∈ R`), worst-case reading.

## Deviations from the paper (marked)
* Definition 3.6 asks `‖u‖∞ ≤ β` for the output `u ∈ R^{(k+1)ℓ}`. The only use of this bound in the
  worst-case theorems is `‖u_r · m‖∞ ≤ N β ‖m‖∞` (proof of Theorem 3.13). We record that operator
  bound, with a constant `κ` (`κ = N β` for the canonical decomposition, see `Canonical.lean`).
* The expectation condition of Definition 3.6 only serves the average-case corollaries and is
  omitted.
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}

/-- **Definition.** Row `r = (i, p)` of the gadget matrix `H`: the vector with `g p` at position `i`. -/
def gadgetRow (g : Fin ℓ → M) (r : Fin (k + 1) × Fin ℓ) : Fin (k + 1) → M :=
  Pi.single r.1 (g r.2)

/-- **Definition.** [CGGI20, Definition 3.6]: a gadget decomposition on the gadget `H` (given by `g`) of quality `κ`
(operator bound, see module docstring) and precision `ε`: for every `v ∈ M^{k+1}` it outputs
`u ∈ R^{(k+1)ℓ}` with `‖u · H - v‖∞ ≤ ε`. -/
structure GadgetDecomp (R M : Type*) [CommRing R] [SeminormedAddCommGroup M] [Module R M]
    (k ℓ : ℕ) (g : Fin ℓ → M) where
  /-- The decomposition algorithm `Dec_{H,β,ε}`. -/
  dec : (Fin (k + 1) → M) → (Fin (k + 1) × Fin ℓ → R)
  /-- Quality: every output entry acts on `M` with operator norm at most `κ`. -/
  κ : ℝ
  /-- Precision. -/
  ε : ℝ
  κ_nonneg : 0 ≤ κ
  norm_dec_smul_le : ∀ v r (m : M), ‖dec v r • m‖ ≤ κ * ‖m‖
  norm_sum_sub_le : ∀ v, ‖(∑ r, dec v r • gadgetRow g r) - v‖ ≤ ε

theorem GadgetDecomp.ε_nonneg {g : Fin ℓ → M} (D : GadgetDecomp R M k ℓ g) : 0 ≤ D.ε :=
  (norm_nonneg _).trans (D.norm_sum_sub_le 0)

/-- **Definition.** A TGSW sample: `(k+1)ℓ` TLWE samples, one per row of the gadget matrix. -/
abbrev TGSWSample (M : Type*) (k ℓ : ℕ) := Fin (k + 1) × Fin ℓ → Fin (k + 1) → M

/-- **Definition.** [CGGI20, Definition 3.8], worst-case reading: `C` is a TGSW sample of `μ ∈ R` with error amplitude
`≤ η` if every row of `C - μ · H` is a TLWE sample of `0` with error `≤ η`. -/
def IsTGSW (s : Fin k → R) (g : Fin ℓ → M) (C : TGSWSample M k ℓ) (μ : R) (η : ℝ) : Prop :=
  ∀ r, IsSample s (C r - μ • gadgetRow g r) 0 η

/-- **Theorem.** The noiseless trivial TGSW sample `μ · H` of `μ`. -/
theorem IsTGSW.trivial (s : Fin k → R) (g : Fin ℓ → M) (μ : R) :
    IsTGSW s g (fun r => μ • gadgetRow g r) μ 0 := fun r => by
  simp [IsSample]

end TFHE

end FheSchemes
