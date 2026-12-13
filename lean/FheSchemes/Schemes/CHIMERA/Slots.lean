/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.TFHE.Canonical

/-!
# The B/FV plaintext space inside `𝕋_N[X]` and its slots  ([BGGJ20, §3, §3.1])

[BGGJ20, §3.1]: with `P(X) = p` the B/FV plaintext space is `M = p⁻¹ℝ_ℤ/ℝ_ℤ ⊂ 𝕋_N[X]`, the
polynomials whose coefficients are multiples of `1/p`; `M ≃ R_p`, and when `X^N + 1` splits mod
`p` with roots `r_0, …, r_{N−1}`, `R_p ≃ (ℤ/pℤ)^N` by evaluation (eq. (5)), i.e. by the
Vandermonde matrix `VDM` of eq. (6) acting on coefficient vectors.

* `torusOfZMod`, `encP` : `x ∈ ℤ/pℤ ↦ x/p ∈ 𝕋`, and `w ∈ (ℤ/pℤ)^N ↦ ∑ (w_j/p) X^j ∈ M`.
* `vdm`, `slots` : eq. (6), `slots(w) = VDM · w` (the values of `∑ w_j X^j` at the roots).
* `imap`, `norm_imap_le` : a public `ℤ`-module morphism `𝕋^n → 𝕋_m[X]` given by an integer matrix,
  and its Lipschitz constant (the largest row `ℓ₁` norm; `≤ n p/2` for entries in `[−p/2, p/2)`).
* `imap_encP` : on `M` the integer matrix acts through its reduction mod `p`; this is the step
  "`μ' = (F · VDM) μ mod ℤ`" of [BGGJ20, §3.1] (footnote 6).
-/

namespace FheSchemes

namespace CHIMERA

open TFHE Matrix

/-- **Definition.** `x ↦ x/p ∈ 𝕋` for `x ∈ ℤ/pℤ` (with the representative in `[0, p)`). -/
noncomputable def torusOfZMod (p : ℕ) (x : ZMod p) : Torus := (((x.val : ℝ) / p : ℝ) : Torus)

theorem torusOfZMod_intCast (p : ℕ) [NeZero p] (y : ℤ) :
    torusOfZMod p (y : ZMod p) = (((y : ℝ) / p : ℝ) : Torus) := by
  unfold torusOfZMod
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hv : (((y : ZMod p).val : ℤ) : ℝ) = (y : ℝ) - p * ((y / p : ℤ) : ℝ) := by
    rw [ZMod.val_intCast, Int.emod_def]
    push_cast; ring
  have : ((((y : ZMod p).val : ℝ) / p : ℝ) : Torus) =
      (((y : ℝ) / p : ℝ) : Torus) - (((y / p : ℤ) : ℝ) : Torus) := by
    rw [← AddCircle.coe_sub]
    congr 1
    have h2 : ((y : ZMod p).val : ℝ) = (((y : ZMod p).val : ℤ) : ℝ) := by norm_cast
    rw [h2, hv]; field_simp
  rw [this, Torus.coe_intCast, sub_zero]

variable {N : ℕ}

/-- **Definition** ([BGGJ20, §3.1], `M = p⁻¹ℝ_ℤ/ℝ_ℤ`). `∑_j (w_j / p) X^j`. -/
noncomputable def encP (p : ℕ) (w : Fin N → ZMod p) : TN N :=
  NegacyclicPoly.ofFun fun j => torusOfZMod p (w j)

/-- **Definition** ([BGGJ20, eq. (6)]). The Vandermonde matrix of the roots `r_i` of `X^N + 1`
mod `p`. -/
def vdm {p : ℕ} (r : Fin N → ZMod p) : Matrix (Fin N) (Fin N) (ZMod p) := Matrix.of fun i j => r i ^ (j : ℕ)

/-- **Definition** ([BGGJ20, eq. (5)]). The slots of `∑ w_j X^j`: its values at the roots. -/
def slots {p : ℕ} (r : Fin N → ZMod p) (w : Fin N → ZMod p) : Fin N → ZMod p := vdm r *ᵥ w

theorem slots_apply {p : ℕ} (r : Fin N → ZMod p) (w : Fin N → ZMod p) (i : Fin N) :
    slots r w i = ∑ j, w j * r i ^ (j : ℕ) := by
  simp [slots, vdm, mulVec, dotProduct, mul_comm]

/-- **Definition.** The `ℤ`-module morphism `𝕋^n → 𝕋_m[X]` with integer matrix `F`. -/
noncomputable def imap {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → Torus) : TN m :=
  NegacyclicPoly.ofFun fun i => ∑ j, F i j • v j

theorem imap_coeff {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → Torus) (i : Fin m) :
    (imap F v).coeff i = ∑ j, F i j • v j := rfl

theorem imap_add {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (v w : Fin n → Torus) :
    imap F (v + w) = imap F v + imap F w := by
  ext i; simp [imap, smul_add, Finset.sum_add_distrib]

theorem imap_sub {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (v w : Fin n → Torus) :
    imap F (v - w) = imap F v - imap F w := by
  ext i; simp [imap, smul_sub, Finset.sum_sub_distrib]

theorem imap_zsmul {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (z : ℤ) (v : Fin n → Torus) :
    imap F (z • v) = z • imap F v := by
  ext i; simp [imap, Finset.smul_sum, smul_comm z]

theorem imap_sum {m n : ℕ} {ι : Type*} (s : Finset ι) (F : Matrix (Fin m) (Fin n) ℤ)
    (v : ι → Fin n → Torus) : imap F (∑ x ∈ s, v x) = ∑ x ∈ s, imap F (v x) := by
  ext i
  simp only [imap_coeff, NegacyclicPoly.sum_coeff, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- The Lipschitz bound: every row of `F` has `ℓ₁` norm `≤ κ`. -/
def RowBound {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℤ) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ i, ∑ j, |(F i j : ℝ)| ≤ κ

/-- **Theorem.** `imap F` is `κ`-Lipschitz for the `ℓ∞` norms ([BGGJ20, §3.1]: "this is a
`(N p/2)`-Lipschitz `ℤ`-module homomorphism"). -/
theorem norm_imap_le {m n : ℕ} {F : Matrix (Fin m) (Fin n) ℤ} {κ : ℝ} (hF : RowBound F κ)
    (v : Fin n → Torus) : ‖imap F v‖ ≤ κ * ‖v‖ := by
  have hκ : 0 ≤ κ := hF.1
  refine NegacyclicPoly.norm_le_of_forall (mul_nonneg hκ (norm_nonneg _)) fun i => ?_
  rw [imap_coeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖F i j • v j‖ ≤ ∑ j, |(F i j : ℝ)| * ‖v‖ := Finset.sum_le_sum fun j _ =>
        (Torus.norm_zsmul_le' _ _).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))
    _ = (∑ j, |(F i j : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ κ * ‖v‖ := mul_le_mul_of_nonneg_right (hF.2 i) (norm_nonneg _)

/-- **Theorem** ([BGGJ20, §3.1]). On multiples of `1/p` an integer matrix acts through its
reduction mod `p`: `F (w / p) = (F w mod p) / p` in `𝕋`. -/
theorem imap_encP {m n p : ℕ} [NeZero p] (F : Matrix (Fin m) (Fin n) ℤ) (w : Fin n → ZMod p) :
    imap F (fun j => torusOfZMod p (w j)) = encP p (F.map (Int.cast : ℤ → ZMod p) *ᵥ w) := by
  ext i
  simp only [imap_coeff, encP, NegacyclicPoly.ofFun_coeff]
  have hw : ∀ j, w j = (((w j).val : ℤ) : ZMod p) := fun j => by simp
  have h1 : (F.map (Int.cast : ℤ → ZMod p) *ᵥ w) i = ((∑ j, F i j * ((w j).val : ℤ) : ℤ) : ZMod p) := by
    simp only [mulVec, dotProduct, Matrix.map_apply]
    push_cast
    simp [ZMod.natCast_val]
  rw [h1, torusOfZMod_intCast]
  have h2 : ∀ j, torusOfZMod p (w j) = ((((w j).val : ℤ) : ℝ) / p : ℝ) := by
    intro j; conv_lhs => rw [hw j]
    rw [torusOfZMod_intCast]
  simp only [h2, ← AddCircle.coe_zsmul]
  rw [← Torus.coe_sum]
  congr 1
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul]; ring

end CHIMERA

end FheSchemes
