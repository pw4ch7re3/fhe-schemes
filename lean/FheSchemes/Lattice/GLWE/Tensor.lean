/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.KeySwitch
import FheSchemes.Lattice.PolyEncoding.Correctness

/-!
# Tensored ciphertexts: `FHE.Add` and `FHE.Mult` before refreshing ([BGV12, §3.4, §4.2])

[BGV12, §3.4] works with ciphertexts `c ∈ R_q^{n+1}` decrypted by `⟨c, s⟩`, `s = (1, s')`
(as in `Lattice/GLWE/KeySwitch`). `FHE.KeyGen` sets `s' ← s ⊗ s`, and

* `FHE.Mult`: "the new ciphertext, under the secret key `s ⊗ s`, is the coefficient vector
  `c₃` of the linear equation `L^long_{c₁,c₂}(x ⊗ x)`" with
  `L^long_{c₁,c₂}(x ⊗ x) = ⟨c₁, x⟩·⟨c₂, x⟩`; that is `c₃ = c₁ ⊗ c₂` (`tensor`,
  `tensor_dotProduct_tensor`).
* `FHE.Add`: `c₀ = c₁ + c₂`, padded with zeros to `c₃` with `⟨c₃, s ⊗ s⟩ = ⟨c₀, s⟩`, using
  that the entries `s₀·s_j = s_j` of `s ⊗ s` ("the non-quadratic coefficients") come first
  (`padTensor`, `padTensor_dotProduct_tensor`).

The tensor of `x, y ∈ R^a` is indexed by `Fin a × Fin a` and flattened to `Fin (a·a)` by
`finProdFinEquiv` (`(i, j) ↦ a·i + j`), so `(0, j)` is entry `j`: the paper's ordering.
We use the full tensor (dimension `(n+1)²`); [BGV12, §3.4] counts `binom(n+1, 2)`
coefficients for the symmetric version, which changes only the length of the key.

[BGV12, Lemma 6, 7] then bound the noise and show that decryption is preserved:
`decodeLSBPoly_add` (`‖e₁ + e₂‖ ≤ 2B`, correct when `2·(2B) < q`) and
`decodeLSBPoly_mul` (`‖e₁·e₂‖ ≤ γ_R·B²` with `γ_R = N`, correct when `2·N·B² < q`).

*Remark.* [BGV12, Lemma 6] ends with "`m₁·m₂ = [[⟨c₃, s'_j⟩]_{q_j}]_2`"; for `FHE.Add` it is
`m₁ + m₂` (the lemma's own first sentence says "an encryption of `m₁ + m₂`").
-/

namespace FheSchemes.GLWE

open NegacyclicRing Rq Finset RLWE Matrix

variable {q N a : ℕ}

/-- **Definition** (`x ⊗ y ∈ R_q^{a·a}`, [BGV12, §3.4 `FHE.KeyGen` step 2]). Entry `(i, j)`
is `x_i·y_j`. -/
noncomputable def tensor (x y : Fin a → Rq q N) : Fin (a * a) → Rq q N :=
  fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2

/-- **Theorem** ([BGV12, §4.2]: `L^long_{c₁,c₂}(x ⊗ x) = L_{c₁}(x)·L_{c₂}(x)`).
`⟨c₁ ⊗ c₂, s ⊗ s⟩ = ⟨c₁, s⟩·⟨c₂, s⟩`. -/
theorem tensor_dotProduct_tensor (c₁ c₂ s : Fin a → Rq q N) :
    tensor c₁ c₂ ⬝ᵥ tensor s s = (c₁ ⬝ᵥ s) * (c₂ ⬝ᵥ s) := by
  rw [dotProduct, dotProduct, dotProduct, Finset.sum_mul_sum,
    ← (finProdFinEquiv (m := a) (n := a)).sum_comp, Fintype.sum_prod_type]
  simp only [tensor, Equiv.symm_apply_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Algorithm** (`FHE.Mult` before `FHE.Refresh`, [BGV12, §3.4]). `c₃ = c₁ ⊗ c₂`. -/
noncomputable def multTensor (c₁ c₂ : Fin a → Rq q N) : Fin (a * a) → Rq q N := tensor c₁ c₂

/-- **Definition** (padding `c₀ ∈ R_q^a` with zeros to a vector under `s ⊗ s`,
[BGV12, Lemma 6]). Entry `(0, j)` is `c₀_j`, the others are `0`. -/
noncomputable def padTensor {a : ℕ} (c : Fin (a + 1) → Rq q N) : Fin ((a + 1) * (a + 1)) → Rq q N :=
  fun k => if (finProdFinEquiv.symm k).1 = 0 then c (finProdFinEquiv.symm k).2 else 0

/-- **Theorem** ([BGV12, Lemma 6]). If `s₀ = 1`, `⟨pad(c₀), s ⊗ s⟩ = ⟨c₀, s⟩`. -/
theorem padTensor_dotProduct_tensor {a : ℕ} (c s : Fin (a + 1) → Rq q N) (hs : s 0 = 1) :
    padTensor c ⬝ᵥ tensor s s = c ⬝ᵥ s := by
  rw [dotProduct, ← (finProdFinEquiv (m := a + 1) (n := a + 1)).sum_comp, Fintype.sum_prod_type]
  simp only [padTensor, tensor, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, zero_mul, sum_const_zero, add_zero, hs, one_mul,
    dotProduct]

/-- **Algorithm** (`FHE.Add` before `FHE.Refresh`, [BGV12, §3.4]). `c₃ = pad(c₁ + c₂)`. -/
noncomputable def addTensor {a : ℕ} (c₁ c₂ : Fin (a + 1) → Rq q N) :
    Fin ((a + 1) * (a + 1)) → Rq q N :=
  padTensor (c₁ + c₂)

/-- **Theorem** ([BGV12, Lemma 6], phase). `⟨c₃, s ⊗ s⟩ = ⟨c₁, s⟩ + ⟨c₂, s⟩`. -/
theorem addTensor_dotProduct {a : ℕ} (c₁ c₂ s : Fin (a + 1) → Rq q N) (hs : s 0 = 1) :
    addTensor c₁ c₂ ⬝ᵥ tensor s s = c₁ ⬝ᵥ s + c₂ ⬝ᵥ s := by
  rw [addTensor, padTensor_dotProduct_tensor _ _ hs, add_dotProduct]

/-- **Theorem** ([BGV12, Lemma 7], phase). `⟨c₃, s ⊗ s⟩ = ⟨c₁, s⟩·⟨c₂, s⟩`. -/
theorem multTensor_dotProduct (c₁ c₂ s : Fin a → Rq q N) :
    multTensor c₁ c₂ ⬝ᵥ tensor s s = (c₁ ⬝ᵥ s) * (c₂ ⬝ᵥ s) :=
  tensor_dotProduct_tensor c₁ c₂ s

/-! ### Noise and decryption ([BGV12, Lemma 6, 7]) -/

section Decode

variable [NeZero N] {r : ℕ} [NeZero q]

omit [NeZero q] in
lemma decodeLSBPoly_eq_ofIntCoeffs (x : Rq q N) :
    decodeLSBPoly r x = ofIntCoeffs fun i => centered (coeff x i) := rfl

/-- **Theorem** ([BGV12, Lemma 6], noise). `‖e₁ + e₂‖ ≤ ‖e₁‖ + ‖e₂‖ ≤ 2B`. -/
theorem infNorm_add_le_two_mul {x y : Rq q N} {B : ℕ} (hx : infNorm x ≤ B) (hy : infNorm y ≤ B) :
    infNorm (x + y) ≤ 2 * B :=
  (infNorm_add_le x y).trans (by omega)

/-- **Theorem** ([BGV12, Lemma 6], decryption). If `2·(‖e₁‖ + ‖e₂‖) < q`,
`[[e₁ + e₂]_q]_r = [[e₁]_q]_r + [[e₂]_q]_r`. -/
theorem decodeLSBPoly_add (x y : Rq q N) (h : 2 * (infNorm x + infNorm y) < q) :
    decodeLSBPoly r (x + y) = decodeLSBPoly r x + decodeLSBPoly r y := by
  rw [decodeLSBPoly_eq_ofIntCoeffs, decodeLSBPoly_eq_ofIntCoeffs, decodeLSBPoly_eq_ofIntCoeffs,
    ← ofIntCoeffs_add]
  congr 1
  funext i
  have hc : coeff (x + y) i = ((centered (coeff x i) + centered (coeff y i) : ℤ) : ZMod q) := by
    simp [map_add]
  rw [Pi.add_apply, hc]
  refine centered_intCast_of_small ?_
  have h1 := abs_centered_coeff_le x i
  have h2 := abs_centered_coeff_le y i
  have h3 := abs_add_le (centered (coeff x i)) (centered (coeff y i))
  have : (2 * (infNorm x + infNorm y) : ℤ) < q := by exact_mod_cast h
  linarith

/-- **Theorem** ([BGV12, Lemma 7], noise). `‖e₁·e₂‖ ≤ γ_R·B²` with `γ_R = N`. -/
theorem infNorm_mul_le_sq [Fact (1 < q)] {x y : Rq q N} {B : ℕ} (hx : infNorm x ≤ B) (hy : infNorm y ≤ B) :
    infNorm (x * y) ≤ N * B ^ 2 :=
  (expansionBound_N x y).trans (by rw [sq, ← mul_assoc]; gcongr)

/-- **Theorem** ([BGV12, Lemma 7], decryption). If `2·N·‖e₁‖·‖e₂‖ < q`,
`[[e₁·e₂]_q]_r = [[e₁]_q]_r·[[e₂]_q]_r`. -/
theorem decodeLSBPoly_mul [Fact (1 < q)] (x y : Rq q N) (h : 2 * (N * infNorm x * infNorm y) < q) :
    decodeLSBPoly r (x * y) = decodeLSBPoly r x * decodeLSBPoly r y := by
  set cx : Fin N → ℤ := fun i => centered (coeff x i)
  set cy : Fin N → ℤ := fun i => centered (coeff y i)
  rw [decodeLSBPoly_eq_ofIntCoeffs, decodeLSBPoly_eq_ofIntCoeffs, decodeLSBPoly_eq_ofIntCoeffs,
    ofIntCoeffs_mul]
  congr 1
  funext i
  have hxy : x * y = ofIntCoeffs (negConv cx cy) := by
    rw [← ofIntCoeffs_mul]
    simp only [ofIntCoeffs, cx, cy, ofCoeffs_centered]
  rw [hxy, coeff_ofIntCoeffs]
  refine centered_intCast_of_small ?_
  have hb := FheSchemes.abs_negConv_le (x := cx) (y := cy) (A := infNorm x) (B := infNorm y)
    (fun i => abs_centered_coeff_le x i) (fun j => abs_centered_coeff_le y j) i
  have : (2 * (N * infNorm x * infNorm y) : ℤ) < q := by exact_mod_cast h
  linarith

end Decode

end FheSchemes.GLWE
