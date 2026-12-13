/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CHIMERA.Slots
import FheSchemes.Schemes.TFHE.ExternalProduct

/-!
# Public functional switching TFHE → B/FV  ([BGGJ20, §3.1, Algorithm 2])

```
Algorithm 2 Public Functional Switching TFHE to B/FV
Input: k < N TLWE ciphertexts (a_i, b_i) of μ_i with key S ∈ 𝔹, G ∈ M_{N,k}(ℤ),
       KS_i = TRGSW_K(S_i)
1: G' = VDM⁻¹ × G mod p
2: B = G'(b_0, …, b_k) ∈ 𝕋_R
3: for i ∈ 0 → N − 1: A[i] = G'(a_0[i], …, a_k[i]) ∈ 𝕋_R
6: return (0, B) − ∑_i KS_i ⊡ (0, A[i])
```

The phase of `(0, B) − ∑ KS_i ⊡ (0, A[i])` is `G'(b) − ∑ S_i G'(a[i]) = G'(φ_S(c_0), …)` up to the
external-product errors, so the output encrypts `G'(μ_0, …, μ_{k−1})`. [BGGJ20] restricts the inputs
to multiples of `1/p` (after a gate bootstrapping) so that `G'` acts through `G' mod p`, and then
the slots of the output are `g(pμ)`.

* `tfheToBfv`, `IsSample.tfheToBfv` : Algorithm 2 with its worst-case error
  `κ η + N((2ℓ κ_D η_KS) + (1 + κ_K) ε_D)` (TFHE external product [CGGI20, Theorem 3.13] with
  binary `S_i`; `κ` bounds the row `ℓ₁` norms of `G'`). The paper states no bound for Algorithm 2.
* `tfheToBfv_slots` : with `VDM · W = 1` and `G' ≡ W G (mod p)`, inputs `v_z / p` give the B/FV
  message whose slots are `G v` ([BGGJ20, §3.1]).
-/

namespace FheSchemes

namespace CHIMERA

open TFHE Polynomial Matrix

variable {N : ℕ} [NeZero N] {k ℓ : ℕ} {g : Fin ℓ → TN N}

/-- **Algorithm** ([BGGJ20, Algorithm 2]). -/
noncomputable def tfheToBfv (D : GadgetDecomp ℤ[X] (TN N) 1 ℓ g) (G' : Matrix (Fin N) (Fin k) ℤ)
    (KS : Fin N → TGSWSample (TN N) 1 ℓ) (cs : Fin k → Fin (N + 1) → Torus) : Fin 2 → TN N :=
  trivialSample (imap G' fun z => cs z (Fin.last N)) -
    ∑ i : Fin N, TFHE.extProd D (KS i) (trivialSample (imap G' fun z => cs z i.castSucc))

/-- **Theorem** ([BGGJ20, Algorithm 2], worst case). -/
theorem IsSample.tfheToBfv (D : GadgetDecomp ℤ[X] (TN N) 1 ℓ g) {G' : Matrix (Fin N) (Fin k) ℤ}
    {κ : ℝ} (hG : RowBound G' κ) {Sc : Fin N → ℤ} (hSc : ∀ i, Sc i = 0 ∨ Sc i = 1)
    {K : Fin 1 → ℤ[X]} {κK : ℝ} (hκK : 0 ≤ κK) (hK : ∀ i (m : TN N), ‖K i • m‖ ≤ κK * ‖m‖)
    {KS : Fin N → TGSWSample (TN N) 1 ℓ} {ηKS : ℝ}
    (hKS : ∀ i, IsTGSW K g (KS i) (C (Sc i)) ηKS)
    {cs : Fin k → Fin (N + 1) → Torus} {μ : Fin k → Torus} {η : ℝ} (hη : 0 ≤ η)
    (hcs : ∀ z, IsSample Sc (cs z) (μ z) η) :
    IsSample K (CHIMERA.tfheToBfv D G' KS cs) (imap G' μ)
      (κ * η + N * ((1 + 1) * ℓ * D.κ * ηKS + 1 * ((1 + 1 * κK) * D.ε) + 1 * 0)) := by
  set A : Fin N → TN N := fun i => imap G' fun z => cs z i.castSucc
  have hext : ∀ i, IsSample K (TFHE.extProd D (KS i) (trivialSample (A i))) (C (Sc i) • A i)
      ((1 + 1) * ℓ * D.κ * ηKS + 1 * ((1 + 1 * κK) * D.ε) + 1 * 0) := by
    intro i
    have hL : ∀ m : TN N, ‖(C (Sc i) : ℤ[X]) • m‖ ≤ 1 * ‖m‖ := by
      intro m
      rcases hSc i with h | h <;> simp [h]
    have := IsSample.extProd D hκK hK (hKS i) zero_le_one hL (IsSample.trivial K (A i))
    simpa using this
  have hsum := IsSample.sum Finset.univ (fun i _ => hext i)
  have hout := (IsSample.trivial K (imap G' fun z => cs z (Fin.last N))).sub hsum
  rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hout
  -- the message of `hout` is `G'(φ(c))`
  have hph : (imap G' fun z => cs z (Fin.last N)) - ∑ i, (C (Sc i) : ℤ[X]) • A i =
      imap G' fun z => phase Sc (cs z) := by
    have : (fun z => phase Sc (cs z)) =
        (fun z => cs z (Fin.last N)) - ∑ i, Sc i • fun z => cs z i.castSucc := by
      funext z; simp [phase_apply]
    rw [this, imap_sub, imap_sum]
    simp only [imap_zsmul, NegacyclicPoly.C_smul, A]
  rw [hph] at hout
  unfold IsSample at hout ⊢
  have hdiff : ‖imap G' (fun z => phase Sc (cs z)) - imap G' μ‖ ≤ κ * η := by
    rw [← imap_sub]
    refine (norm_imap_le hG _).trans (mul_le_mul_of_nonneg_left ?_ hG.1)
    exact (pi_norm_le_iff_of_nonneg hη).2 fun z => hcs z
  calc ‖phase K (CHIMERA.tfheToBfv D G' KS cs) - imap G' μ‖
      = ‖(phase K (CHIMERA.tfheToBfv D G' KS cs) - imap G' fun z => phase Sc (cs z)) +
          (imap G' (fun z => phase Sc (cs z)) - imap G' μ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
          have := hout
          simp only [CHIMERA.tfheToBfv, A] at this ⊢
          linarith)

omit [NeZero N] in
/-- **Theorem** ([BGGJ20, §3.1], message of Algorithm 2). With `VDM · W = 1` (`W = VDM⁻¹`) and
`G' ≡ W G (mod p)`, the inputs `v_z / p` give the message `∑ (w_i/p) X^i` with `w = G' v mod p`,
whose slots are `G v`. -/
theorem tfheToBfv_slots {p : ℕ} [NeZero p] (r : Fin N → ZMod p) (W : Matrix (Fin N) (Fin N) (ZMod p))
    (hW : vdm r * W = 1) (G G' : Matrix (Fin N) (Fin k) ℤ)
    (hG' : G'.map (Int.cast : ℤ → ZMod p) = W * G.map (Int.cast : ℤ → ZMod p))
    (v : Fin k → ZMod p) :
    imap G' (fun z => torusOfZMod p (v z)) = encP p (G'.map (Int.cast : ℤ → ZMod p) *ᵥ v) ∧
      slots r (G'.map (Int.cast : ℤ → ZMod p) *ᵥ v) = G.map (Int.cast : ℤ → ZMod p) *ᵥ v := by
  refine ⟨imap_encP G' v, ?_⟩
  rw [slots, hG', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW, Matrix.one_mul]

end CHIMERA

end FheSchemes
