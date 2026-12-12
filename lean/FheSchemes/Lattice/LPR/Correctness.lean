/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LPR.Algorithms
import FheSchemes.Lattice.Encoding.Correctness

/-!
# Correctness of `LPR.ES` ([FV12, Lemma 1], corrected)

* `phase_encrypt` : `c₀ + c₁·s = Δ·m + v` in `R_q` with `v = freshNoise s e u e₁ e₂`
  (equation (1) of [FV12, Lemma 1]).
* `abs_freshNoise_le` : if all coefficients of `s, e, u, e₁, e₂` are at most `B`, then
  `‖v‖∞ ≤ 2·N·B² + B`, i.e. `2·δ_R·B² + B` with `δ_R ≤ N` for `X^N + 1`
  ([FV12, Lemma 1]).
* `decrypt_encrypt` : decryption is correct when `2·(t·(2NB² + B) + r_t(q)·⌊t/2⌋) < q`.

*Remark (correction).* [FV12, Lemma 1] concludes that `2·δ_R·B² + B < Δ/2` suffices. As shown
in `FheSchemes.examples_FV12_Lemma1_tight`, `‖v‖ < Δ/2` alone does not imply correct
decryption; we use the exact rounding condition from the paper's proof instead.
-/

namespace FheSchemes.LPR

open NegacyclicRing RLWE

variable {q N t : ℕ} [NeZero N]

/-- **Theorem** ([FV12, Lemma 1, eq. (1)]). The phase of a fresh encryption is `Δ·m + v`. -/
theorem phase_encrypt (s e u e₁ e₂ : Fin N → ℤ) (a : Rq q N) (m : Fin N → ZMod t) :
    phase (secretKeyGen s)
        (encrypt t (publicKeyGen (secretKeyGen s) a e) m u e₁ e₂)
      = ofIntCoeffs (freshNoise s e u e₁ e₂) + encodeMSBPoly t m := by
  simp only [phase, encrypt, publicKeyGen, secretKeyGen, freshNoise, ofIntCoeffs_add,
    ofIntCoeffs_neg, ← ofIntCoeffs_mul]
  ring

omit [NeZero N] in
/-- **Theorem** ([FV12, Lemma 1], noise bound with `δ_R ≤ N`). -/
theorem abs_freshNoise_le {s e u e₁ e₂ : Fin N → ℤ} {B : ℤ}
    (hs : ∀ i, |s i| ≤ B) (he : ∀ i, |e i| ≤ B) (hu : ∀ i, |u i| ≤ B)
    (he₁ : ∀ i, |e₁ i| ≤ B) (he₂ : ∀ i, |e₂ i| ≤ B) (i : Fin N) :
    |freshNoise s e u e₁ e₂ i| ≤ 2 * N * B ^ 2 + B := by
  have h1 := abs_negConv_le he hu i
  have h2 := abs_negConv_le he₂ hs i
  have h3 := he₁ i
  simp only [freshNoise, Pi.add_apply, Pi.neg_apply]
  calc |-negConv e u i + e₁ i + negConv e₂ s i|
      ≤ |-negConv e u i| + |e₁ i| + |negConv e₂ s i| := abs_add_three _ _ _
    _ ≤ N * B * B + B + N * B * B := by rw [abs_neg]; gcongr
    _ = 2 * N * B ^ 2 + B := by ring

/-- **Theorem** (correctness of `LPR.ES`, [FV12, Lemma 1] with the corrected condition). -/
theorem decrypt_encrypt [Fact (1 < q)] [NeZero q] [NeZero t]
    {s e u e₁ e₂ : Fin N → ℤ} {B : ℤ}
    (hs : ∀ i, |s i| ≤ B) (he : ∀ i, |e i| ≤ B) (hu : ∀ i, |u i| ≤ B)
    (he₁ : ∀ i, |e₁ i| ≤ B) (he₂ : ∀ i, |e₂ i| ≤ B)
    (hq : 2 * ((t : ℤ) * (2 * N * B ^ 2 + B) + scaleRem q t * (t / 2 : ℕ)) < q)
    (a : Rq q N) (m : Fin N → ZMod t) :
    decrypt t (secretKeyGen s) (encrypt t (publicKeyGen (secretKeyGen s) a e) m u e₁ e₂) = m := by
  funext i
  have hφ : coeff (phase (secretKeyGen s) (encrypt t (publicKeyGen (secretKeyGen s) a e) m u e₁ e₂)) i
      = ((scale q t * centered (m i) + freshNoise s e u e₁ e₂ i : ℤ) : ZMod q) := by
    rw [phase_encrypt, map_add, Pi.add_apply, coeff_ofIntCoeffs, encodeMSBPoly, coeff_ofCoeffs]
    simp [encodeMSB, add_comm]
  unfold decrypt
  rw [hφ]
  apply decodeMSB_correct_of_bound
  have hv := abs_freshNoise_le hs he hu he₁ he₂ i
  have : (t : ℤ) * |freshNoise s e u e₁ e₂ i| ≤ t * (2 * N * B ^ 2 + B) := by gcongr
  linarith

end FheSchemes.LPR
