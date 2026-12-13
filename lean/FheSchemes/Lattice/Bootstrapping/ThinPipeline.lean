/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Bootstrapping.PowTwoCoeffToSlot
import FheSchemes.Lattice.Bootstrapping.DigitExtract

/-!
# Thin bootstrapping for power-of-two cyclotomics, plaintext level ([GV23, §3.4, Figure 4])

[GV23, §3.4], thin bootstrapping: "Inner product … Inverse linear transformation: move the noisy
coefficients of the encrypted plaintext back into the slots, encoding one coefficient per slot.
Digit extraction: perform a slot-wise rounding procedure on the ciphertext." For power-of-two
cyclotomics the inverse linear transformation is coefficient selection, the factor `d⁻¹`, and
Eq. (22) ([GV23, §5.2]).

This file composes the plaintext functionalities proved separately:

* `thin_c2s_slot`: after the inner product the plaintext has coefficients `w ∈ ℤ_{p^e}^N`;
  coefficient selection (`coeffSelect`), multiplication by `d⁻¹`, and Eq. (22) with the
  constants of Lemma 2 for the unit vector `b = e_{i₀}` put exactly `w_{d·i₀}` into slot `i₀`.
* `thin_digitExtract`: if that coefficient is `p^v·M + k` modulo `p^e` with `2|k| < p^v`
  ([GV23, §3.3]), digit extraction ([GV23, §6.1, Algorithm 1]) returns `M (mod p^{e−v})`.
-/

open Polynomial

namespace FheSchemes

namespace Bootstrapping

open NegacyclicRing ZMod

variable {k N : ℕ} {E : Type*} [CommRing E]

/-- **Theorem** ([GV23, §3.4 and §5.2], inverse linear transformation of thin bootstrapping).
Slot `i₀` of `Σ_h κ_h τ_h(d⁻¹ · coeffSelect(w))` is `w_{d·i₀}`. -/
theorem thin_c2s_slot {P : ℕ} {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (hℓ : 2 ≤ ℓ) (hN : N = 2 ^ (k - 1))
    {r : ℕ} (hdr : orderOf p = 2 ^ r) (hrN : 2 ^ r ∣ N)
    (φ : ZMod P →+* E) (ω : E) (hω : eval₂ φ ω (negacyclicPoly (ZMod P) N) = 0)
    (i₀ : Fin (2 * (ℓ / 2))) (c : Fin (2 * (ℓ / 2)) → E)
    (hc : ∀ j : Fin (2 * (ℓ / 2)),
      ∑ i, c i * nodes ω p g1 g2 ℓ i ^ (j : ℕ) = (Pi.single i₀ (1 : E) : Fin (2 * (ℓ / 2)) → E) j)
    (u : ZMod P) (hu : u * 2 ^ r = 1) (w : Fin N → ZMod P) (hi₀ : orderOf p * i₀ < N) :
    ∑ i, c i * AdjoinRoot.lift φ ω hω
        (autR (slotExp g1 g2 ℓ i) (slotExp_odd (by omega) g1 g2 ℓ i)
          (AdjoinRoot.of _ u * coeffSelect r hrN (ofCoeffs w))) =
      φ (w ⟨orderOf p * i₀, hi₀⟩) := by
  rw [coeffSelect_smul_inv r hrN w u hu, selected]
  rw [eq22_slot hH hℓ hN φ ω hω (Pi.single i₀ (1 : E)) c hc _ (fun m hm => by
    rw [hdr] at hm; simp [hm])]
  have hd : 0 < orderOf p := by rw [hdr]; positivity
  rw [Finset.sum_eq_single (⟨orderOf p * i₀, hi₀⟩ : Fin N)]
  · simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hd]
    rw [← hdr]
    simp
  · intro m _ hm
    by_cases h1 : orderOf p ∣ (m : ℕ)
    · have hne : (⟨(m : ℕ) / orderOf p, hH.div_lt hℓ hN m⟩ : Fin (2 * (ℓ / 2))) ≠ i₀ := by
        intro h'
        apply hm
        ext
        have := congrArg Fin.val h'
        simp only at this ⊢
        rw [← this, Nat.mul_div_cancel' h1]
      simp only [h1, ↓reduceIte, Pi.single_eq_of_ne hne, mul_zero]
    · simp only [h1, ↓reduceIte]
  · simp

/-- **Theorem** ([GV23, §3.3–3.4, §6.1], digit extraction of a slot). If the integer `W`
represents the slot value `p^v·M + k (mod p^e)` with `2|k| < p^v` ([GV23, §3.3]), digit
extraction (Algorithm 1) returns `M` modulo `p^{e−v}`. -/
theorem thin_digitExtract {p : ℕ} (hp : Odd p) {F : ℕ → ℤ[X]} (hF : IsLifting p F)
    {e v : ℕ} (hve : v < e) {W M kk j : ℤ}
    (hW : W = (p ^ v : ℕ) * M + kk + ((p ^ v : ℕ) * p ^ (e - v) : ℕ) * j)
    (hk : 2 * |kk| < (p ^ v : ℕ)) :
    ((digitExtract F p e v W : ℤ) : ZMod (p ^ (e - v))) = (M : ZMod (p ^ (e - v))) := by
  have h1 := digitExtract_roundDivInt hp hF hve W
  have h2 := roundDivInt_cast (t := p ^ (e - v)) (by have := hp.pos; positivity) hW hk
  rw [← h2]
  have h1' : ((p ^ (e - v) : ℕ) : ℤ) ∣ digitExtract F p e v W - roundDivInt (p ^ v) W := by
    exact_mod_cast h1
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h1').symm

end Bootstrapping

end FheSchemes
