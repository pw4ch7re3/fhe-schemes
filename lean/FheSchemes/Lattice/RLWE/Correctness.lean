/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Algorithms
import FheSchemes.Lattice.Encoding.Correctness

/-!
# Decryption correctness for RLWE

* `decMSB_of_noise` : if `2·(t·‖v‖_∞ + r_t(q)·⌊t/2⌋) < q` for the noise `v` of `c`
  (`‖·‖_∞` as in [FV12, §2.1]),
  then `c` decrypts to `m`.
* `decMSB_encMSB`, `decLSB_encLSB` : fresh encryptions decrypt correctly under a coefficient
  bound on `e`.

*Assumption.* `1 < q`, so that `ℤ_q` is nontrivial and `R_q` has exactly `N` coefficients.
-/

namespace FheSchemes.RLWE

open NegacyclicRing

variable {q N t : ℕ} [NeZero N] [NeZero q] [Fact (1 < q)]

omit [NeZero q] in
lemma coeff_ofIntCoeffs (e : Fin N → ℤ) (i : Fin N) :
    coeff (ofIntCoeffs (q := q) e) i = (e i : ZMod q) := by
  rw [ofIntCoeffs, coeff_ofCoeffs]

omit [NeZero q] in
lemma coeff_encodeMSBPoly (m : Fin N → ZMod t) (i : Fin N) :
    coeff (encodeMSBPoly (q := q) t m) i = encodeMSB q t (m i) := by
  rw [encodeMSBPoly, coeff_ofCoeffs]

/-- **Theorem** (correctness from an infinity-norm noise bound). -/
theorem decMSB_of_noise [NeZero t] (s : Secret q N) (m : Fin N → ZMod t) (c : Ciphertext q N)
    (h : 2 * ((t : ℤ) * Rq.infNorm (noiseMSB t s m c) + scaleRem q t * (t / 2 : ℕ)) < q) :
    decMSB t s c = m := by
  funext i
  set v := centered (coeff (noiseMSB t s m c) i)
  have hφ : coeff (phase s c) i = ((scale q t * centered (m i) + v : ℤ) : ZMod q) := by
    have : phase s c = noiseMSB t s m c + encodeMSBPoly t m := by simp [noiseMSB]
    rw [this, map_add, Pi.add_apply, coeff_encodeMSBPoly]
    simp [v, encodeMSB, add_comm]
  have hv : |v| ≤ Rq.infNorm (noiseMSB t s m c) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Rq.natAbs_centered_coeff_le_infNorm _ i
  unfold decMSB
  rw [hφ]
  apply decodeMSB_correct_of_bound
  have : (t : ℤ) * |v| ≤ t * Rq.infNorm (noiseMSB t s m c) := by gcongr
  linarith

/-- **Theorem** (MSB encryption is correct). -/
theorem decMSB_encMSB [NeZero t] (s : Secret q N) (m : Fin N → ZMod t) (a : Rq q N)
    (e : Fin N → ℤ) (he : ∀ i, 2 * ((t : ℤ) * |e i| + scaleRem q t * (t / 2 : ℕ)) < q) :
    decMSB t s (encMSB t s m a e) = m := by
  funext i
  have hφ : coeff (phase s (encMSB t s m a e)) i
      = ((scale q t * centered (m i) + e i : ℤ) : ZMod q) := by
    have : phase s (encMSB t s m a e) = ofIntCoeffs e + encodeMSBPoly t m := by
      simp only [phase, encMSB]; ring
    rw [this, map_add, Pi.add_apply, coeff_ofIntCoeffs, coeff_encodeMSBPoly]
    simp [encodeMSB, add_comm]
  unfold decMSB
  rw [hφ]
  exact decodeMSB_correct_of_bound (m i) (e i) (he i)

/-- **Theorem** (LSB encryption is correct). -/
theorem decLSB_encLSB [NeZero t] (s : Secret q N) (m : Fin N → ZMod t) (a : Rq q N)
    (e : Fin N → ℤ) (he : ∀ i, 2 * |(t : ℤ) * e i + (m i).val| < q) :
    decLSB t s (encLSB t s m a e) = m := by
  funext i
  have hφ : coeff (phase s (encLSB t s m a e)) i = ((t * e i + (m i).val : ℤ) : ZMod q) := by
    simp only [phase, encLSB, add_sub_cancel_left]
    rw [coeff_ofIntCoeffs]
  unfold decLSB
  rw [hφ]
  exact decodeLSB_correct (m i) _ (by simp) (e i) (he i)

end FheSchemes.RLWE
