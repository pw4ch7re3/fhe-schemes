/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWE.Algorithms
import FheSchemes.Lattice.Encoding.Correctness

/-!
# Decryption correctness for LWE

* `decMSB_of_noise` : any ciphertext whose noise `v` satisfies `2·|t·v - r_t(q)·[m]_t| < q`
  decrypts to `m`. This is the form later homomorphic operations and bootstrapping use:
  they only need to bound the noise of their output.
* `decMSB_encMSB`, `decLSB_encLSB` : fresh encryptions decrypt correctly under a bound on `e`.
-/

namespace FheSchemes.LWE

variable {n q t : ℕ}

lemma phase_eq_encode_add_noise (s : Secret n q) (m : ZMod t) (c : Ciphertext n q) :
    phase s c = ((scale q t * centered m + noiseMSB t s m c : ℤ) : ZMod q) := by
  simp [noiseMSB, encodeMSB]

/-- **Theorem** (correctness from a noise bound). -/
theorem decMSB_of_noise [NeZero q] (s : Secret n q) (m : ZMod t)
    (c : Ciphertext n q)
    (h : 2 * |(t : ℤ) * noiseMSB t s m c - scaleRem q t * centered m| < q) :
    decMSB t s c = m := by
  unfold decMSB
  rw [phase_eq_encode_add_noise s m c]
  exact decodeMSB_correct m _ (centered_cast m) _ h

/-- **Theorem** (MSB encryption is correct). -/
theorem decMSB_encMSB [NeZero q] [NeZero t] (s : Secret n q) (m : ZMod t)
    (a : Fin n → ZMod q) (e : ℤ) (he : 2 * ((t : ℤ) * |e| + scaleRem q t * (t / 2 : ℕ)) < q) :
    decMSB t s (encMSB t s m a e) = m := by
  have : phase s (encMSB t s m a e) = ((scale q t * centered m + e : ℤ) : ZMod q) := by
    simp [phase, encMSB, encodeMSB]; ring
  unfold decMSB
  rw [this]
  exact decodeMSB_correct_of_bound m e he

/-- **Theorem** (LSB encryption is correct). -/
theorem decLSB_encLSB [NeZero q] [NeZero t] (s : Secret n q) (m : ZMod t)
    (a : Fin n → ZMod q) (e : ℤ) (he : 2 * |(t : ℤ) * e + m.val| < q) :
    decLSB t s (encLSB t s m a e) = m := by
  have : phase s (encLSB t s m a e) = ((t * e + m.val : ℤ) : ZMod q) := by
    simp [phase, encLSB]
  unfold decLSB
  rw [this]
  exact decodeLSB_correct m _ (by simp) e he

end FheSchemes.LWE
