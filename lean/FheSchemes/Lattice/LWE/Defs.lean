/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs

/-!
# LWE: samples, ciphertexts and the phase

Fix a dimension `n` and a modulus `q`. For a secret `s ∈ ℤ_q^n`, the LWE distribution
`A_{s,χ}` ([Reg05, §2, "Learning with errors"]; [BGV12, Definition 2]) outputs
`(a, ⟨a, s⟩ + e)` with `a` uniform in `ℤ_q^n` and `e ← χ`.

## Modelling choices (assumptions)

* **Randomness is explicit.** Algorithms take their coins (`a`, `e`) as arguments and are
  deterministic functions of them. Correctness theorems quantify over all coins satisfying
  a size bound on `e`; distributions (uniform `a`, error distribution `χ`) and the hardness
  assumption are not modelled yet, because correctness does not depend on them.
* **Errors are integers.** `e : ℤ` is cast into `ℤ_q`; its size is `|e|`.
* **Sign convention.** We use `b = ⟨a, s⟩ + e` and phase `b - ⟨a, s⟩` as in [Reg05, §5]
  ("`b - ⟨a,s⟩` is closer to 0 …") and [BGV12, Definition 2]. The ciphertext form
  `⟨c, s⟩` with `s = (1, s')` of [BGV12, §3.1] and `c₀ + c₁·s` of [FV12, §3.2] is the same
  phase with `c = (b, -a)`; scheme files convert where needed.
* **Hardness is not modelled.** The LWE assumption ([BGV12, Definition 2], [Reg05, §2])
  is a statement about distributions; it is not used by any correctness proof and will be
  added as an explicit hypothesis by the security files that need it.
-/

namespace FheSchemes.LWE

/-- **Definition.** An LWE secret `s ∈ ℤ_q^n`. -/
abbrev Secret (n q : ℕ) := Fin n → ZMod q

/-- **Definition.** An LWE sample / ciphertext `(a, b) ∈ ℤ_q^n × ℤ_q`. -/
@[ext] structure Ciphertext (n q : ℕ) where
  /-- the mask `a ∈ ℤ_q^n` -/
  a : Fin n → ZMod q
  /-- the body `b ∈ ℤ_q` -/
  b : ZMod q

variable {n q : ℕ}

/-- **Definition** (LWE sample, [Reg05, §2], [BGV12, Definition 2]). `(a, ⟨a, s⟩ + e)`. -/
def sample (s : Secret n q) (a : Fin n → ZMod q) (e : ℤ) : Ciphertext n q :=
  ⟨a, a ⬝ᵥ s + e⟩

/-- **Definition** (phase, [Reg05, §5] "Decryption"). `φ_s(a, b) = b - ⟨a, s⟩ ∈ ℤ_q`. -/
def phase (s : Secret n q) (c : Ciphertext n q) : ZMod q := c.b - c.a ⬝ᵥ s

@[simp] lemma phase_sample (s : Secret n q) (a : Fin n → ZMod q) (e : ℤ) :
    phase s (sample s a e) = e := by
  simp [phase, sample]

end FheSchemes.LWE
