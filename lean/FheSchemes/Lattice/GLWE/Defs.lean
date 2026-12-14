/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Defs
import Mathlib.Data.Matrix.Mul

/-!
# General LWE (GLWE): samples and the phase ([BGV12, Definition 5])

**[BGV12, Definition 5] (GLWE).** For a dimension `n`, `f(x) = x^d + 1`, `R = ℤ[x]/(f(x))`,
`R_q = R/qR` and an error distribution `χ` over `R`: draw `s ← R_q^n`, then samples
`(a_i, b_i) ∈ R_q^{n+1}` with `a_i ← R_q^n` uniform, `e_i ← χ` and `b_i = ⟨a_i, s⟩ + e_i`.
"LWE is simply GLWE instantiated with `d = 1`. RLWE is GLWE instantiated with `n = 1`."

We write `k` for the paper's `n` and `N` for its `d`, as elsewhere in this project. The
RLWE case `k = 1` is related to `FheSchemes.RLWE` in `Lattice/GLWE/Assumption`.
-/

namespace FheSchemes.GLWE

open NegacyclicRing RLWE

/-- **Definition.** A GLWE secret `s ∈ R_q^k`. -/
abbrev Secret (k q N : ℕ) := Fin k → Rq q N

/-- **Definition.** A GLWE sample / ciphertext `(a, b) ∈ R_q^k × R_q`. -/
@[ext] structure Ciphertext (k q N : ℕ) where
  /-- the mask `a ∈ R_q^k` -/
  a : Fin k → Rq q N
  /-- the body `b ∈ R_q` -/
  b : Rq q N

variable {k q N : ℕ}

/-- **Definition** (GLWE sample, [BGV12, Definition 5]). `(a, ⟨a, s⟩ + e)`. -/
noncomputable def sample (s : Secret k q N) (a : Fin k → Rq q N) (e : Fin N → ℤ) :
    Ciphertext k q N :=
  ⟨a, a ⬝ᵥ s + ofIntCoeffs e⟩

/-- **Definition** (phase). `b - ⟨a, s⟩`. -/
noncomputable def phase (s : Secret k q N) (c : Ciphertext k q N) : Rq q N := c.b - c.a ⬝ᵥ s

@[simp] lemma phase_sample (s : Secret k q N) (a : Fin k → Rq q N) (e : Fin N → ℤ) :
    phase s (sample s a e) = ofIntCoeffs e := by
  simp [phase, sample]

/-- The phase is linear in the ciphertext. -/
lemma phase_add (s : Secret k q N) (c c' : Ciphertext k q N) :
    phase s ⟨c.a + c'.a, c.b + c'.b⟩ = phase s c + phase s c' := by
  simp only [phase, add_dotProduct]; ring

/-- For `k = 1` a GLWE sample is an RLWE sample ([BGV12, §3.1]: "RLWE is GLWE instantiated
with `n = 1`"). -/
lemma sample_one (s : Rq q N) (a : Rq q N) (e : Fin N → ℤ) :
    sample (fun _ : Fin 1 => s) (fun _ => a) e = ⟨fun _ => a, (RLWE.sample s a e).b⟩ := by
  simp [sample, RLWE.sample, dotProduct, mul_comm]

end FheSchemes.GLWE
