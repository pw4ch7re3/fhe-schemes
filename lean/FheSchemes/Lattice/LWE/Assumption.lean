/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWE.Defs
import FheSchemes.Common.Probability.Advantage

/-!
# The decision-LWE problem as a distinguishing advantage

[BGV12, Definition 2]: distinguish `k` samples `(a_i, ⟨a_i, s⟩ + e_i)` (with `a_i ← ℤ_q^n`
uniform, `e_i ← χ`) from uniform samples in `ℤ_q^{n+1}`. [Reg05, §2] defines the
distribution `A_{s,χ}` and the (search) problem; [Reg05, §4] shows the decision version is
as hard for prime `q`.

As for RLWE (`FheSchemes.Lattice.RLWE.Assumption`) the assumption is not an axiom: we define
the advantage of a distinguisher, with the secret distribution `S` and the number of
samples `k` as parameters ([BGV12, Definition 2] draws `s` uniformly; [BGV12, §2.1] notes,
citing Applebaum et al., that `s ← χ^n` is equally hard).
-/

namespace FheSchemes.LWE

open PMF

variable {n q : ℕ} [NeZero q]

/-- **Definition** (one sample of `A_{s,χ}`, [Reg05, §2], [BGV12, Definition 2]). -/
noncomputable def sampleDist (χ : PMF ℤ) (s : Secret n q) : PMF (Ciphertext n q) :=
  (uniform (Fin n → ZMod q)).bind fun a => χ.bind fun e => PMF.pure (sample s a e)

/-- **Definition.** One uniform sample of `ℤ_q^n × ℤ_q`. -/
noncomputable def uniformSample : PMF (Ciphertext n q) :=
  (uniform (Fin n → ZMod q)).bind fun a => (uniform (ZMod q)).bind fun b => PMF.pure ⟨a, b⟩

/-- **Definition** (the "real" distribution). -/
noncomputable def realDist (S : PMF (Secret n q)) (χ : PMF ℤ) (k : ℕ) :
    PMF (Fin k → Ciphertext n q) :=
  S.bind fun s => iid (sampleDist χ s) k

/-- **Definition** (the "ideal" distribution). -/
noncomputable def idealDist (k : ℕ) : PMF (Fin k → Ciphertext n q) := iid uniformSample k

/-- **Definition** (decision-LWE advantage, [BGV12, Definition 2]). -/
noncomputable def advantage (S : PMF (Secret n q)) (χ : PMF ℤ) (k : ℕ)
    (D : (Fin k → Ciphertext n q) → PMF Bool) : ℝ :=
  distAdv D (realDist S χ k) (idealDist k)

end FheSchemes.LWE
