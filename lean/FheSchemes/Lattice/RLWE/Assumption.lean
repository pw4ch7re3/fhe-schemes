/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Defs
import FheSchemes.Common.Probability.Advantage

/-!
# The decision-RLWE problem as a distinguishing advantage

[BGV12, Definition 4] and [FV12, Definition 1]: for a secret `s` and an error distribution
`χ` over `R`, distinguish samples `(a_i, a_i·s + e_i)` (with `a_i ← R_q` uniform, `e_i ← χ`)
from uniform samples in `R_q²`. The *RLWE assumption* is that every efficient distinguisher
has negligible advantage.

## Modelling choices

* **No axioms.** The assumption is not postulated. We define the advantage `advantage S χ k D`
  of a distinguisher `D` that sees `k` samples, and security theorems bound a scheme
  adversary's advantage by advantages of explicit distinguishers (concrete security).
* **Secret distribution is a parameter** `S : PMF R_q`. [BGV12, Definition 4] draws `s`
  uniformly; [FV12, §3.1] notes (citing [LPR10]) that `s ← χ` is equally hard, and
  `LPR.ES` uses `s ← χ` ([FV12, §3.2]). Taking `S` as a parameter covers both, and also the
  binary/ternary secrets of [FV12, Optimisation/Assumption 1].
* **Number of samples is a parameter** `k`. [FV12, §3.2]: `LPR.ES` is secure "assuming the
  hardness of RLWE given 3 samples"; our reduction uses one sample with secret `s` and two
  with secret `u`.
* Errors are integer coefficient vectors `e : Fin N → ℤ` drawn from `χ : PMF (Fin N → ℤ)`.
-/

namespace FheSchemes.RLWE

open NegacyclicRing PMF

variable {q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)]

/-- **Definition.** The uniform distribution on `R_q`, via the coefficient embedding. -/
noncomputable def uniformRq : PMF (Rq q N) :=
  (uniform (Fin N → ZMod q)).bind fun v => PMF.pure (ofCoeffs v)

omit [NeZero N] [Fact (1 < q)] in
lemma bind_uniformRq {β : Type*} (f : Rq q N → PMF β) :
    uniformRq.bind f = (uniform (Fin N → ZMod q)).bind fun v => f (ofCoeffs v) := by
  simp [uniformRq, bind_bind, pure_bind]

/-- **Theorem.** A uniform element of `R_q` stays uniform after adding a fixed `x`. -/
theorem bind_uniformRq_add {β : Type*} (x : Rq q N) (f : Rq q N → PMF β) :
    uniformRq.bind (fun a => f (a + x)) = uniformRq.bind f := by
  rw [bind_uniformRq, bind_uniformRq]
  have : ∀ v : Fin N → ZMod q, ofCoeffs v + x = ofCoeffs (v + coeff x) := fun v => by
    rw [ofCoeffs_add, ofCoeffs_coeff]
  simp_rw [this]
  exact bind_uniform_add (coeff x) (fun v => f (ofCoeffs v))

omit [NeZero N] [Fact (1 < q)] in
/-- **Theorem.** A uniform element of `R_q` stays uniform after negation. -/
theorem bind_uniformRq_neg {β : Type*} (f : Rq q N → PMF β) :
    uniformRq.bind (fun a => f (-a)) = uniformRq.bind f := by
  rw [bind_uniformRq, bind_uniformRq]
  simp_rw [← ofCoeffs_neg]
  exact bind_uniform_neg (fun v => f (ofCoeffs v))

/-- **Definition** (one RLWE sample, [BGV12, Definition 4]). `(a, a·s + e)`, `a ← R_q`,
`e ← χ`. -/
noncomputable def sampleDist (χ : PMF (Fin N → ℤ)) (s : Rq q N) : PMF (Rq q N × Rq q N) :=
  uniformRq.bind fun a => χ.bind fun e => PMF.pure (a, a * s + ofIntCoeffs e)

/-- **Definition.** One uniform sample of `R_q²`. -/
noncomputable def uniformPair : PMF (Rq q N × Rq q N) :=
  uniformRq.bind fun a => uniformRq.bind fun b => PMF.pure (a, b)

/-- **Definition** (the "real" distribution). Draw `s ← S`, then `k` independent samples. -/
noncomputable def realDist (S : PMF (Rq q N)) (χ : PMF (Fin N → ℤ)) (k : ℕ) :
    PMF (Fin k → Rq q N × Rq q N) :=
  S.bind fun s => iid (sampleDist χ s) k

/-- **Definition** (the "ideal" distribution). `k` independent uniform samples of `R_q²`. -/
noncomputable def idealDist (k : ℕ) : PMF (Fin k → Rq q N × Rq q N) :=
  iid uniformPair k

/-- **Definition** (decision-RLWE advantage, [BGV12, Definition 4], [FV12, Definition 1]). -/
noncomputable def advantage (S : PMF (Rq q N)) (χ : PMF (Fin N → ℤ)) (k : ℕ)
    (D : (Fin k → Rq q N × Rq q N) → PMF Bool) : ℝ :=
  distAdv D (realDist S χ k) (idealDist k)

end FheSchemes.RLWE
