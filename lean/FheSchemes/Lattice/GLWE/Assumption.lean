/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.Defs
import FheSchemes.Lattice.RLWE.Assumption

/-!
# The decision-GLWE problem as a distinguishing advantage ([BGV12, Definition 5])

"The `GLWE_{n,f,q,χ}` problem is to distinguish the following two distributions: In the first
distribution, one samples `(a_i, b_i)` uniformly from `R_q^{n+1}`. In the second
distribution, one first draws `s ← R_q^n` uniformly and then samples `(a_i, b_i) ∈ R_q^{n+1}`
by sampling `a_i ← R_q^n` uniformly, `e_i ← χ`, and setting `b_i = ⟨a_i, s⟩ + e_i`."

As for LWE and RLWE, the assumption is the definition of an advantage (no axiom), with the
secret distribution `S` and the number of samples `m` as parameters.

* `advantage_one` : for `k = 1`, every RLWE distinguisher is a GLWE distinguisher with the
  same advantage ("RLWE is GLWE instantiated with `n = 1`", [BGV12, §3.1]).
-/

namespace FheSchemes.GLWE

open PMF NegacyclicRing

variable {k q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)]

/-- **Definition.** A uniform element of `R_q^k`. -/
noncomputable def uniformVec (k : ℕ) : PMF (Fin k → Rq q N) := iid RLWE.uniformRq k

/-- **Definition** (one GLWE sample, [BGV12, Definition 5]). -/
noncomputable def sampleDist (χ : PMF (Fin N → ℤ)) (s : Secret k q N) :
    PMF (Ciphertext k q N) :=
  (uniformVec k).bind fun a => χ.bind fun e => PMF.pure (sample s a e)

/-- **Definition.** One uniform sample of `R_q^{k+1}`. -/
noncomputable def uniformSample : PMF (Ciphertext k q N) :=
  (uniformVec k).bind fun a => RLWE.uniformRq.bind fun b => PMF.pure ⟨a, b⟩

/-- **Definition** (the "real" distribution). -/
noncomputable def realDist (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) (m : ℕ) :
    PMF (Fin m → Ciphertext k q N) :=
  S.bind fun s => iid (sampleDist χ s) m

/-- **Definition** (the "ideal" distribution). -/
noncomputable def idealDist (m : ℕ) : PMF (Fin m → Ciphertext k q N) := iid uniformSample m

/-- **Definition** (decision-GLWE advantage, [BGV12, Definition 5]). -/
noncomputable def advantage (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) (m : ℕ)
    (D : (Fin m → Ciphertext k q N) → PMF Bool) : ℝ :=
  distAdv D (realDist S χ m) (idealDist m)

/-- **Definition.** A `k = 1` GLWE sample as an RLWE sample. -/
def toRLWE (c : Ciphertext 1 q N) : Rq q N × Rq q N := (c.a 0, c.b)

omit [NeZero N] [Fact (1 < q)] in
lemma uniformVec_one {β : Type*} (f : (Fin 1 → Rq q N) → PMF β) :
    (uniformVec 1).bind f = RLWE.uniformRq.bind fun a => f fun _ => a := by
  simp only [uniformVec, iid, bind_bind, PMF.pure_bind]
  congr 1; funext a; congr 1; funext i
  rw [Fin.fin_one_eq_zero i]; rfl

omit [NeZero N] [Fact (1 < q)] in
/-- **Theorem** ([BGV12, §3.1], RLWE is GLWE with `n = 1`). An RLWE distinguisher `D`,
composed with `toRLWE`, has the same GLWE advantage (secret `s` embedded as `(s)`). -/
theorem advantage_one (S : PMF (Rq q N)) (χ : PMF (Fin N → ℤ)) (m : ℕ)
    (D : (Fin m → Rq q N × Rq q N) → PMF Bool) :
    advantage (S.bind fun s => PMF.pure fun _ : Fin 1 => s) χ m
        (fun smp => D fun i => toRLWE (smp i))
      = RLWE.advantage S χ m D := by
  have hD : (fun smp : Fin m → Ciphertext 1 q N => D fun i => toRLWE (smp i))
      = fun smp => (PMF.pure fun i => toRLWE (smp i)).bind D := by
    funext smp; rw [pure_bind]
  rw [advantage, hD, ← distAdv_bind, RLWE.advantage]
  congr 1
  · simp only [realDist, bind_bind, PMF.pure_bind, RLWE.realDist]
    refine congrArg S.bind (funext fun s => ?_)
    rw [iid_bind_pure_comp]
    congr 1
    simp only [sampleDist, RLWE.sampleDist, bind_bind, PMF.pure_bind, uniformVec_one]
    simp [toRLWE, sample, dotProduct]
  · simp only [idealDist, RLWE.idealDist]
    rw [iid_bind_pure_comp]
    congr 1
    simp only [uniformSample, RLWE.uniformPair, bind_bind, PMF.pure_bind, uniformVec_one]
    rfl

end FheSchemes.GLWE
