/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ApproxGCD.Assumption
import FheSchemes.Common.Probability.UniformFinset
import Mathlib.Data.Nat.Squarefree

/-!
# The error-free approximate-GCD problem ([CMNT11, §3.1, §4.4, Definition 4.2])

* `primeDist η`: "a random prime `p ∈ [2^{η−1}, 2^η)`" ([CMNT11, §3.1]);
* `q0Set γ λ p`, `q0Dist`: "`q_0` is a random square free `2^λ`-rough integer in `[0, 2^γ/p)`"
  (an integer is `a`-rough when it has no prime factor smaller than `a`);
* `sampEF p ρ q_0` (`D'_ρ(p, q_0)`, [CMNT11, §4.4]): "Choose `q ← ℤ ∩ [0, q_0)`,
  `r ← ℤ ∩ (−2^ρ, 2^ρ)`: Output `x = q·p + r`", as the image of uniform coins `xEF`;
* `efSearchExp`, `efSearchAdv` (**Definition 4.2**): "For a random `η`-bit prime integer `p`,
  given `x_0 = q_0·p` where `q_0` is a random square free `2^λ`-rough integer in `[0, 2^γ/p)`,
  and polynomially many samples from `D'_ρ(p, q_0)`, output `p`."
-/

namespace FheSchemes.ApproxGCD

open PMF Finset

/-- The `η`-bit primes. -/
def etaPrimes (η : ℕ) : Finset ℕ := (Ico (2 ^ (η - 1)) (2 ^ η)).filter Nat.Prime

/-- **Definition** (a random `η`-bit prime, [CMNT11, §3.1]). -/
noncomputable def primeDist (η : ℕ) : PMF ℕ := unifFinset (etaPrimes η) 2

/-- `a`-rough: no prime factor below `a`. -/
def Rough (a q : ℕ) : Prop := ∀ ℓ ∈ q.primeFactors, a ≤ ℓ

instance (a q : ℕ) : Decidable (Rough a q) := by unfold Rough; infer_instance

/-- The admissible `q_0`: square-free, `2^λ`-rough, `q_0·p < 2^γ`. -/
def q0Set (γ lam p : ℕ) : Finset ℕ :=
  (range (2 ^ γ)).filter fun q => q * p < 2 ^ γ ∧ Squarefree q ∧ Rough (2 ^ lam) q

/-- **Definition** ("`q_0` is a random square free `2^λ`-rough integer in `[0, 2^γ/p)`"). -/
noncomputable def q0Dist (γ lam p : ℕ) : PMF ℕ := unifFinset (q0Set γ lam p) 1

/-- The coins of a sample of `D'_ρ(p, q_0)`: `q ∈ [0, q_0)` (as `ℤ_{q_0}`) and the noise. -/
abbrev CoinEF (n ρ : ℕ) := ZMod n × Fin (rCount ρ)

/-- The sample `x = q·p + r` of a coin. -/
def xEF (p ρ : ℕ) {n : ℕ} (c : CoinEF n ρ) : ℤ := ((c.1.val : ℕ) : ℤ) * p + noiseOf ρ c.2

instance (n ρ : ℕ) [NeZero n] : Nonempty (CoinEF n ρ) := ⟨(0, ⟨0, by simp [rCount]⟩)⟩

instance (n : ℕ) [NeZero n] : NeZero ((n : ℤ).toNat) := ⟨by simpa using NeZero.ne n⟩

/-- **Definition** (`D'_ρ(p, q_0)`, [CMNT11, §4.4]). -/
noncomputable def sampEF (p ρ : ℕ) (q0 : ℤ) : PMF ℤ :=
  if h : q0.toNat = 0 then PMF.pure 0 else
    haveI : NeZero q0.toNat := ⟨h⟩
    (uniform (CoinEF q0.toNat ρ)).map (xEF p ρ)

lemma sampEF_eq (p ρ : ℕ) (q0 : ℤ) [NeZero q0.toNat] :
    sampEF p ρ q0 = (uniform (CoinEF q0.toNat ρ)).map (xEF p ρ) := by
  unfold sampEF; rw [dif_neg (NeZero.ne _)]

/-- **Definition 4.2** ([CMNT11]; the search experiment): the solver `B` gets `x_0 = q_0·p` and
`k` samples of `D'_ρ(p, q_0)` and wins if it outputs `p`. -/
noncomputable def efSearchExp (γ ρ η lam k : ℕ) (B : ℤ → (Fin k → ℤ) → PMF ℕ) : PMF Bool :=
  (primeDist η).bind fun p => (q0Dist γ lam p).bind fun q0 =>
    (iid (sampEF p ρ q0) k).bind fun xs => (B ((q0 : ℤ) * p) xs).map fun p' => decide (p' = p)

/-- **Definition** (success probability of an error-free approximate-GCD solver). -/
noncomputable def efSearchAdv (γ ρ η lam k : ℕ) (B : ℤ → (Fin k → ℤ) → PMF ℕ) : ℝ :=
  probTrue (efSearchExp γ ρ η lam k B)

lemma mem_etaPrimes {η p : ℕ} : p ∈ etaPrimes η ↔ (2 ^ (η - 1) ≤ p ∧ p < 2 ^ η) ∧ p.Prime := by
  simp [etaPrimes]

lemma mem_q0Set {γ lam p q : ℕ} (hp : 0 < p) :
    q ∈ q0Set γ lam p ↔ q * p < 2 ^ γ ∧ Squarefree q ∧ Rough (2 ^ lam) q := by
  simp only [q0Set, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right q hp) h.1

end FheSchemes.ApproxGCD
