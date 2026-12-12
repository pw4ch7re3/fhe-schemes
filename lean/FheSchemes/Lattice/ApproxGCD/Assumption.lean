/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ApproxGCD.Defs

/-!
# The approximate-GCD problems

* [DGHV10, Definition 4.1] (= [CNT12, Definition 1]): "The `(ρ, η, γ)`-approximate-gcd problem
  is: given polynomially many samples from `D_{γ,ρ}(p)` for a randomly chosen `η`-bit odd
  integer `p`, output `p`."
* [CNT12, Definition 3] (decisional approximate GCD): "For a random `η`-bit odd integer `p`,
  given polynomially many samples from `D_{γ,ρ}(p)`, and given an integer
  `z = x + b·⌊2^j·p/2^{η+1}⌉` for a given random integer `j ∈ [0, η]`, where
  `x ← D_{γ,ρ}(p)` and `b ← {0, 1}`, find `b`."

As for LWE, nothing is assumed: we define the success probability of a solver (search) and
the distinguishing advantage (decision); the number of samples `k` is a parameter.
-/

namespace FheSchemes.ApproxGCD

open PMF

/-- The `j`-th `η`-bit odd integer: `2^{η−1} + 2j + 1`, for `j < 2^{η−2}` (`η ≥ 2`). -/
def oddKey (η : ℕ) (j : Fin (2 ^ (η - 2))) : ℕ := 2 ^ (η - 1) + 2 * j + 1

lemma two_pow_pred {η : ℕ} (hη : 2 ≤ η) : 2 ^ (η - 1) = 2 * 2 ^ (η - 2) := by
  rw [← pow_succ']; congr 1; omega

lemma oddKey_odd {η : ℕ} (hη : 2 ≤ η) (j : Fin (2 ^ (η - 2))) : Odd (oddKey η j) :=
  ⟨2 ^ (η - 2) + j, by rw [oddKey, two_pow_pred hη]; ring⟩

/-- `oddKey η j` has exactly `η` bits: `2^{η−1} ≤ p < 2^η`. -/
lemma oddKey_mem {η : ℕ} (hη : 2 ≤ η) (j : Fin (2 ^ (η - 2))) :
    2 ^ (η - 1) ≤ oddKey η j ∧ oddKey η j < 2 ^ η := by
  have hj := j.isLt
  have h1 := two_pow_pred hη
  have h2 : 2 ^ η = 2 * 2 ^ (η - 1) := by rw [← pow_succ']; congr 1; omega
  constructor <;> simp only [oddKey] <;> omega

/-- **Definition** (a uniformly random `η`-bit odd integer). -/
noncomputable def keyDist (η : ℕ) : PMF ℕ := (uniform (Fin (2 ^ (η - 2)))).map (oddKey η)

/-- **Definition** (the search experiment of [DGHV10, Definition 4.1]): `p` is a random
`η`-bit odd integer; the solver `A` sees `k` samples of `D_{γ,ρ}(p)` and wins if it outputs
`p`. -/
noncomputable def searchExp (γ ρ η k : ℕ) (A : (Fin k → ℤ) → PMF ℕ) : PMF Bool :=
  (keyDist η).bind fun p => (iid (dist γ ρ p) k).bind fun xs => (A xs).map fun p' => p' = p

/-- **Definition** (success probability of an approximate-GCD solver). -/
noncomputable def searchAdv (γ ρ η k : ℕ) (A : (Fin k → ℤ) → PMF ℕ) : ℝ :=
  probTrue (searchExp γ ρ η k A)

/-- The offset `⌊2^j·p/2^{η+1}⌉` of [CNT12, Definition 3]. -/
noncomputable def offset (η p j : ℕ) : ℤ := round ((2 ^ j * p : ℚ) / 2 ^ (η + 1))

/-- **Definition** (the decisional experiment of [CNT12, Definition 3] with hidden bit `b`):
the distinguisher sees `j`, `k` samples and `z = x + b·⌊2^j·p/2^{η+1}⌉`. -/
noncomputable def decExp (γ ρ η k : ℕ) (A : Fin (η + 1) → (Fin k → ℤ) → ℤ → PMF Bool)
    (b : Bool) : PMF Bool :=
  (keyDist η).bind fun p => (iid (dist γ ρ p) k).bind fun xs =>
    (uniform (Fin (η + 1))).bind fun j => (dist γ ρ p).bind fun x =>
      A j xs (x + if b then offset η p j else 0)

/-- **Definition** (decisional approximate-GCD advantage, [CNT12, Definition 3]). Finding
`b` with probability `1/2 + ε` is the same as distinguishing `b = 1` from `b = 0` with
advantage `2ε`; we use the distinguishing form, as for LWE. -/
noncomputable def decAdv (γ ρ η k : ℕ) (A : Fin (η + 1) → (Fin k → ℤ) → ℤ → PMF Bool) : ℝ :=
  |probTrue (decExp γ ρ η k A true) - probTrue (decExp γ ρ η k A false)|

end FheSchemes.ApproxGCD
