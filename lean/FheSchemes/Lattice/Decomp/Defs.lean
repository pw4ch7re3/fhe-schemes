/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRing

/-!
# Base-`B` decomposition in `R_q` (`BitDecomp` and `Powersof2` of [BGV12, §3.2])

[BGV12, §3.2]: "`BitDecomp(x ∈ R_q^n, q)` decomposes `x` into its bit representation. Namely,
write `x = Σ_{j=0}^{⌊log q⌋} 2^j·u_j`, where all of the vectors `u_j` are in `R_2^n`", and
"`Powersof2(x ∈ R_q^n, q)` outputs the vector `(x, 2·x, …, 2^{⌊log q⌋}·x)`". We use a general
base `B ≥ 2` and length `ℓ` (with `q ≤ B^ℓ`); `B = 2`, `ℓ = ⌊log q⌋ + 1` is the paper's case.

Each coefficient is lifted to its representative `x_i ∈ [0, q)` and written in base `B`:
the `j`-th digit is `⌊x_i / B^j⌋ mod B ∈ [0, B)`.
-/

namespace FheSchemes.Decomp

open NegacyclicRing

variable {Q N : ℕ} [NeZero N]

/-- **Algorithm.** The `j`-th base-`B` digit of a natural number: `⌊v / B^j⌋ mod B`. -/
def digitNat (B v j : ℕ) : ℕ := v / B ^ j % B

/-- **Algorithm** (`BitDecomp` of [BGV12, §3.2] in base `B`, one ring element). The `j`-th
digit polynomial `u_j`, whose `i`-th coefficient is the `j`-th digit of `x_i ∈ [0, q)`. -/
noncomputable def digits (B ℓ : ℕ) (x : Rq Q N) : Fin ℓ → Rq Q N := fun j =>
  ofCoeffs fun i => ((digitNat B (coeff x i).val j : ℕ) : ZMod Q)

/-- **Algorithm** (`Powersof2` of [BGV12, §3.2] in base `B`, one ring element).
`(s, B·s, …, B^{ℓ-1}·s)`. -/
noncomputable def powers (B ℓ : ℕ) (s : Rq Q N) : Fin ℓ → Rq Q N := fun j => (B : Rq Q N) ^ (j : ℕ) * s

/-- **Algorithm** (`BitDecomp` for vectors in `R_q^k`). -/
noncomputable def digitsVec {k : ℕ} (B ℓ : ℕ) (x : Fin k → Rq Q N) : Fin k → Fin ℓ → Rq Q N :=
  fun i => digits B ℓ (x i)

/-- **Algorithm** (`Powersof2` for vectors in `R_q^k`). -/
noncomputable def powersVec {k : ℕ} (B ℓ : ℕ) (s : Fin k → Rq Q N) : Fin k → Fin ℓ → Rq Q N :=
  fun i => powers B ℓ (s i)

end FheSchemes.Decomp
