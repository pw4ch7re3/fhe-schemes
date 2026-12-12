/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Decomp.Vec
import FheSchemes.Common.Centered

/-!
# The GSW scheme: keys and ciphertexts  ([GSW13, §1.3, §3.1])

[GSW13, §3.1]: `ℓ = ⌊log q⌋ + 1`, `N = (n+1)·ℓ`, secret key `s = (1, −t₁, …, −t_n) ∈ ℤ_q^{n+1}`
and `v = Powersof2(s)` (the "approximate eigenvector"). A ciphertext is an `N × N` matrix `C`
with `C · v = μ · v + e` for a small error `e` ([GSW13, §1.3.1]). We use a base `B` and length
`ℓ` with `q ≤ B^ℓ` (`B = 2` in the paper) and index `ℤ_q^N` by `Fin (n+1) × Fin ℓ`.

* `gswKey t = (1, −t)` and `eigen B ℓ t = Powersof2(gswKey t)`.
* `IsGSW B ℓ t C μ E` : `C` is *flat* (all entries `< B`; "B-strongly-bounded" of
  [GSW13, §1.3.3] for `B = 2`: entries in `{0, 1}`) and `C · v = μ · v + e` with an integer
  error `|e_x| ≤ E`. The message `μ ∈ ℤ` is read in `ℤ_q`.
-/

namespace FheSchemes.GSW

open Matrix Decomp

variable {q n : ℕ}

/-- Indices of `ℤ_q^N`, `N = (n+1)·ℓ`. -/
abbrev Idx (n ℓ : ℕ) := Fin (n + 1) × Fin ℓ

/-- **Definition** ([GSW13, §3.1] `SecretKeyGen`). `s = (1, −t₁, …, −t_n)`. -/
def gswKey (t : Fin n → ZMod q) : Fin (n + 1) → ZMod q := Fin.cons 1 (-t)

/-- **Definition** ([GSW13, §3.1]). The approximate eigenvector `v = Powersof2(s)`. -/
def eigen (B ℓ : ℕ) (t : Fin n → ZMod q) : Idx n ℓ → ZMod q := powersOf B ℓ (gswKey t)

/-- **Definition** ([GSW13, §1.3.1, §1.3.3]). `C` is a flat GSW encryption of `μ` under
`v = Powersof2(1, −t)` with error at most `E`. -/
def IsGSW (B ℓ : ℕ) (t : Fin n → ZMod q) (C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) (μ : ℤ)
    (E : ℤ) : Prop :=
  (∀ r c, (C r c).val < B) ∧
    ∃ e : Idx n ℓ → ℤ, (∀ x, |e x| ≤ E) ∧
      C *ᵥ eigen B ℓ t = (μ : ZMod q) • eigen B ℓ t + fun x => (e x : ZMod q)

theorem eigen_zero (B ℓ : ℕ) (t : Fin n → ZMod q) (j : Fin ℓ) :
    eigen B ℓ t (0, j) = (B : ZMod q) ^ (j : ℕ) := by
  simp [eigen, powersOf, gswKey]

end FheSchemes.GSW
