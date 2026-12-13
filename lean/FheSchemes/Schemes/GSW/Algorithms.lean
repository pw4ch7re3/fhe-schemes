/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round

/-!
# GSW algorithms  ([GSW13, §3.1, §3.3])

Coins are explicit arguments: the uniform matrix `B ∈ ℤ_q^{m×n}` and errors `e ∈ ℤ^m` of
`PublicKeyGen`, and the binary matrix `R ∈ {0,1}^{N×m}` of `Enc`.

* `publicKeyGen` : `A = [b | B]` with `b = B t + e`, so that `A · s = e`.
* `enc` : `C = Flatten(μ · I_N + BitDecomp(R · A))`.
* `dec` : with `v_{(0,j)} = B^j`, output `⌊x / B^j⌉` for `x = ⟨C_{(0,j)}, v⟩` (centered).
* `multConst`, `add`, `mult`, `nand` : `Flatten(M_α · C)` with `M_α = Flatten(α · I_N)`,
  `Flatten(C₁ + C₂)`, `Flatten(C₁ · C₂)`, `Flatten(I_N − C₁ · C₂)`.
-/

namespace FheSchemes.GSW

open Matrix Decomp

variable {q n m : ℕ}

/-- **Algorithm** ([GSW13, §3.1] `PublicKeyGen`). `A = [b | B]`, `b = B · t + e`. -/
def publicKeyGen (t : Fin n → ZMod q) (Bm : Matrix (Fin m) (Fin n) (ZMod q)) (e : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun r => Fin.cons (Bm r ⬝ᵥ t + (e r : ZMod q)) (Bm r)

/-- The `0/1` matrix of a Boolean matrix. -/
def boolMat {ρ κ : Type*} (R : Matrix ρ κ Bool) : Matrix ρ κ (ZMod q) :=
  fun i j => if R i j then 1 else 0

/-- **Algorithm** ([GSW13, §3.1] `Enc`). `C = Flatten(μ · I_N + BitDecomp(R · A))`. -/
def enc (B ℓ : ℕ) (A : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (μ : ℤ)
    (R : Matrix (Idx n ℓ) (Fin m) Bool) : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q) :=
  flattenM B ℓ ((μ : ZMod q) • (1 : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) +
    bitDecompM B ℓ (boolMat R * A))

/-- **Algorithm** ([GSW13, §3.1] `Dec`) using row `(0, j)`, whose eigenvector entry is `B^j`:
`⌊x / B^j⌉` with `x = ⟨C_{(0,j)}, v⟩` taken centered. -/
noncomputable def dec (B ℓ : ℕ) (t : Fin n → ZMod q) (j : Fin ℓ)
    (C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) : ℤ :=
  round ((centered ((C *ᵥ eigen B ℓ t) (0, j)) : ℝ) / ((B : ℝ) ^ (j : ℕ)))

/-- **Algorithm** ([GSW13, §3.3] `MultConst`). -/
def multConst (B ℓ : ℕ) (α : ℤ) (C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) :
    Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q) :=
  flattenM B ℓ (flattenM B ℓ ((α : ZMod q) • (1 : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q))) * C)

/-- **Algorithm** ([GSW13, §3.3] `Add`). -/
def add (B ℓ : ℕ) (C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) :
    Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q) :=
  flattenM B ℓ (C₁ + C₂)

/-- **Algorithm** ([GSW13, §3.3] `Mult`). -/
def mult (B ℓ : ℕ) (C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) :
    Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q) :=
  flattenM B ℓ (C₁ * C₂)

/-- **Algorithm** ([GSW13, §3.3] `NAND`). -/
def nand (B ℓ : ℕ) (C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) :
    Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q) :=
  flattenM B ℓ (1 - C₁ * C₂)

end FheSchemes.GSW
