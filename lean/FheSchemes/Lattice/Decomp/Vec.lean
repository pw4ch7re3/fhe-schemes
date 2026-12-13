/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Decomp.Correctness

/-!
# `BitDecomp`, `BitDecomp⁻¹`, `Flatten` and `Powersof2` on `ℤ_q^k`  ([GSW13, §1.3.3, §2.3])

[GSW13, §1.3.3]: for `a ∈ ℤ_q^k`, `ℓ = ⌊log₂ q⌋ + 1` and `N = k·ℓ`,
`BitDecomp(a) = (a_{1,0}, …, a_{1,ℓ−1}, …, a_{k,ℓ−1})` (the bits of each `a_i`, least significant
first), `BitDecomp⁻¹(a′) = (∑_j 2^j a′_{1,j}, …, ∑_j 2^j a′_{k,j})` ("well-defined even when the
input is not a 0/1 vector"), `Flatten(a′) = BitDecomp(BitDecomp⁻¹(a′))` and
`Powersof2(b) = (b_1, 2b_1, …, 2^{ℓ−1} b_1, …, 2^{ℓ−1} b_k)`; on matrices they act row by row.
We use a base `B ≥ 2` and any length `ℓ` with `q ≤ B^ℓ` ("BitDecomp could alternatively
decompose with respect to bases other than 2", [GSW13, §3.3]), and index `ℤ_q^N` by
`Fin k × Fin ℓ` (the pair `(i, j)` is the paper's position `i·ℓ + j`).

* `bitDecompInv_bitDecomp`, `dotProduct_bitDecomp_powers` : `⟨BitDecomp(a), Powersof2(b)⟩ = ⟨a, b⟩`.
* `dotProduct_powers_eq` : `⟨a′, Powersof2(b)⟩ = ⟨BitDecomp⁻¹(a′), b⟩`.
* `dotProduct_flatten_powers`, `flattenM_mulVec_powers` : `⟨Flatten(a′), Powersof2(b)⟩ =
  ⟨a′, Powersof2(b)⟩`, so `Flatten(C) · v = C · v` for `v = Powersof2(s)`.
* `val_bitDecomp_lt` : all digits are `< B` (`0/1` for `B = 2`).
-/

namespace FheSchemes.Decomp

open Matrix

variable {q : ℕ} [NeZero q] {k ℓ : ℕ}

/-- **Algorithm** (`BitDecomp` of [GSW13, §1.3.3], base `B`). -/
def bitDecomp (B ℓ : ℕ) (a : Fin k → ZMod q) : Fin k × Fin ℓ → ZMod q :=
  fun x => (digitNat B (a x.1).val x.2 : ZMod q)

/-- **Algorithm** (`BitDecomp⁻¹` of [GSW13, §1.3.3], base `B`). -/
def bitDecompInv (B ℓ : ℕ) (a' : Fin k × Fin ℓ → ZMod q) : Fin k → ZMod q :=
  fun i => ∑ j : Fin ℓ, (B : ZMod q) ^ (j : ℕ) * a' (i, j)

/-- **Algorithm** (`Flatten` of [GSW13, §1.3.3]). -/
def flatten (B ℓ : ℕ) (a' : Fin k × Fin ℓ → ZMod q) : Fin k × Fin ℓ → ZMod q :=
  bitDecomp B ℓ (bitDecompInv B ℓ a')

/-- **Algorithm** (`Powersof2` of [GSW13, §1.3.3], base `B`). -/
def powersOf (B ℓ : ℕ) (b : Fin k → ZMod q) : Fin k × Fin ℓ → ZMod q :=
  fun x => (B : ZMod q) ^ (x.2 : ℕ) * b x.1

/-- `BitDecomp` of every row of a matrix. -/
def bitDecompM {ρ : Type*} (B ℓ : ℕ) (M : Matrix ρ (Fin k) (ZMod q)) :
    Matrix ρ (Fin k × Fin ℓ) (ZMod q) := fun r => bitDecomp B ℓ (M r)

/-- `Flatten` of every row of a matrix ([GSW13, §1.3.3]). -/
def flattenM {ρ : Type*} (B ℓ : ℕ) (C : Matrix ρ (Fin k × Fin ℓ) (ZMod q)) :
    Matrix ρ (Fin k × Fin ℓ) (ZMod q) := fun r => flatten B ℓ (C r)

/-- **Theorem.** `BitDecomp⁻¹ ∘ BitDecomp = id` when `q ≤ B^ℓ`. -/
theorem bitDecompInv_bitDecomp {B : ℕ} (hB : q ≤ B ^ ℓ) (a : Fin k → ZMod q) :
    bitDecompInv B ℓ (bitDecomp B ℓ a) = a := by
  funext i
  simp only [bitDecompInv, bitDecomp]
  have hv : (a i).val < B ^ ℓ := lt_of_lt_of_le (ZMod.val_lt _) hB
  have := sum_digitNat_mul_pow B (a i).val ℓ
  rw [Nat.mod_eq_of_lt hv] at this
  conv_rhs => rw [← ZMod.natCast_zmod_val (a i), ← this]
  push_cast
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NeZero q] in
/-- **Theorem** ([GSW13, §1.3.3], second fact). `⟨a′, Powersof2(b)⟩ = ⟨BitDecomp⁻¹(a′), b⟩`. -/
theorem dotProduct_powers_eq {B : ℕ} (a' : Fin k × Fin ℓ → ZMod q) (b : Fin k → ZMod q) :
    a' ⬝ᵥ powersOf B ℓ b = bitDecompInv B ℓ a' ⬝ᵥ b := by
  simp only [dotProduct, Fintype.sum_prod_type, bitDecompInv, powersOf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem** ([GSW13, §1.3.3], first fact). `⟨BitDecomp(a), Powersof2(b)⟩ = ⟨a, b⟩`. -/
theorem dotProduct_bitDecomp_powers {B : ℕ} (hB : q ≤ B ^ ℓ) (a b : Fin k → ZMod q) :
    bitDecomp B ℓ a ⬝ᵥ powersOf B ℓ b = a ⬝ᵥ b := by
  rw [dotProduct_powers_eq, bitDecompInv_bitDecomp hB]

/-- **Theorem** ([GSW13, §1.3.3], second fact). `⟨Flatten(a′), Powersof2(b)⟩ = ⟨a′, Powersof2(b)⟩`. -/
theorem dotProduct_flatten_powers {B : ℕ} (hB : q ≤ B ^ ℓ) (a' : Fin k × Fin ℓ → ZMod q)
    (b : Fin k → ZMod q) : flatten B ℓ a' ⬝ᵥ powersOf B ℓ b = a' ⬝ᵥ powersOf B ℓ b := by
  rw [flatten, dotProduct_bitDecomp_powers hB, dotProduct_powers_eq]

/-- **Theorem** ([GSW13, §1.3.3]). `Flatten(C) · v = C · v` for `v = Powersof2(s)`. -/
theorem flattenM_mulVec_powers {ρ : Type*} {B : ℕ} (hB : q ≤ B ^ ℓ)
    (C : Matrix ρ (Fin k × Fin ℓ) (ZMod q)) (s : Fin k → ZMod q) :
    flattenM B ℓ C *ᵥ powersOf B ℓ s = C *ᵥ powersOf B ℓ s := by
  funext r
  simp only [mulVec, flattenM]
  exact dotProduct_flatten_powers hB _ _

/-- **Theorem.** `BitDecomp(M) · Powersof2(s) = M · s`. -/
theorem bitDecompM_mulVec_powers {ρ : Type*} {B : ℕ} (hB : q ≤ B ^ ℓ)
    (M : Matrix ρ (Fin k) (ZMod q)) (s : Fin k → ZMod q) :
    bitDecompM B ℓ M *ᵥ powersOf B ℓ s = M *ᵥ s := by
  funext r
  simp only [mulVec, bitDecompM]
  exact dotProduct_bitDecomp_powers hB _ _

omit [NeZero q] in
/-- **Theorem.** Every digit of `BitDecomp` is `< B` (as a representative in `[0, q)`). -/
theorem val_bitDecomp_lt {B : ℕ} (hB0 : 0 < B) (hBq : B ≤ q) (a : Fin k → ZMod q)
    (x : Fin k × Fin ℓ) : (bitDecomp B ℓ a x).val < B := by
  have h := digitNat_lt hB0 (a x.1).val x.2
  simp only [bitDecomp]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h hBq)]
  exact h

omit [NeZero q] in
theorem val_flatten_lt {B : ℕ} (hB0 : 0 < B) (hBq : B ≤ q) (a' : Fin k × Fin ℓ → ZMod q)
    (x : Fin k × Fin ℓ) : (flatten B ℓ a' x).val < B :=
  val_bitDecomp_lt hB0 hBq _ x

end FheSchemes.Decomp
