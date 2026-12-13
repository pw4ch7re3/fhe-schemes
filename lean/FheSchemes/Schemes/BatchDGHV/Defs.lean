/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CRT
import FheSchemes.Common.Centered
import FheSchemes.Common.ArithCircuit

/-!
# Batch DGHV: definitions ([CLT13, §3.1, App. A])

[CLT13] = Coron, Lepoint, Tibouchi, *Batch Fully Homomorphic Encryption over the Integers*
(ePrint 2013/036).

* Parameters ([CLT13, §2, §3.1–3.2]): `λ`, `ℓ` (number of slots), `τ`, `γ`, `η`, `ρ`, `ρ'`,
  `α`, `α'`.
* `δ i j` (footnote 7): the Kronecker delta.
* `PublicKey`: "`pk = ⟨x_0, (x_i)_{1⩽i⩽τ}, (x'_i)_{0⩽i⩽ℓ−1}, (Π_i)_{0⩽i⩽ℓ−1}⟩`" and
  "`sk = (p_j)_{0⩽j⩽ℓ−1}`" ([CLT13, §3.1]). Indices of `x_i` are shifted to `Fin τ`.
* `KeyInv`: what KeyGen guarantees and what correctness uses: `p_j ∣ x_0`,
  "`x_i mod p_j = 2r_{i,j}`" with `r_{i,j} ∈ (−2^{ρ'−1}, 2^{ρ'−1})`,
  "`x'_i mod p_j = 2r'_{i,j} + δ_{i,j}`" with `r'_{i,j} ∈ (−2^ρ, 2^ρ)`,
  "`Π_i mod p_j = 2ϖ_{i,j} + δ_{i,j}·2^{ρ'+1}`" with `ϖ_{i,j} ∈ (−2^ρ, 2^ρ)`.
  (Proved for KeyGen in `FheSchemes.Schemes.BatchDGHV.Correctness`.)
* `Permitted` ([CLT13, App. A]): "a permitted circuit [is] one where for any `i ⩾ 1` and any
  set of integers inputs less than `ℓ^i·2^{i(α'+ρ'+2)}` in absolute value, the generalized
  circuit's output has absolute value at most `2^{i(η−3−n)}` with `n = ⌈log₂(λ+1)⌉`".
  As in [DGHV10], a circuit is represented by its generalization to the integers, the integer
  polynomial it computes (for a gate-by-gate circuit `C : ACirc t` this is `C.toPoly`).
-/

namespace FheSchemes.BatchDGHV

/-- **Definition** (Kronecker delta, [CLT13, footnote 7]). -/
def δ {ℓ : ℕ} (i j : Fin ℓ) : ℤ := if i = j then 1 else 0

/-- **Definition** (public key, [CLT13, §3.1]). -/
structure PublicKey (ℓ τ : ℕ) where
  /-- `x_0 = q_0·π`. -/
  x0 : ℤ
  /-- `x_1, …, x_τ` (encryptions of `0`). -/
  x : Fin τ → ℤ
  /-- `x'_0, …, x'_{ℓ−1}` (`x'_i` encrypts the `i`-th unit vector). -/
  x' : Fin ℓ → ℤ
  /-- `Π_0, …, Π_{ℓ−1}`. -/
  Pi : Fin ℓ → ℤ

/-- **Definition** (what KeyGen guarantees, [CLT13, §3.1]). -/
structure KeyInv {ℓ τ : ℕ} (ρ ρ' : ℕ) (p : Fin ℓ → ℕ) (pk : PublicKey ℓ τ) : Prop where
  x0_pos : 0 < pk.x0
  dvd_x0 : ∀ j, (p j : ℤ) ∣ pk.x0
  x : ∀ i j, ∃ r : ℤ, 2 * |r| < 2 ^ ρ' ∧ pk.x i ≡ 2 * r [ZMOD p j]
  x' : ∀ i j, ∃ r : ℤ, |r| < 2 ^ ρ ∧ pk.x' i ≡ 2 * r + δ i j [ZMOD p j]
  Pi : ∀ i j, ∃ w : ℤ, |w| < 2 ^ ρ ∧ pk.Pi i ≡ 2 * w + δ i j * 2 ^ (ρ' + 1) [ZMOD p j]

/-- **Definition** (permitted circuit, [CLT13, App. A]). -/
def Permitted {t : ℕ} (ℓ α' ρ' η n : ℕ) (f : MvPolynomial (Fin t) ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ x : Fin t → ℤ,
    (∀ k, |x k| < (ℓ : ℤ) ^ i * 2 ^ (i * (α' + ρ' + 2))) →
      |MvPolynomial.eval x f| ≤ 2 ^ (i * (η - 3 - n))

end FheSchemes.BatchDGHV
