/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Centered
import FheSchemes.Common.CMod
import Mathlib.Data.Rat.Floor

/-!
# CS15: the scale-invariant AGCD-based scheme (definitions)

[CS15] = J. H. Cheon, D. Stehlé, *Fully Homomorphic Encryption over the Integers Revisited*
(EUROCRYPT 2015; ePrint 2016/837, version of September 4, 2016), §3 and §4.

"This scheme is similar to the DGHV encryption scheme [DGHV10], but the plaintext message is
embedded into the ciphertext `c` as the most significant bit of `c mod p`": a ciphertext of
`m` has the form `c = q·p + r + ⌊p/2⌉·m` ([CS15, §1]).

* `ρ` bounds the bit-length of the error, `η` is the bit-length of the secret `p`, `γ` that
  of an AGCD sample, `τ` the number of public-key elements besides `x_0` ([CS15, §3]).
* `halfP p = ⌊p/2⌉`, where "`⌊x⌉` refers to the nearest integer to `x`, rounding upwards in
  case of a tie" ([CS15, §1]) — this is Mathlib's `round`.
* `IsEncOf p c r m`: "`c = r + ⌊p/2⌉·m mod p`" ([CS15, Lemma 4]), i.e.
  `c = Q·p + r + ⌊p/2⌉·m` for some integer `Q`.
* `KeyInv`: the properties of AHE.KeyGen's output that correctness uses. Each `x_i` is an
  AGCD sample `q_i·p + r_i` with `q_i ≥ 0` (as `q ← ℤ ∩ [0, X/p)`) and `|r_i| < 2^ρ` — [CS15,
  §2] "in the analysis of the primitives, we will assume that each fresh noise `r` has
  magnitude `≤ 2^ρ`"; the proof of [CS15, Lemma 4] uses `|r_i| ≤ 2^ρ − 1`. `x_0` is the
  largest and `⌊x_1/p⌉` is odd ([CS15, §3.1]).
-/

namespace FheSchemes.CS15

/-- **Definition** (`⌊p/2⌉`). -/
def halfP (p : ℕ) : ℤ := round ((p : ℚ) / 2)

/-- `⌊z/2⌉ = ⌊(z + 1)/2⌋` for an integer `z`. -/
lemma round_intCast_div_two (z : ℤ) : round ((z : ℚ) / 2) = (z + 1) / 2 := by
  rw [round_eq, show (z : ℚ) / 2 + 1 / 2 = ((z + 1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) by push_cast; ring,
    Rat.floor_intCast_div_natCast]
  rfl

lemma halfP_eq (p : ℕ) : halfP p = ((p : ℤ) + 1) / 2 := by
  rw [halfP, show ((p : ℚ)) = ((p : ℤ) : ℚ) by simp, round_intCast_div_two]

/-- `2⌊p/2⌉ = p + b` with `b = p mod 2 ∈ {0, 1}`. -/
lemma two_mul_halfP (p : ℕ) : 2 * halfP p = p + ((p : ℤ) % 2) := by
  rw [halfP_eq]; omega

/-- **Definition** ("`c = r + ⌊p/2⌉·m mod p`", [CS15, Lemmas 4–6]). -/
def IsEncOf (p : ℕ) (c r : ℤ) (m : ZMod 2) : Prop :=
  ∃ Q : ℤ, c = Q * p + r + halfP p * (m.val : ℤ)

/-- **Definition** (public key `pk = (x_0, x_1, …, x_τ)`, [CS15, §3.1]). `x` lists
`x_1, …, x_τ`; `x_1` is `x 0`. -/
structure PublicKey (τ : ℕ) where
  /-- `x_0`, the largest element, used to reduce ciphertexts. -/
  x0 : ℤ
  /-- `x_1, …, x_τ`. -/
  x : Fin τ → ℤ

/-- **Definition** (what AHE.KeyGen guarantees, [CS15, §3.1]). -/
structure KeyInv {τ : ℕ} [NeZero τ] (ρ p : ℕ) (pk : PublicKey τ) : Prop where
  near0 : ∃ q0 r0 : ℤ, pk.x0 = q0 * p + r0 ∧ |r0| < 2 ^ ρ
  near : ∀ i, ∃ qi ri : ℤ, pk.x i = qi * p + ri ∧ 0 ≤ qi ∧ |ri| < 2 ^ ρ
  odd1 : ∃ q1 r1 : ℤ, pk.x 0 = q1 * p + r1 ∧ Odd q1 ∧ 0 ≤ q1 ∧ |r1| < 2 ^ ρ
  le_x0 : ∀ i, pk.x i ≤ pk.x0

end FheSchemes.CS15
