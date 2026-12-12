/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage
import FheSchemes.Common.Centered

/-!
# The distribution `D_{γ,ρ}(p)` of near-multiples of `p`

[DGHV10, §3] (and [CNT12, §2]): "For a specific `η`-bit odd positive integer `p`, we use the
following distribution over `γ`-bit integers:
`D_{γ,ρ}(p) = { Choose q ← ℤ ∩ [0, 2^γ/p), r ← ℤ ∩ (−2^ρ, 2^ρ) : Output x = pq + r }`."

The approximate-GCD problem is not a lattice problem, but it plays the same role (the
hardness assumption under the integer schemes), so it sits next to LWE/RLWE in the
`Lattice` layer of the proof graph.

* `qCount γ p` is the number of integers in `[0, 2^γ/p)`, namely `⌊(2^γ − 1)/p⌋ + 1`.
* `noiseOf ρ j = j − (2^ρ − 1)` enumerates `(−2^ρ, 2^ρ)` by `j < 2^{ρ+1} − 1`.

We also record `[DGHV10, §2]`'s notation: `q_p(z) = ⌊z/p⌉` and `r_p(z) = z − q_p(z)·p ∈
(−p/2, p/2]`; `r_p(z)` is our `centered ((z : ZMod p))`.
-/

namespace FheSchemes.ApproxGCD

open PMF

/-- Number of integers in `[0, 2^γ/p)` for `p ≥ 1`. -/
abbrev qCount (γ p : ℕ) : ℕ := (2 ^ γ - 1) / p + 1

lemma lt_qCount_iff {γ p : ℕ} (hp : 0 < p) (q : ℕ) : q < qCount γ p ↔ q * p < 2 ^ γ := by
  have h1 : 1 ≤ 2 ^ γ := Nat.one_le_two_pow
  rw [qCount, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
  omega

/-- Number of integers in `(−2^ρ, 2^ρ)`. -/
abbrev rCount (ρ : ℕ) : ℕ := 2 * (2 ^ ρ - 1) + 1

/-- The `j`-th integer of `(−2^ρ, 2^ρ)`. -/
def noiseOf (ρ : ℕ) (j : Fin (rCount ρ)) : ℤ := (j : ℤ) - (2 ^ ρ - 1)

lemma abs_noiseOf_lt (ρ : ℕ) (j : Fin (rCount ρ)) : |noiseOf ρ j| < 2 ^ ρ := by
  have hj : (j : ℕ) < 2 * (2 ^ ρ - 1) + 1 := j.isLt
  have h1 : (1 : ℤ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
  have h2 : ((2 ^ ρ - 1 : ℕ) : ℤ) = 2 ^ ρ - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [noiseOf, abs_lt]
  constructor <;> omega

/-- **Definition** (`r ← ℤ ∩ (−2^ρ, 2^ρ)`). -/
noncomputable def noise (ρ : ℕ) : PMF ℤ := (uniform (Fin (rCount ρ))).map (noiseOf ρ)

/-- **Definition** (`D_{γ,ρ}(p)`, [DGHV10, §3], [CNT12, §2]). -/
noncomputable def dist (γ ρ p : ℕ) : PMF ℤ :=
  (uniform (Fin (qCount γ p))).bind fun q => (noise ρ).map fun r => (q : ℤ) * p + r

lemma mem_support_noise {ρ : ℕ} {r : ℤ} (h : r ∈ (noise ρ).support) : |r| < 2 ^ ρ := by
  rw [noise, support_map] at h
  obtain ⟨j, -, rfl⟩ := h
  exact abs_noiseOf_lt ρ j

/-- **Lemma.** Every sample of `D_{γ,ρ}(p)` has the form `x = q·p + r` with `0 ≤ q`,
`q·p < 2^γ` and `|r| < 2^ρ`. -/
theorem mem_support_dist {γ ρ p : ℕ} (hp : 0 < p) {x : ℤ} (hx : x ∈ (dist γ ρ p).support) :
    ∃ q : ℕ, ∃ r : ℤ, x = q * p + r ∧ q * p < 2 ^ γ ∧ |r| < 2 ^ ρ := by
  rw [dist, mem_support_bind_iff] at hx
  obtain ⟨q, -, hq⟩ := hx
  rw [support_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨q, r, rfl, (lt_qCount_iff hp q).mp q.isLt, mem_support_noise hr⟩

end FheSchemes.ApproxGCD
