/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage

/-!
# The decision AGCD problem of [CS15, Definition 1]

"Let `p, X ≥ 1`, and `φ` a distribution over `ℤ` (that can depend on `p`). We define
`A^{AGCD}_{X,φ}(p)` as the distribution over `ℤ` obtained by sampling `q ← ℤ ∩ [0, X/p)` and
`r ← φ`, and returning `x = q·p + r`. Let `D` be a distribution over `ℤ ∩ [0, X)`.
`AGCD_{X,φ}(D)` consists in distinguishing, given arbitrarily many independent samples,
between the uniform distribution over `ℤ ∩ [0, X)` and the distribution `A^{AGCD}_{X,φ}(p)`
for a fixed `p ← D`. … We say that an algorithm `A` is an `(ε₁, ε₂)`-distinguisher for
`AGCD_{X,φ}(D)` if, with probability `≥ ε₂` over the randomness of `p ← D`, its distinguishing
advantage between `A^{AGCD}_{X,φ}(p)` and `U(ℤ ∩ [0, X))` is `≥ ε₁`." ([CS15, §2])

* `quotCount X p = ⌈X/p⌉ = |ℤ ∩ [0, X/p)|` (for `X, p ≥ 1`).
* `sampleCS X φ p`: `A^{AGCD}_{X,φ}(p)`; `unifX X`: `U(ℤ ∩ [0, X))`.
* `decAdvCS X φ p m A`: the advantage of `A` with `m` samples, for a fixed `p`.
* `IsDistinguisher`: the `(ε₁, ε₂)`-distinguisher notion.
-/

namespace FheSchemes.ApproxGCD

open PMF

/-- **Definition.** `|ℤ ∩ [0, X/p)| = ⌈X/p⌉`. -/
def quotCount (X p : ℕ) : ℕ := (X - 1) / p + 1

lemma lt_quotCount_iff {X p : ℕ} (hX : 1 ≤ X) (hp : 0 < p) (q : ℕ) :
    q < quotCount X p ↔ q * p < X := by
  unfold quotCount
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
  omega

instance (X p : ℕ) : NeZero (quotCount X p) := ⟨Nat.succ_ne_zero _⟩

/-- **Definition** (`A^{AGCD}_{X,φ}(p)`, [CS15, Definition 1]). -/
noncomputable def sampleCS (X : ℕ) (φ : PMF ℤ) (p : ℕ) : PMF ℤ :=
  (uniform (Fin (quotCount X p))).bind fun q => φ.map fun r => ((q : ℕ) : ℤ) * p + r

/-- **Definition** (`U(ℤ ∩ [0, X))`). -/
noncomputable def unifX (X : ℕ) [NeZero X] : PMF ℤ := (uniform (Fin X)).map fun u => ((u : ℕ) : ℤ)

/-- **Definition** (distinguishing advantage with `m` samples, fixed `p`). -/
noncomputable def decAdvCS (X : ℕ) [NeZero X] (φ : PMF ℤ) (p m : ℕ)
    (A : (Fin m → ℤ) → PMF Bool) : ℝ :=
  distAdv A (iid (sampleCS X φ p) m) (iid (unifX X) m)

/-- **Definition** (`(ε₁, ε₂)`-distinguisher for `AGCD^m_{X,φ}(D)`, [CS15, Definition 1]). -/
def IsDistinguisher (X : ℕ) [NeZero X] (φ : PMF ℤ) (D : PMF ℕ) (m : ℕ)
    (A : (Fin m → ℤ) → PMF Bool) (ε₁ ε₂ : ℝ) : Prop :=
  ε₂ ≤ (D.toOuterMeasure {p | ε₁ ≤ decAdvCS X φ p m A}).toReal

end FheSchemes.ApproxGCD
