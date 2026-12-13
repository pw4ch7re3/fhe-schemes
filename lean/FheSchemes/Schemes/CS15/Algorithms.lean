/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Defs
import FheSchemes.Schemes.DGHV.Algorithms

/-!
# CS15 algorithms ([CS15, §3.1, §4.1])

* **AHE.KeyGen**(λ): "Sample `p ← D*_σ`. For `0 ≤ i ≤ τ`, sample `x_i ← A^{AGCD}_{X,⌊D_α⌉}(p)`.
  Relabel so that `x_0` is the largest and `x_1` has an odd `⌊x_1/p⌉`, and restart if we cannot
  find such an `x_1`. Output the secret key `sk = p` and the public key `pk = (x_0, …, x_τ)`."
  Coins are explicit: `keyGen p xs` returns `none` when KeyGen restarts. The paper does not
  say how ties are broken nor which `x_i` with odd `⌊x_i/p⌉` becomes `x_1`: `x_0` is the
  first largest coin (`topIdx`), the other coins keep their order (`ys`), and `x_1` is the
  first of them with odd `⌊x_i/p⌉`, swapped to the front (`keyOf`).
* **AHE.Enc**`_pk(m)`: "uniformly sample a subset `S ⊆ {1, …, τ}`, and output
  `c = [Σ_{i∈S} x_i + ⌊x_1/2⌉·m]_{x_0}`".
* **AHE.Add**`_{x_0}(c_1, c_2) = [c_1 + c_2]_{x_0}`.
* **AHE.Dec**`_sk(c) = [⌊2c/p⌉]_2`. "Note that `[⌊x⌉]_2` may not be equal to `⌊[x]_2⌉` …
  However, they are congruent modulo 2": we output the residue in `ZMod 2`.
-/

namespace FheSchemes.CS15

open scoped Classical

variable {τ : ℕ}

/-- The index of the first largest coin. -/
noncomputable def topIdx (xs : Fin (τ + 1) → ℤ) : Fin (τ + 1) :=
  Fin.find (fun i => ∀ j, xs j ≤ xs i) (Finite.exists_max xs)

lemma le_topIdx (xs : Fin (τ + 1) → ℤ) (j : Fin (τ + 1)) : xs j ≤ xs (topIdx xs) :=
  Fin.find_spec (p := fun i => ∀ j, xs j ≤ xs i) (Finite.exists_max xs) j

/-- The relabeling step with `x_0 = M` given and the other coins `ys`: `x_1` is the first
`y_i` with odd `⌊y_i/p⌉`, swapped to the front; `none` if there is none ("restart"). -/
noncomputable def keyOf [NeZero τ] (p : ℕ) (M : ℤ) (ys : Fin τ → ℤ) : Option (PublicKey τ) :=
  if h : ∃ i : Fin τ, Odd (round ((ys i : ℚ) / p)) then
    some ⟨M, fun j => ys (Equiv.swap 0 (Fin.find _ h) j)⟩
  else none

/-- **Algorithm** (AHE.KeyGen, [CS15, §3.1]) on explicit coins: the secret `p` and the samples
`x_0, …, x_τ`. -/
noncomputable def keyGen [NeZero τ] (p : ℕ) (xs : Fin (τ + 1) → ℤ) : Option (PublicKey τ) :=
  keyOf p (xs (topIdx xs)) (fun i => xs ((topIdx xs).succAbove i))

/-- `x_1`. -/
def PublicKey.x1 [NeZero τ] (pk : PublicKey τ) : ℤ := pk.x 0

/-- **Algorithm** (AHE.Enc, [CS15, §3.1]) with coin `S ⊆ {1, …, τ}`. -/
noncomputable def enc [NeZero τ] (pk : PublicKey τ) (m : ZMod 2) (S : Finset (Fin τ)) : ℤ :=
  centered (((∑ i ∈ S, pk.x i) + round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ) : ZMod pk.x0.toNat)

/-- **Algorithm** (AHE.Add, [CS15, §3.1]). -/
def add (x0 : ℤ) (c₁ c₂ : ℤ) : ℤ := centered ((c₁ + c₂ : ℤ) : ZMod x0.toNat)

/-- **Algorithm** (AHE.Dec, [CS15, §3.1]): `m = [⌊2c/p⌉]_2`. -/
def dec (p : ℕ) (c : ℤ) : ZMod 2 := (round (2 * (c : ℚ) / p) : ZMod 2)

end FheSchemes.CS15
