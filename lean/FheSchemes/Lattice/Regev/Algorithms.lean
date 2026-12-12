/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWE.Defs
import FheSchemes.Common.Centered
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Regev's public-key cryptosystem ([Reg05, §5])

Parameters: dimension `n`, number of public samples `m`, modulus `p` (we write `q`), error
distribution `χ` on `ℤ_p`. All additions are in `ℤ_p`.

* Private key: `s ∈ ℤ_p^n`.
* Public key: `(a_i, b_i)_{i=1..m}` with `b_i = ⟨a_i, s⟩ + e_i`.
* Encryption of a bit: choose a subset `S ⊆ [m]`; output `(Σ_{i∈S} a_i, Σ_{i∈S} b_i)` for 0 and
  `(Σ_{i∈S} a_i, ⌊p/2⌋ + Σ_{i∈S} b_i)` for 1.
* Decryption of `(a, b)`: 0 if `b - ⟨a, s⟩` is closer to 0 than to `⌊p/2⌋` modulo `p`,
  otherwise 1.

Distance to 0 in `ℤ_p` is `|x|` of [Reg05, §5] ("`a` if `a ∈ {0, …, ⌊p/2⌋}` and `p - a`
otherwise"), which equals `|[x]_p|`.

Coins (the subset `S`, the errors `e_i`) are explicit arguments.
-/

namespace FheSchemes.Regev

open LWE

/-- **Definition** (public key, [Reg05, §5]). `m` LWE samples `(a_i, b_i)`. -/
structure PublicKey (n m q : ℕ) where
  /-- the vectors `a_1, …, a_m ∈ ℤ_p^n` -/
  a : Fin m → Fin n → ZMod q
  /-- the values `b_1, …, b_m ∈ ℤ_p` -/
  b : Fin m → ZMod q

variable {n m q : ℕ}

/-- **Definition** ([Reg05, §5]). The distance `|x|` of `x ∈ ℤ_p` from `0`. -/
def dist0 (x : ZMod q) : ℕ := (centered x).natAbs

/-- **Algorithm** (public key generation, [Reg05, §5]) with coins `a_i`, `e_i`. -/
def publicKeyGen (s : Secret n q) (a : Fin m → Fin n → ZMod q) (e : Fin m → ℤ) :
    PublicKey n m q :=
  ⟨a, fun i => a i ⬝ᵥ s + e i⟩

/-- **Algorithm** (encryption, [Reg05, §5]) with coin `S ⊆ [m]`. -/
def encrypt (pk : PublicKey n m q) (bit : Bool) (S : Finset (Fin m)) : Ciphertext n q :=
  ⟨∑ i ∈ S, pk.a i, (if bit then ((q / 2 : ℕ) : ZMod q) else 0) + ∑ i ∈ S, pk.b i⟩

/-- **Algorithm** (decryption, [Reg05, §5]). `0` (`false`) iff `b - ⟨a, s⟩` is closer to `0`
than to `⌊p/2⌋`. -/
def decrypt (s : Secret n q) (c : Ciphertext n q) : Bool :=
  if dist0 (phase s c) < dist0 (phase s c - ((q / 2 : ℕ) : ZMod q)) then false else true

end FheSchemes.Regev
