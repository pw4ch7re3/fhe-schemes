/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Defs

/-!
# DGHV algorithms ([DGHV10, §3])

* **KeyGen**(λ): "The secret key is an odd `η`-bit integer: `p ← (2ℤ+1) ∩ [2^{η−1}, 2^η)`.
  For the public key, sample `x_i ← D_{γ,ρ}(p)` for `i = 0, …, τ`. Relabel so that `x_0` is
  the largest. Restart unless `x_0` is odd and `r_p(x_0)` is even." Coins are explicit:
  `keyGen p xs` returns `none` when KeyGen would restart.
* **Encrypt**`(pk, m ∈ {0,1})`: "Choose a random subset `S ⊆ {1, …, τ}` and a random
  integer `r ∈ (−2^{ρ'}, 2^{ρ'})`, and output `c ← [m + 2r + 2Σ_{i∈S} x_i]_{x_0}`."
* **Evaluate**`(pk, C, c_1, …, c_t)`: "apply the (integer) addition and multiplication gates
  of `C` to the ciphertexts, performing all the operations over the integers". A circuit is
  given by its integer polynomial `f`, so Evaluate is `f(c_1, …, c_t)`.
* **Decrypt**`(sk, c)`: "Output `m' ← (c mod p) mod 2`", where `c mod p = r_p(c)`.
-/

namespace FheSchemes.DGHV

open scoped Classical

variable {τ t : ℕ}

/-- An index of a largest coin `x_i`. -/
noncomputable def argmax (xs : Fin (τ + 1) → ℤ) : Fin (τ + 1) :=
  (Finset.univ.exists_max_image xs ⟨0, Finset.mem_univ _⟩).choose

lemma le_argmax (xs : Fin (τ + 1) → ℤ) (i : Fin (τ + 1)) : xs i ≤ xs (argmax xs) :=
  (Finset.univ.exists_max_image xs ⟨0, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ _)

/-- "Relabel so that `x_0` is the largest": swap index `0` with a largest index. -/
noncomputable def relabel (xs : Fin (τ + 1) → ℤ) : Fin (τ + 1) → ℤ :=
  xs ∘ Equiv.swap 0 (argmax xs)

/-- **Algorithm** (KeyGen, [DGHV10, §3]) on explicit coins: the secret key `p` and the
samples `x_0, …, x_τ ← D_{γ,ρ}(p)`. `none` means "restart". -/
noncomputable def keyGen (p : ℕ) (xs : Fin (τ + 1) → ℤ) : Option (PublicKey τ) :=
  if Odd (relabel xs 0) ∧ Even (rp p (relabel xs 0)) then
    some ⟨relabel xs 0, fun i => relabel xs i.succ⟩
  else none

/-- **Algorithm** (Encrypt, [DGHV10, §3]) with coins `S ⊆ {1, …, τ}` and `r`. -/
noncomputable def enc (pk : PublicKey τ) (m : ZMod 2) (S : Finset (Fin τ)) (r : ℤ) : ℤ :=
  centered ((((m.val : ℤ) + 2 * r + 2 * ∑ i ∈ S, pk.x i : ℤ)) : ZMod pk.x0.toNat)

/-- **Algorithm** (Evaluate, [DGHV10, §3]): the circuit's integer polynomial applied to the
ciphertexts. -/
noncomputable def eval (f : MvPolynomial (Fin t) ℤ) (c : Fin t → ℤ) : ℤ :=
  MvPolynomial.eval c f

/-- **Algorithm** (Decrypt, [DGHV10, §3]): `m' ← (c mod p) mod 2`. -/
def dec (p : ℕ) (c : ℤ) : ZMod 2 := (rp p c : ZMod 2)

/-- The plaintext circuit: the same polynomial, evaluated mod 2. -/
noncomputable def evalPlain (f : MvPolynomial (Fin t) ℤ) (m : Fin t → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval m (MvPolynomial.map (Int.castRingHom (ZMod 2)) f)

end FheSchemes.DGHV
