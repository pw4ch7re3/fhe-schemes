/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Defs
import FheSchemes.Lattice.ApproxGCD.ErrorFree

/-!
# Batch DGHV: algorithms ([CLT13, §3.1])

* **KeyGen**`(1^λ)`: "Generate a collection of `ℓ` random `η`-bit primes `p_0, …, p_{ℓ−1}`,
  and denote `π` their product. Let us define the error-free public key element `x_0 = q_0·π`,
  where `q_0 ← ℤ ∩ [0, 2^γ/π)` is a `2^{λ²}`-rough integer. Generate the following integers
  `x_i`, `x'_i` and `Π_i` with a quotient by `π` uniformly and independently distributed in
  `ℤ ∩ [0, q_0)`, and with the following distribution modulo `p_j` for `0 ⩽ j < ℓ`:
  `x_i mod p_j = 2r_{i,j}`, `r_{i,j} ← ℤ ∩ (−2^{ρ'−1}, 2^{ρ'−1})` (`1 ⩽ i ⩽ τ`);
  `x'_i mod p_j = 2r'_{i,j} + δ_{i,j}`, `r'_{i,j} ← ℤ ∩ (−2^ρ, 2^ρ)` (`0 ⩽ i ⩽ ℓ−1`);
  `Π_i mod p_j = 2ϖ_{i,j} + δ_{i,j}·2^{ρ'+1}`, `ϖ_{i,j} ← ℤ ∩ (−2^ρ, 2^ρ)` (`0 ⩽ i ⩽ ℓ−1`)."
  An integer with quotient `q` by `π` and residues `a_j` modulo `p_j` is
  `q·π + CRT_{p_0,…,p_{ℓ−1}}(a_0, …, a_{ℓ−1})` (`keyOf`). The `ℓ` primes are taken distinct
  ("a collection" of coprime moduli, as CRT requires), `q_0 > 0`.
* **Encrypt**`(pk, m ∈ {0,1}^ℓ)`: "Choose random integer vectors `b ∈ (−2^α, 2^α)^τ` and
  `b' ∈ (−2^{α'}, 2^{α'})^ℓ` and output the ciphertext
  `c = [Σ_i m_i·x'_i + Σ_i b'_i·Π_i + Σ_i b_i·x_i]_{x_0}`" (eq. (5)).
* **Decrypt**`(sk, c)`: "Output `m = (m_0, …, m_{ℓ−1})` where `m_j ← [c]_{p_j} mod 2`."
* **Add**`(pk, c_1, c_2)`: "Output `c_1 + c_2 mod x_0`"; **Mult**: "Output `c_1·c_2 mod x_0`".
  Evaluate applies Add and Mult gate by gate ([CLT13, App. A], Definition 4).
-/

namespace FheSchemes.BatchDGHV

open Finset ApproxGCD

variable {ℓ τ t : ℕ}

/-! ### KeyGen -/

/-- Tuples of `ℓ` distinct `η`-bit primes. -/
def primeTuples (η ℓ : ℕ) : Finset (Fin ℓ → ℕ) :=
  (Fintype.piFinset fun _ => etaPrimes η).filter Function.Injective

/-- The admissible `q_0`: positive, `q_0·π < 2^γ`, `2^{λ²}`-rough. -/
def roughSet (γ lam π : ℕ) : Finset ℕ :=
  (range (2 ^ γ)).filter fun q => 0 < q ∧ q * π < 2 ^ γ ∧ Rough (2 ^ (lam ^ 2)) q

/-- The quotients and residues chosen by KeyGen once `p⃗` and `q_0` are fixed. -/
structure KeyCoins (ℓ τ : ℕ) where
  qx : Fin τ → ℤ
  rx : Fin τ → Fin ℓ → ℤ
  qx' : Fin ℓ → ℤ
  rx' : Fin ℓ → Fin ℓ → ℤ
  qPi : Fin ℓ → ℤ
  w : Fin ℓ → Fin ℓ → ℤ

/-- **Algorithm** (KeyGen, [CLT13, §3.1]) on explicit coins: the public key built from
`p⃗`, `q_0` and the quotients/residues. -/
noncomputable def keyOf (ρ' : ℕ) (p : Fin ℓ → ℕ) (q0 : ℕ) (k : KeyCoins ℓ τ) :
    PublicKey ℓ τ where
  x0 := (q0 : ℤ) * ∏ j, (p j : ℤ)
  x i := k.qx i * ∏ j, (p j : ℤ) + crt p fun j => 2 * k.rx i j
  x' i := k.qx' i * ∏ j, (p j : ℤ) + crt p fun j => 2 * k.rx' i j + δ i j
  Pi i := k.qPi i * ∏ j, (p j : ℤ) + crt p fun j => 2 * k.w i j + δ i j * 2 ^ (ρ' + 1)

/-- Uniform raw coins: quotients in `[0, q_0)` and indices of the noises. -/
abbrev RawKeyCoins (q0 ρ ρ' ℓ τ : ℕ) :=
  ((Fin τ → Fin q0) × (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1)))) ×
  ((Fin ℓ → Fin q0) × (Fin ℓ → Fin ℓ → Fin (rCount ρ))) ×
  ((Fin ℓ → Fin q0) × (Fin ℓ → Fin ℓ → Fin (rCount ρ)))

/-- The coins a raw sample stands for. -/
def coinsOf {q0 ρ ρ' : ℕ} (c : RawKeyCoins q0 ρ ρ' ℓ τ) : KeyCoins ℓ τ where
  qx i := (c.1.1 i : ℕ)
  rx i j := noiseOf (ρ' - 1) (c.1.2 i j)
  qx' i := (c.2.1.1 i : ℕ)
  rx' i j := noiseOf ρ (c.2.1.2 i j)
  qPi i := (c.2.2.1 i : ℕ)
  w i j := noiseOf ρ (c.2.2.2 i j)

/-- The distribution of the coins, for fixed `q_0` (`q_0 > 0` on the support of KeyGen). -/
noncomputable def keyCoinsDist (q0 ρ ρ' ℓ τ : ℕ) : PMF (KeyCoins ℓ τ) :=
  if h : q0 = 0 then PMF.pure ⟨0, 0, 0, 0, 0, 0⟩ else
    haveI : NeZero q0 := ⟨h⟩
    (uniform (RawKeyCoins q0 ρ ρ' ℓ τ)).map coinsOf

/-- **Algorithm** (KeyGen, [CLT13, §3.1]): the distribution of `(pk, sk)`. -/
noncomputable def keyGen (γ η ρ ρ' lam ℓ τ : ℕ) : PMF (PublicKey ℓ τ × (Fin ℓ → ℕ)) :=
  (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
    (unifFinset (roughSet γ lam (∏ j, p j)) 1).bind fun q0 =>
      (keyCoinsDist q0 ρ ρ' ℓ τ).map fun k => (keyOf ρ' p q0 k, p)

/-! ### Encrypt, Decrypt, Add, Mult, Evaluate -/

/-- Reduction `[z]_{x_0}`. -/
noncomputable def redX0 (pk : PublicKey ℓ τ) (z : ℤ) : ℤ := centered (z : ZMod pk.x0.toNat)

/-- **Algorithm** (Encrypt, [CLT13, §3.1, eq. (5)]) with coins `b⃗ ∈ (−2^α, 2^α)^τ`,
`b⃗' ∈ (−2^{α'}, 2^{α'})^ℓ`. -/
noncomputable def enc (pk : PublicKey ℓ τ) (m : Fin ℓ → ZMod 2) (b : Fin τ → ℤ)
    (b' : Fin ℓ → ℤ) : ℤ :=
  redX0 pk (∑ i, ((m i).val : ℤ) * pk.x' i + ∑ i, b' i * pk.Pi i + ∑ i, b i * pk.x i)

/-- **Algorithm** (Encrypt with uniform coins). -/
noncomputable def encDist (α α' : ℕ) (pk : PublicKey ℓ τ) (m : Fin ℓ → ZMod 2) : PMF ℤ :=
  (uniform ((Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α')))).map fun c =>
    enc pk m (fun i => noiseOf α (c.1 i)) fun i => noiseOf α' (c.2 i)

/-- **Algorithm** (Decrypt, [CLT13, §3.1]): `m_j ← [c]_{p_j} mod 2`. -/
def dec (p : Fin ℓ → ℕ) (c : ℤ) : Fin ℓ → ZMod 2 := fun j => (centered (c : ZMod (p j)) : ZMod 2)

/-- **Algorithm** (Add, [CLT13, §3.1]). -/
noncomputable def add (pk : PublicKey ℓ τ) (c₁ c₂ : ℤ) : ℤ := redX0 pk (c₁ + c₂)

/-- **Algorithm** (Mult, [CLT13, §3.1]). -/
noncomputable def mult (pk : PublicKey ℓ τ) (c₁ c₂ : ℤ) : ℤ := redX0 pk (c₁ * c₂)

/-- **Algorithm** (Evaluate): Add and Mult applied gate by gate. -/
noncomputable def eval (pk : PublicKey ℓ τ) (C : ACirc t) (c : Fin t → ℤ) : ℤ :=
  C.evalRed (redX0 pk) c

lemma eval_add (pk : PublicKey ℓ τ) (a b : ACirc t) (c : Fin t → ℤ) :
    eval pk (.add a b) c = add pk (eval pk a c) (eval pk b c) := rfl

lemma eval_mul (pk : PublicKey ℓ τ) (a b : ACirc t) (c : Fin t → ℤ) :
    eval pk (.mul a b) c = mult pk (eval pk a c) (eval pk b c) := rfl

/-- The plaintext circuit: the same circuit over `ℤ/2`. -/
noncomputable def evalPlain (C : ACirc t) (m : Fin t → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval m (MvPolynomial.map (Int.castRingHom (ZMod 2)) C.toPoly)

end FheSchemes.BatchDGHV
