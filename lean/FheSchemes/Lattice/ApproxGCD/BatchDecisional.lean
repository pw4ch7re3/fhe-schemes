/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ApproxGCD.ErrorFree
import FheSchemes.Common.CRT
import FheSchemes.Common.Probability.Smudge

/-!
# The error-free `ℓ`-decisional approximate-GCD problem ([CLT13, §3.4, Definition 3])

* The secret moduli, as KeyGen of [CLT13, §3.1] draws them: `ℓ` distinct `η`-bit primes
  `p_0, …, p_{ℓ−1}` of product `π` (`primeTuples`) and a `2^{λ²}`-rough
  `q_0 ← ℤ ∩ [0, 2^γ/π)` (`roughSet`).
* The oracle `O_{q_0,(p_i)}(v)` ([CLT13, §3.4]): "given as input a vector `v ∈ ℤ^ℓ`, outputs
  `x = CRT_{q_0,(p_i)}(q, v_0 + 2r_0, …, v_{ℓ−1} + 2r_{ℓ−1})` where `q ← [0, q_0)` and
  `r_i ← (−2^ρ, 2^ρ)`", the CRT value being "the unique integer `u` smaller than
  `x_0 = q_0·∏ p_i` such that `u ≡ q [q_0]` and `u ≡ a_i [p_i]`" (`oracleO`).
* **Definition 3** (EF-`ℓ`-dAGCD): "Pick random `η`-bit integers `p_0, …, p_{ℓ−1}` of product
  `π`, a random `2^{λ²}`-rough `q_0 ← ℤ ∩ [0, 2^γ/π)`, a random bit `b`, set `v_0 = (0, …, 0)`
  and `v_1 ← {0,1}^ℓ`. Given `x_0 = q_0·p_0⋯p_{ℓ−1}`, `z = O_{q_0,(p_i)}(v_b)` and oracle
  access to `O_{q_0,(p_i)}`, guess `b`." (`efDecExp`, `efDecAdv`).

Two modelling choices, both recorded here:
* the `p_i` are drawn as in KeyGen (distinct primes): the reduction of Lemma 2 must produce the
  public key of the scheme, and the problem is only meaningful for coprime moduli;
* the adversary queries the oracle **non-adaptively**: it fixes its `N` queries (from its own
  coins) before seeing any answer. The reduction of Lemma 2 needs only such queries, so hardness
  for this class is a weaker assumption than for adaptive adversaries.
-/

namespace FheSchemes.ApproxGCD

open PMF Finset

variable {ℓ : ℕ}

/-- `ℓ` distinct `η`-bit primes ([CLT13, §3.1]: "a collection of `ℓ` random `η`-bit primes"). -/
def primeTuples (η ℓ : ℕ) : Finset (Fin ℓ → ℕ) :=
  (Fintype.piFinset fun _ => etaPrimes η).filter Function.Injective

/-- The admissible `q_0`: positive, `q_0·π < 2^γ`, `2^{λ²}`-rough ([CLT13, §3.1]). -/
def roughSet (γ lam π : ℕ) : Finset ℕ :=
  (range (2 ^ γ)).filter fun q => 0 < q ∧ q * π < 2 ^ γ ∧ Rough (2 ^ (lam ^ 2)) q

/-- **The oracle** `O_{q_0,(p_i)}(v)` ([CLT13, §3.4]). -/
noncomputable def oracleO (ρ q0 : ℕ) (p : Fin ℓ → ℕ) (v : Fin ℓ → ℤ) : PMF ℤ :=
  if h : q0 = 0 then PMF.pure 0 else
    haveI : NeZero q0 := ⟨h⟩
    (uniform (Fin q0 × (Fin ℓ → Fin (rCount ρ)))).map fun qr =>
      crt (Fin.cons q0 p) (Fin.cons ((qr.1 : ℕ) : ℤ) fun j => v j + 2 * noiseOf ρ (qr.2 j))

/-- `v_0 = 0` and `v_1 ← {0,1}^ℓ`. -/
noncomputable def vSecret (ℓ : ℕ) (b : Bool) : PMF (Fin ℓ → ℤ) :=
  if b then (uniform (Fin ℓ → Fin 2)).map fun u j => ((u j : ℕ) : ℤ) else PMF.pure 0

/-- An adversary against Definition 3 making `N` non-adaptive oracle queries, with state `σ`. -/
structure EFDecAdversary (ℓ N : ℕ) (σ : Type*) where
  /-- the queries `v^{(1)}, …, v^{(N)}`, chosen from the adversary's coins, and a state -/
  queries : PMF ((Fin N → Fin ℓ → ℤ) × σ)
  /-- the guess from the state, `x_0`, the challenge `z` and the answers -/
  guess : σ → ℤ → ℤ → (Fin N → ℤ) → PMF Bool

/-- **Definition 3** ([CLT13, §3.4]): the experiment with secret bit `b`. -/
noncomputable def efDecExp {N : ℕ} {σ : Type*} (ρ η γ lam ℓ : ℕ)
    (B : EFDecAdversary ℓ N σ) (b : Bool) : PMF Bool :=
  (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
    (unifFinset (roughSet γ lam (∏ j, p j)) 1).bind fun q0 =>
      (vSecret ℓ b).bind fun v =>
        (oracleO ρ q0 p v).bind fun z =>
          B.queries.bind fun qs =>
            (piDist fun k => oracleO ρ q0 p (qs.1 k)).bind fun ans =>
              B.guess qs.2 ((q0 : ℤ) * ∏ j, (p j : ℤ)) z ans

/-- **Definition 3**: the advantage `|Pr[B ⇒ 1 | b = 0] − Pr[B ⇒ 1 | b = 1]|`. -/
noncomputable def efDecAdv {N : ℕ} {σ : Type*} (ρ η γ lam ℓ : ℕ)
    (B : EFDecAdversary ℓ N σ) : ℝ :=
  |probTrue (efDecExp ρ η γ lam ℓ B false) - probTrue (efDecExp ρ η γ lam ℓ B true)|

/-- The experiment of Definition 3 with `(p⃗, q_0) ← D` and secret `v ← V`. -/
noncomputable def efDecExpV {N : ℕ} {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ)
    (B : EFDecAdversary ℓ N σ) (V : PMF (Fin ℓ → ℤ)) : PMF Bool :=
  D.bind fun x => V.bind fun v => (oracleO ρ x.2 x.1 v).bind fun z =>
    B.queries.bind fun qs => (piDist fun k => oracleO ρ x.2 x.1 (qs.1 k)).bind fun ans =>
      B.guess qs.2 ((x.2 : ℤ) * ∏ j, (x.1 j : ℤ)) z ans

/-- Definition 3 with `(p⃗, q_0) ← D`. -/
noncomputable def efDecExpD {N : ℕ} {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ)
    (B : EFDecAdversary ℓ N σ) (b : Bool) : PMF Bool :=
  efDecExpV D ρ B (vSecret ℓ b)

/-- The advantage in Definition 3 with `(p⃗, q_0) ← D`. -/
noncomputable def efDecAdvD {N : ℕ} {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ)
    (B : EFDecAdversary ℓ N σ) : ℝ :=
  |probTrue (efDecExpD D ρ B false) - probTrue (efDecExpD D ρ B true)|

end FheSchemes.ApproxGCD
