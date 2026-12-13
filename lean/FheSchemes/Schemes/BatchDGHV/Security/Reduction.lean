/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Hybrid

/-!
# The reduction to Definition 3 ([CLT13, §3.4, Games₄–₆])

"Instead of generating the public key with KeyGen, we simulate the public key using the oracle
`O_{q_0,(p_i)}` … the encryption equation from Game₃ can be computed directly in integer
representation … using `O_{q_0,(p_i)}`" (Game₄); "the vector `I_2·z` … can be obtained through
`z = O_{q_0,(p_i)}(v_0)` … whereas `z_1 + I_2·z` can be obtained from `z = O_{q_0,(p_i)}(v_1)`"
(Game₆).

`advB A β` is the adversary against Definition 3 built from a CPA adversary `A` that encrypts
`m_β`. It makes its `1 + τ + ℓ + ℓ` queries non-adaptively, from its own coins
`w ← (−2^{ρ'−1}, 2^{ρ'−1})^ℓ` and `s_i ← (−2^{ρ'−1}, 2^{ρ'−1})^ℓ`:
* `O(2w)` (the term `u` of Game₃, see below), `x_i = O(2s_i)`, `x'_i = O(e_i)`,
  `Π_i = O(2^{ρ'+1}e_i)`;
* given `x_0` and the challenge `z`, it runs `A` on `pk = (x_0, x_i, x'_i, Π_i)`, gets
  `(m_0, m_1)` and answers `c = [z + Σ_i m_{β,i}·x'_i + O(2w) + Σ_i b'_i·Π_i]_{x_0}`.

The paper builds `x_i` with `O(0)`, whose noise `(−2^ρ, 2^ρ)` is not that of KeyGen
(`(−2^{ρ'−1}, 2^{ρ'−1})`), and writes `u` modulo `Π'` although the reduction knows only integers;
the queries `O(2s_i)`, `O(2w)` smudge both differences (`Hybrid`). The term `X'·m` of Game₃ is
kept inside `Σ m_i·x'_i`, so that no query depends on `A`'s messages.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ} {σ : Type*}

/-- The number of queries `1 + τ + ℓ + ℓ`. -/
abbrev nQ (ℓ τ : ℕ) : ℕ := 1 + τ + ℓ + ℓ

/-- Index of the query `O(2w)`. -/
def iW : Fin (nQ ℓ τ) := Fin.castAdd ℓ (Fin.castAdd ℓ (Fin.castAdd τ 0))
/-- Index of the query giving `x_i`. -/
def iX (i : Fin τ) : Fin (nQ ℓ τ) := Fin.castAdd ℓ (Fin.castAdd ℓ (Fin.natAdd 1 i))
/-- Index of the query giving `x'_i`. -/
def iX' (i : Fin ℓ) : Fin (nQ ℓ τ) := Fin.castAdd ℓ (Fin.natAdd (1 + τ) i)
/-- Index of the query giving `Π_i`. -/
def iP (i : Fin ℓ) : Fin (nQ ℓ τ) := Fin.natAdd (1 + τ + ℓ) i

/-- The coins of the reduction: `w` and the `s_i`. -/
abbrev BCoins (ρ' ℓ τ : ℕ) := (Fin ℓ → Fin (rCount (ρ' - 1))) × (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1)))

/-- The queries `2w`, `2s_i`, `e_i`, `2^{ρ'+1}e_i`. -/
def queriesOf (ρ' : ℕ) (c : BCoins ρ' ℓ τ) : Fin (nQ ℓ τ) → Fin ℓ → ℤ :=
  Fin.append (Fin.append (Fin.append (fun _ j => 2 * noiseOf (ρ' - 1) (c.1 j))
    (fun i j => 2 * noiseOf (ρ' - 1) (c.2 i j))) (fun i j => δ i j))
    (fun i j => δ i j * 2 ^ (ρ' + 1))

/-- The public key read from the answers. -/
def pkOfAns (x0 : ℤ) (ans : Fin (nQ ℓ τ) → ℤ) : PublicKey ℓ τ :=
  ⟨x0, fun i => ans (iX i), fun i => ans (iX' i), fun i => ans (iP i)⟩

/-- **The reduction** `B` (encrypting `m_β`). -/
noncomputable def advB (ρ' α' : ℕ) (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ)
    (β : Bool) : EFDecAdversary ℓ (nQ ℓ τ) Unit where
  queries := (uniform (BCoins ρ' ℓ τ)).map fun c => (queriesOf ρ' c, ())
  guess _ x0 z ans :=
    (A.choose (pkOfAns x0 ans)).bind fun ch =>
      (uniform (Fin ℓ → Fin (rCount α'))).bind fun b' =>
        A.guess ch.2.2 (redX0 (pkOfAns x0 ans) (z + ∑ i, ((pick β ch i).val : ℤ) * ans (iX' i) +
          ans iW + ∑ i, noiseOf α' (b' i) * ans (iP i)))

/-- The experiment of Definition 3 for fixed `(p⃗, q_0)`. -/
noncomputable def bExp (ρ q0 : ℕ) (p : Fin ℓ → ℕ) {N : ℕ} (B : EFDecAdversary ℓ N Unit)
    (b : Bool) : PMF Bool :=
  (vSecret ℓ b).bind fun v =>
    (oracleO ρ q0 p v).bind fun z =>
      B.queries.bind fun qs =>
        (piDist fun k => oracleO ρ q0 p (qs.1 k)).bind fun ans =>
          B.guess qs.2 ((q0 : ℤ) * ∏ j, (p j : ℤ)) z ans

lemma efDecExp_eq (ρ η γ lam : ℕ) {N : ℕ} (B : EFDecAdversary ℓ N Unit) (b : Bool) :
    efDecExp ρ η γ lam ℓ B b =
      (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
        (unifFinset (roughSet γ lam (∏ j, p j)) 1).bind fun q0 => bExp ρ q0 p B b := rfl

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

lemma redX0_eq (pk : PublicKey ℓ τ) (hx0 : pk.x0 = (x0Nat q0 p : ℤ)) (z : ℤ) :
    redX0 pk z = centered (z : ZMod (x0Nat q0 p)) := by
  obtain ⟨x0, x, x', Pi⟩ := pk
  simp only at hx0
  subst hx0
  simp only [redX0, Int.toNat_natCast]

lemma x0_eq : ((q0 : ℤ) * ∏ j, (p j : ℤ)) = (x0Nat q0 p : ℤ) := by
  simp [x0Nat]

/-- The joint law of `(pk, c_0)` produced by `B` with challenge `z ← O(v)`,
`c_0 = z + O(2w) + Σ_i b'_i·Π_i`. -/
noncomputable def bJ (ρ ρ' α' : ℕ) (q0 : ℕ) (p : Fin ℓ → ℕ) (V : PMF (Fin ℓ → ℤ)) :
    PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (V.bind fun v => (oracleO ρ q0 p v).bind fun z =>
      (uniform (BCoins ρ' ℓ τ)).bind fun c =>
        (piDist fun k => oracleO ρ q0 p (queriesOf ρ' c k)).bind fun ans =>
          (uniform (Fin ℓ → Fin (rCount α'))).map fun b' => (z, ans, b')).map fun zab =>
    (pkOfAns (x0Nat q0 p : ℤ) zab.2.1,
      (zab.1 : ZMod (x0Nat q0 p)) + (zab.2.1 iW : ZMod (x0Nat q0 p)) +
        ∑ i, noiseOf α' (zab.2.2 i) • ((zab.2.1 (iP i) : ℤ) : ZMod (x0Nat q0 p)))

/-- **`B`'s view is a game over `bJ`** with the challenge `[Σ m_{β,i}·x'_i + c_0]_{x_0}`. -/
theorem bExp_eq (ρ ρ' α' : ℕ) (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ)
    (β b : Bool) :
    bExp ρ q0 p (advB ρ' α' A β) b =
      expK (bJ ρ ρ' α' q0 p (vSecret ℓ b) (τ := τ)) Prod.fst
        (fun kg m => PMF.pure (chal q0 p kg.1 m kg.2)) A β := by
  simp only [bExp, bJ, expK, advB, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.pure_bind,
    Function.comp_def, PMF.map_comp]
  congr 1; funext v; congr 1; funext z; congr 1; funext c; congr 1; funext ans
  rw [PMF.bind_comm]
  rw [x0_eq]
  congr 1; funext b'; congr 1; funext ch
  rw [redX0_eq _ rfl]
  congr 2
  simp only [chal, pkOfAns]
  push_cast
  simp only [zsmul_eq_mul, Int.cast_natCast]
  ring

end

end FheSchemes.BatchDGHV
