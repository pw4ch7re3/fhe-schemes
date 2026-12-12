/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.PKE

/-!
# Homomorphic encryption and IND-CPA^D security ([LM21, §2, §3.1])

[LM21, §2]: a public-key homomorphic encryption scheme is `(KeyGen, Enc, Dec, Eval)` where
`KeyGen` also outputs an evaluation key `ek`, `Dec` is deterministic, and `Eval` takes `ek`, a
circuit `g : M^l → M` and `l` ciphertexts.

[LM21, Definition 2] (IND-CPA^D): the adversary gets `pk, ek` and three oracles sharing a state
`S ∈ (M × M × C)*`:
* `E(m₀, m₁)`: `c ← Enc_pk(m_b)`, append `(m₀, m₁, c)`, return `c`;
* `H(g, J)`: `c ← Eval_ek(g, S[j₁].c, …)`, append `(g(S[J].m₀), g(S[J].m₁), c)`, return `c`;
* `D(j)`: if `S[j].m₀ = S[j].m₁` return `Dec_sk(S[j].c)`, else `⊥`.
"if at any point in an experiment the adversary makes an invalid query … the oracle simply
returns an error symbol `⊥`".

We model an adaptive adversary as a probability distribution (its coins) over query trees
`Query` (deterministic strategies that branch on oracle answers), whose leaves are
distributions on the output bit. Indices are 0-based.

## Main results

* `indcpaDExp`, `indcpaDAdv` : the experiment and advantage of [LM21, Definition 2];
* `cpaAdv_eq_indcpaDAdv` ([LM21, Lemma 1], easy direction): every IND-CPA adversary is an
  IND-CPA^D adversary making one `E` query, with the same advantage.
-/

namespace FheSchemes

open PMF

/-- **Definition** ([LM21, §2]). A public-key homomorphic encryption scheme with messages `M`,
ciphertexts `C` and circuits `G`; `apply g` is the function `M^k → M` computed by `g`. -/
structure HEScheme (PK SK EK M C G : Type*) where
  /-- key generation `(pk, sk, ek)` -/
  keyGen : PMF (PK × SK × EK)
  /-- encryption -/
  enc : PK → M → PMF C
  /-- deterministic decryption -/
  dec : SK → C → M
  /-- homomorphic evaluation -/
  eval : EK → G → List C → PMF C
  /-- the plaintext function computed by a circuit -/
  apply : G → List M → M

/-- **Definition.** An adaptive IND-CPA^D strategy: a tree of oracle queries. -/
inductive Query (M C G : Type*) : Type _
  /-- stop with a (randomized) guess -/
  | guess (p : PMF Bool)
  /-- query `E(m₀, m₁)` -/
  | enc (m₀ m₁ : M) (k : C → Query M C G)
  /-- query `H(g, J)`; the answer is `none` for an invalid index -/
  | eval (g : G) (J : List ℕ) (k : Option C → Query M C G)
  /-- query `D(j)`; the answer is `none` (`⊥`) unless `S[j].m₀ = S[j].m₁` -/
  | dec (j : ℕ) (k : Option M → Query M C G)
  /-- the adversary samples `m ← p` with its own coins (used by simulators, e.g. [LMSS22,
  proof of Theorem 2], where the `G₁` decryption oracle is simulated) -/
  | sample (p : PMF M) (k : M → Query M C G)

/-- **Definition.** An IND-CPA^D adversary: from `pk, ek`, a distribution over strategies. -/
def CPADAdversary (PK EK M C G : Type*) := PK → EK → PMF (Query M C G)

variable {PK SK EK M C G : Type*}

open Classical in
/-- **Definition** (the oracles of [LM21, Definition 2]). Runs a strategy against the
oracles with challenge bit `b`, keys `(pk, sk, ek)` and state `S`. -/
noncomputable def runOracles (E : HEScheme PK SK EK M C G) (b : Bool) (pk : PK) (sk : SK)
    (ek : EK) : List (M × M × C) → Query M C G → PMF Bool
  | _, .guess p => p
  | S, .enc m₀ m₁ k =>
      (E.enc pk (if b then m₁ else m₀)).bind fun c => runOracles E b pk sk ek (S ++ [(m₀, m₁, c)]) (k c)
  | S, .eval g J k =>
      match J.mapM (fun j => S[j]?) with
      | none => runOracles E b pk sk ek S (k none)
      | some T =>
          (E.eval ek g (T.map fun t => t.2.2)).bind fun c =>
            runOracles E b pk sk ek
              (S ++ [(E.apply g (T.map fun t => t.1), E.apply g (T.map fun t => t.2.1), c)])
              (k (some c))
  | S, .dec j k =>
      match S[j]? with
      | some t =>
          if t.1 = t.2.1 then runOracles E b pk sk ek S (k (some (E.dec sk t.2.2)))
          else runOracles E b pk sk ek S (k none)
      | none => runOracles E b pk sk ek S (k none)
  | S, .sample p k => p.bind fun m => runOracles E b pk sk ek S (k m)

/-- **Definition** ([LM21, Definition 2]). The experiment `Expr_b^{ind-cpa^D}[A]`. -/
noncomputable def indcpaDExp (E : HEScheme PK SK EK M C G) (A : CPADAdversary PK EK M C G)
    (b : Bool) : PMF Bool :=
  E.keyGen.bind fun k => (A k.1 k.2.2).bind fun Q => runOracles E b k.1 k.2.1 k.2.2 [] Q

/-- **Definition** ([LM21, Definition 2]). The IND-CPA^D advantage. -/
noncomputable def indcpaDAdv (E : HEScheme PK SK EK M C G) (A : CPADAdversary PK EK M C G) : ℝ :=
  |probTrue (indcpaDExp E A false) - probTrue (indcpaDExp E A true)|

/-- The underlying public-key scheme `(KeyGen, Enc)`. -/
noncomputable def HEScheme.toPKE (E : HEScheme PK SK EK M C G) : PKE (PK × EK) SK M C where
  keyGen := E.keyGen.map fun k => ((k.1, k.2.2), k.2.1)
  enc pk := E.enc pk.1

/-- The IND-CPA^D adversary that makes the single query `E(m₀, m₁)` of an IND-CPA adversary. -/
noncomputable def CPAAdversary.toCPAD {σ : Type*} (A : CPAAdversary (PK × EK) M C σ) :
    CPADAdversary PK EK M C G :=
  fun pk ek => (A.choose (pk, ek)).map fun ch => .enc ch.1 ch.2.1 fun c => .guess (A.guess ch.2.2 c)

/-- **Theorem** ([LM21, Lemma 1], "IND-CPA^D security implies IND-CPA security"). An IND-CPA
adversary (seeing `pk` and `ek`) has the same advantage as the IND-CPA^D adversary that makes
only its one `E` query. -/
theorem cpaAdv_eq_indcpaDAdv {σ : Type*} (E : HEScheme PK SK EK M C G)
    (A : CPAAdversary (PK × EK) M C σ) :
    cpaAdv E.toPKE A = indcpaDAdv E (A.toCPAD (G := G)) := by
  have h : ∀ b, cpaExp E.toPKE A b = indcpaDExp E (A.toCPAD (G := G)) b := by
    intro b
    simp only [cpaExp, indcpaDExp, HEScheme.toPKE, CPAAdversary.toCPAD, PMF.bind_map]
    simp [runOracles, Function.comp_def]
  simp only [cpaAdv, indcpaDAdv, h]

end FheSchemes
