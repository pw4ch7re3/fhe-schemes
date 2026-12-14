# fhe-schemes

Lean 4 formalization of lattice-based fully homomorphic encryption schemes, each with its
own bootstrapping, following the published papers.

## Layout

```
papers/                 PDFs of the papers we follow + REFERENCES.md (citation keys)
lean/                   Lean 4 / Lake project (Lean v4.36.0, Mathlib v4.36.0)
  FheSchemes/
    Common/             scheme-independent mathematics
    Lattice/            LWE / RLWE: samples, ciphertexts, encodings, decryption correctness
    Schemes/<Name>/     one folder per scheme: Defs, Algorithms, Correctness, Bootstrapping/
  FheSchemes.lean       imports every module (so `lake build` checks everything)
```

## The folder structure is the proof graph

Imports only go downwards in this list, so the folders form a directed acyclic graph whose
roots are definitions and whose leaves are theorems:

1. `Common/` imports only Mathlib.
2. `Lattice/` imports `Common/` (and Mathlib).
3. `Schemes/<Name>/` imports `Lattice/` and `Common/`, never another scheme.

Inside a topic, files are split by role, in this order:
`Defs.lean` (definitions only) → `Algorithms.lean` (the paper's algorithms, as Lean
functions of their inputs and random coins) → `Correctness.lean` / other theorem files.
Each declaration's docstring is tagged **Definition**, **Algorithm** or **Theorem** and cites the
paper (`[key, §x / Definition n]`, keys in `papers/REFERENCES.md`).

Current graph (arrows = "is imported by"):

```mermaid
graph TD
  Centered["Common/Centered<br/>def [x]_q"] --> Encoding["Lattice/Encoding/Defs<br/>Δ, encode/decode"]
  Rounding["Common/Rounding<br/>round lemma"] --> EncCorr
  Centered --> Negacyclic["Common/NegacyclicRing<br/>R_q = Z_q[X]/(X^N+1), coeff, ‖·‖∞"]
  Encoding --> EncCorr["Lattice/Encoding/Correctness<br/>decodeMSB_correct, decodeLSB_correct"]
  LWEDefs["Lattice/LWE/Defs<br/>sample, phase"] --> LWEAlg["Lattice/LWE/Algorithms<br/>enc/dec, noise"]
  Encoding --> LWEAlg
  LWEAlg --> LWECorr["Lattice/LWE/Correctness"]
  EncCorr --> LWECorr
  Negacyclic --> RLWEDefs["Lattice/RLWE/Defs<br/>sample, phase"]
  RLWEDefs --> RLWEAlg["Lattice/RLWE/Algorithms<br/>enc/dec, noise"]
  Encoding --> RLWEAlg
  RLWEAlg --> RLWECorr["Lattice/RLWE/Correctness"]
  EncCorr --> RLWECorr
  Negacyclic --> NegMul["Common/NegacyclicMul<br/>a·b = negacyclic convolution, ‖ab‖∞ ≤ N‖a‖‖b‖"]
  NegMul --> RLWEDefs
  Adv["Common/Probability/Advantage<br/>distAdv, uniform, iid"] --> PKE["Common/Crypto/PKE<br/>IND-CPA game"]
  Adv --> LWEAssum["Lattice/LWE/Assumption<br/>decision-LWE advantage"]
  LWEDefs --> LWEAssum
  Adv --> RLWEAssum["Lattice/RLWE/Assumption<br/>decision-RLWE advantage"]
  RLWEDefs --> RLWEAssum
  RLWEDefs --> LPRDefs["Lattice/LPR/Defs"] --> LPRAlg["Lattice/LPR/Algorithms<br/>LPR.ES (FV12 §3.2)"]
  RLWEAlg --> LPRAlg
  LPRAlg --> LPRCorr["Lattice/LPR/Correctness<br/>FV12 Lemma 1 (corrected)"]
  EncCorr --> LPRCorr
  LPRAlg --> LPRSec["Lattice/LPR/Security<br/>IND-CPA ≤ 4 RLWE advantages"]
  RLWEAssum --> LPRSec
  PKE --> LPRSec
  LWEDefs --> RegAlg["Lattice/Regev/Algorithms<br/>Reg05 §5"] --> RegCorr["Lattice/Regev/Correctness<br/>Reg05 Lemma 5.1"]
  Adv --> LHL["Common/Probability/LeftoverHash<br/>Reg05 Claim 5.3"]
  Event["Common/Probability/Event<br/>Pr[E], union bound, conditioning"]
  RegAlg --> RegSec["Lattice/Regev/Security<br/>IND-CPA ≤ 2 LWE adv. + √(q^(n+1)/2^m)"]
  LWEAssum --> RegSec
  PKE --> RegSec
  LHL --> RegSec
  RegCorr --> RegFail["Lattice/Regev/DecryptionFailure<br/>Reg05 Lemma 5.1, Pr ≤ δ"]
  Event --> RegFail
  LPRCorr --> LPRFail["Lattice/LPR/DecryptionFailure<br/>B-bounded χ, Pr ≤ 5δ"]
  Event --> LPRFail
  Negacyclic --> DecompDefs["Lattice/Decomp/Defs<br/>BitDecomp, Powersof2 (base B)"]
  DecompDefs --> DecompCorr["Lattice/Decomp/Correctness<br/>BGV12 Lemma 2, ‖u_j‖∞ ≤ B-1"]
  NegMul --> DecompCorr
  Event --> Subg["Common/Probability/Subgaussian<br/>BIPPS22 Def 1, tails"]
  NegMul --> Can["Common/CanonicalEmbedding<br/>LPR10 §2.3.2, ‖xy‖can ≤ ‖x‖can‖y‖can"]
  RLWEDefs --> GLWEDefs["Lattice/GLWE/Defs<br/>BGV12 Def 5"] --> GLWEAssum["Lattice/GLWE/Assumption<br/>RLWE = GLWE(k=1)"]
  RLWEAssum --> GLWEAssum
  RLWEAssum --> NTRU["Lattice/NTRU/Assumption<br/>BIPPS22 Def 2, 3"]
  Centered --> MSCorr
  MSDefs["Lattice/ModSwitch/Defs<br/>BGV12 Def 6 Scale"] --> MSCorr["Lattice/ModSwitch/Correctness<br/>BGV12 Lemma 4 (≤)"]
  MSCorr --> MSRing["Lattice/ModSwitch/Ring<br/>BGV12 Lemma 4 over Z[X]/(X^N+1)"]
  NegMul --> MSRing
  Subg --> LPRFail
  PolyB["Common/MvPolyBound<br/>|f(x)| ≤ |f⃗|·B^d"] --> DGHVDefs
  Adv --> AGCD["Lattice/ApproxGCD/Defs<br/>D_γ,ρ(p)"] --> AGCDAssum["Lattice/ApproxGCD/Assumption<br/>DGHV10 Def 4.1, CNT12 Def 3"]
  Centered --> AGCD
  AGCD --> DGHVDefs["Schemes/DGHV/Defs<br/>r_p, pk, permitted"] --> DGHVAlg["Schemes/DGHV/Algorithms<br/>KeyGen, Encrypt, Evaluate, Decrypt"]
  DGHVAlg --> DGHVCorr["Schemes/DGHV/Correctness<br/>Lemmas A.1, 3.5, A.2, 3.3"]
  DLogB["Common/DiscreteLogBSGS<br/>BSGS, DL mod q_i, CRT"] --> CCt["Schemes/DGHV/Variants/CompressedCiphertext<br/>DGHV10 App. D: c* = g^c, Thm D.5"]
  DGHVAlg --> CCt
  Rounding --> Squash["Schemes/DGHV/Bootstrapping/Squash<br/>§6.1, Lemma 6.1"]
  DGHVCorr --> Squash
  HW["Common/HammingWeightBits<br/>DGHV10 Lemma 6.3, e_k DP"] --> ColSum["Schemes/DGHV/Bootstrapping/ColumnSum<br/>Σ a_i = Σ 2^-j W_-j"]
  Squash --> ColSum
  PolyB --> EB["Common/EvalBound<br/>circuit size bounds, boolean polynomials"]
  ColSum --> DecC["Schemes/DGHV/Bootstrapping/DecCircuit<br/>DGHV10 Thm 6.2: D_E ⊂ C(P_E)"]
  EB --> DecC
  DecompCorr --> ColSum
  DGHVCorr --> CNTKey["Schemes/DGHV/Variants/CompressedKey<br/>CNT12 §3.1"]
  DGHVCorr --> QKey["Schemes/DGHV/Variants/QuadraticKey<br/>CMNT11 §3, Lemma 3.1, Remark 3.3"]
  AC["Common/ArithCircuit<br/>circuits reduced after every gate"] --> QKey
  QKey --> QSq["Schemes/DGHV/Variants/QuadraticKeySquash<br/>CMNT11 §5.1, Lemma 5.1"]
  Squash --> QSq
  HW --> GSA["Common/GradeSchoolAddition<br/>CMNT11 Lemma 5.2, column addition, degree 2^n"]
  QSq --> QBoot["Schemes/DGHV/Variants/QuadraticKeyBootstrap<br/>CMNT11 Thm 5.1: decryption polynomial, degree 2^{n+1}"]
  GSA --> QBoot
  GSA --> GSB["Common/GradeSchoolBound<br/>size bounds of grade-school addition"]
  EB --> GSB
  QBoot --> QNorm["Schemes/DGHV/Variants/QuadraticKeyBootstrapNorm<br/>CMNT11 Thm 5.1: corrected bound, permitted (‖f‖₁ ≤ 2Θ fails)"]
  GSB --> QNorm
  FC --> PH["Common/Probability/PairwiseHash<br/>CMNT11 Def 4.1, Lemma 4.1"]
  PH --> TU["Common/Probability/TwoUniversal<br/>DGHV10 Lemma 2.1, Lemma 4.4 via LHL"]
  BZ["Common/BilinearZeros<br/>zeros of a bilinear form mod q"] --> QH["Common/Probability/QuadraticHash<br/>CMNT11 Lemma 4.2"]
  PH --> QH
  QH --> QHC["Common/Probability/QuadraticHashCRT<br/>CMNT11 Corollary 4.1 (CRT)"]
  MLF["Common/MultilinearFactor<br/>CNT12 §4.1: reducible P_a splits"] --> MLZ["Common/MultilinearZeros<br/>#V_a ≤ q^(N−1)+(d−1)²q^(N−2) for irreducible P_a"]
  LZ["Common/LinearZeros<br/>kernel counts, CNT12 Lemma 2 part 1 (Schwartz–Zippel)"] --> MLZ
  PH --> MLH["Common/Probability/MultilinearHash<br/>CNT12 Theorem 2 (no Lang–Weil)"]
  MLZ --> MLH
  LZ --> CM["Common/CafureMatera<br/>CNT12 Lemma 2 part 2 (stated)"]
  MLH --> MLHCM["Common/Probability/MultilinearHashCM<br/>CNT12 Theorem 2 via Cafure–Matera hypothesis"]
  CM --> MLHCM
  EPB["Common/EulerProductBound<br/>CNT12 §6 Lemma 6 + corollaries"]
  AGCD --> SPA["Lattice/ApproxGCD/SmoothPartAttack<br/>CNT12 §6 attack: g = gcd(y_j), g/g'"]
  QKey --> QD1["Schemes/DGHV/Variants/QuadraticKeyLemmaD1<br/>CMNT11 Lemma D.1 (fixed key)"]
  L43 --> QD1
  QH --> QD1
  QD1 --> QD1A["Schemes/DGHV/Variants/QuadraticKeyLemmaD1Avg<br/>CMNT11 Lemma D.1 over pk (LHL + Markov)"]
  PH --> QD1A
  EF["Lattice/ApproxGCD/ErrorFree<br/>CMNT11 Def 4.2, D'_ρ(p, q_0)"] --> QD1A
  UF["Common/Probability/UniformFinset"] --> EF
  QD1A --> QQ0["Schemes/DGHV/Variants/QuadraticKeyQ0<br/>q_0: Cor 4.1 modulus, Pr[p | q_0]"]
  QHC --> QQ0
  PCL["Common/PrimeCountLower<br/>Chebyshev π(2^k) ≥ 2^k/k"] --> QQ0
  QQ0 --> QSolv["Schemes/DGHV/Variants/QuadraticKeySolver<br/>CMNT11 App. D: one run of B (Learn-LSB, binary GCD, check)"]
  QD1A --> QSolv
  RP --> QSolv
  QSolv --> QRes["Schemes/DGHV/Variants/QuadraticKeyReshape<br/>sample blocks for T runs"]
  QRes --> QT41["Schemes/DGHV/Variants/QuadraticKeyTheorem41<br/>CMNT11 Theorem 4.1: attack ⇒ error-free AGCD solver"]
  Adv --> SD["Common/Probability/StatDist<br/>statistical distance, intervals"]
  SD --> CNTKeySec["Schemes/DGHV/Variants/CompressedKeySecurity<br/>CNT12 Lemma 1 (corrected proof)"]
  CNTKey --> CNTKeySec
  FC --> CTV["Common/Probability/CondTV<br/>restart loops, iid hybrid, index permutation"]
  CTV --> CNTT1["Schemes/DGHV/Variants/CompressedKeyTheorem1<br/>CNT12 Theorem 1 (ROM): attack ⇒ approx-GCD solver"]
  CNTKeySec --> CNTT1
  T42 --> CNTT1
  DGHVAlg --> CNTMS["Schemes/DGHV/Leveled/ModSwitch<br/>CNT12 Lemmas 4, 5, SwitchKey"]
  DecompCorr --> CNTMS
  CNTMS --> CNTLev["Schemes/DGHV/Leveled/Correctness<br/>CNT12 Thm 3 step, ladder"]
  CNTMS --> CNTSec["Schemes/DGHV/Leveled/Security<br/>CNT12 Thm 4 simulation shape"]
  CNTSec --> CNTSim["Schemes/DGHV/Leveled/SecuritySim<br/>CNT12 Thm 4 statistical steps (b = 1 close, b = 0 hides m)"]
  AC --> RCD["Common/RippleCarryDepth<br/>CNT12 Lemma 7 (adder depth), Θ-number loop"]
  RCD --> DecD["Schemes/DGHV/Leveled/DecDepth<br/>CNT12 §8.2 Eq. (8) circuit of depth n"]
  Squash --> DecD
  L43 --> CNTSim
  BootDef["Common/Crypto/Bootstrappable<br/>DGHV10 Def 2.2–2.6"] --> Gentry["Common/Crypto/GentryBootstrap<br/>Thm 2.7: E^(d) correct, compact"]
  LHL --> SSU["Common/Probability/SubsetSumUniform<br/>DGHV10 Lemma 4.4"]
  CS["Common/CarrySave<br/>three-for-two adder, degree"]
  CS --> CST["Common/CarrySaveTree<br/>reduction tree ≤ ⌈log_{3/2} k⌉ levels, rounding polynomial"]
  CST --> RPU["Common/RoundingPolyUnique<br/>rounding polynomial unique: ≤ 8 terms, degree ≤ 3"]
  CST --> DecCS["Schemes/DGHV/Bootstrapping/DecCircuitCS<br/>DGHV10 Thm 6.2 step 3 with three-for-two adders"]
  DecC --> DecCS
  DecCS --> SqE["Schemes/DGHV/Bootstrapping/SquashEval<br/>Encrypt → Evaluate → squashed Decrypt (Lemma 6.1 hypotheses discharged)"]
  DGHVCorr --> SqE
  MPD["Common/MvPolyDegree<br/>degree under substitution"] --> DecCS
  DGHVDefs --> DGHVRed["Schemes/DGHV/Security/Reduction<br/>Thm 4.2: Learn-LSB bit, binary GCD noise, recover p"]
  Rounding --> DGHVRed
  DGHVRed --> L43["Schemes/DGHV/Security/Lemma43<br/>DGHV10 Lemma 4.3 (fixed pk, precise)"]
  SD --> L43
  SD --> Amp["Common/Probability/Amplify<br/>averaging, majority-vote bound"]
  L43 --> LLSB["Schemes/DGHV/Security/LearnLSB<br/>DGHV10 §4.1 Learn-LSB correctness"]
  Subg --> Amp
  Amp --> LLSB
  BGCD["Common/BinaryGCD<br/>binary GCD on ℕ, O(bits) iterations"] --> BGO["Schemes/DGHV/Security/BinaryGCDOracle<br/>DGHV10 §4.1 Steps 3–4, recover p"]
  DGHVRed --> BGO
  Event --> OC["Common/Probability/OracleComp<br/>adaptive oracle algorithms, query union bound"]
  Event --> OddC["Common/Probability/OddCoprime<br/>no common odd factor, prob ≥ 7/18 − 3/N"]
  BGO --> Solv["Schemes/DGHV/Security/Solver<br/>DGHV10 §4.1 solver B for one public key"]
  LLSB --> Solv
  OC --> Solv
  KeyS --> KGP["Schemes/DGHV/Security/KeyGenProb<br/>Pr[G] lower bound via largest sample"]
  MD["Common/Probability/MaxDecomp<br/>sums split at the largest sample"] --> KGP
  FC["Common/Probability/FiniteCoins<br/>iid of uniform coins, conditioning, tv = ½ℓ₁"] --> KGP
  PS["Common/PowerSum<br/>power-sum bounds"] --> KGP
  DGHVAlg --> KeyS["Schemes/DGHV/Security/KeyStructure<br/>KeyGen distribution, Step 1, key shape"]
  KGP --> KL44["Schemes/DGHV/Security/KeyLemma44<br/>Lemma 4.4 for KeyGen keys, Markov"]
  L43 --> KL44
  SSU --> KL44
  FC --> Tr["Common/Probability/Trials<br/>repetition with verification"]
  NM["Common/NearMultiples<br/>q·p close to multiples of p'"] --> Ver["Schemes/DGHV/Security/Verify<br/>checking a candidate p (gap in §4.1.1)"]
  KGP --> Ver
  Tr --> Ver
  Solv --> SB["Schemes/DGHV/Security/SolverB<br/>one run of B: restarts, retries, check"]
  KL44 --> SB
  Ver --> SB
  SB --> RP["Schemes/DGHV/Security/RunProb<br/>§4.1.1 success of one run of B"]
  RP --> Resh["Schemes/DGHV/Security/Reshape<br/>iid samples split into independent runs"]
  Resh --> T42["Schemes/DGHV/Security/Theorem42<br/>Theorem 4.2: attack ⇒ approx-GCD solver"]
```

## Modelling conventions

* Randomized algorithms take their random coins as explicit arguments; correctness
  theorems quantify over all coins that satisfy a stated size bound.
* Security is concrete and axiom-free: distributions are Mathlib `PMF`s, an assumption such
  as decision-RLWE is the *definition* of a distinguishing advantage, and a security theorem
  bounds a scheme adversary's advantage by assumption advantages of explicit reductions
  (e.g. `FheSchemes.LPR.cpaAdv_le`).
* `ℤ_q` is Mathlib's ring `ZMod q`; the papers' representatives in `(-q/2, q/2]` are
  recovered with `FheSchemes.centered` (`[x]_q`).
* Any departure from a paper (simplified definitions, corrected constants) is written in the
  module docstring under *Assumption* or *Remark*.

## Building

```
cd lean
lake exe cache get   # downloads prebuilt Mathlib
lake build
```
