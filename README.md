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
  DecompCorr --> DecompVec["Lattice/Decomp/Vec<br/>[GSW13] §1.3.3 BitDecomp⁻¹, Flatten on ℤ_q^k"]
  DecompVec --> GSWDefs["GSW/Defs<br/>[GSW13] §3.1 s = (1, −t), v = Powersof2(s)"]
  GSWDefs --> GSWAlg["GSW/Algorithms<br/>[GSW13] §3.1, §3.3 Enc, Dec, MultConst, Add, Mult, NAND"]
  GSWAlg --> GSWCorr["GSW/Correctness<br/>[GSW13] §3.3–3.4 errors, NAND circuits"]
  DecompVec --> APDefs["GSW/AP/Defs<br/>[AP14] §3.1–3.3 G, G⁻¹, Lemma 3.5, Claim 3.4"]
  APDefs --> HEPerm["GSW/Bootstrapping/HEPerm<br/>[AP14] §4.1–4.3 ℤ_r indicators, Lemma 4.1, Cor 4.2"]
  HEPerm --> AP14B["GSW/Bootstrapping/AP14<br/>[AP14] §5 BootGen, Bootstrap, Lemma 5.2, 5.3 (worst case)"]
  APDefs --> HAODefs["GSW/HAO15/Defs<br/>[HAO15] §3.1 matrix GSW, Def 4, Lemma 3, Lemma 5"]
  HAODefs --> HAOSlot["GSW/HAO15/SlotSwitch<br/>[HAO15] Cor 2, §3.2 SwitchKeyGen, SlotSwitch"]
  HAOSlot --> HAOB["GSW/Bootstrapping/HAO15<br/>[HAO15] §4 BootKeyGen, Bootstrap, Lemma 7, 8 (worst case)"]
  AP14B --> HAOB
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
  FC --> PH["Common/Probability/PairwiseHash<br/>CMNT11 Def 4.1, Lemma 4.1"]
  BZ["Common/BilinearZeros<br/>zeros of a bilinear form mod q"] --> QH["Common/Probability/QuadraticHash<br/>CMNT11 Lemma 4.2"]
  PH --> QH
  QH --> QHC["Common/Probability/QuadraticHashCRT<br/>CMNT11 Corollary 4.1 (CRT)"]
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

### TFHE (`Schemes/TFHE`, [CGGI20])

The TFHE files are split by topic (one paper construction per file, each file holding the
definition, the algorithm and its theorem), so the import graph follows the paper's proof order:

```mermaid
graph TD
  Torus["Common/Torus<br/>T = ℝ/ℤ, roundScale"] --> Gadget["Common/Gadget<br/>digits, torusDecomp (Alg 1, Lem 3.7)"]
  NegPoly["Common/NegacyclicPoly<br/>T_N[X] as ℤ[X]-module, X^m, ‖r·v‖ ≤ ‖r‖₁‖v‖"]
  TLWE["TFHE/TLWE<br/>phase, IsSample (Def 3.2–3.4, Fact 3.10)"] --> TGSW["TFHE/TGSW<br/>Dec (Def 3.6), IsTGSW (Def 3.8)"]
  TGSW --> Ext["TFHE/ExternalProduct<br/>Def 3.12, Thm 3.13"] --> CMux["TFHE/CMux<br/>Lemma 3.16"] --> BR["TFHE/BlindRotate<br/>Alg 4, Thm 4.3"]
  BR --> Can["TFHE/Canonical<br/>T_N[X] instance, Lemma 3.7"]
  NegPoly --> Can
  Gadget --> Can
  Can --> SE["TFHE/SampleExtract<br/>§4.2"]
  TLWE --> KS["TFHE/KeySwitch<br/>Alg 2, Thm 4.1"]
  Gadget --> KS
  TLWE --> Rnd["Bootstrapping/Rounding<br/>eq. (2)"]
  Torus --> Rnd
  Can --> TV["Bootstrapping/TestVector<br/>Alg 9 line 3"]
  SE --> GB["Bootstrapping/GateBootstrapping<br/>Alg 9–10, Thm 6.2–6.3"]
  SEC --> KSN["TFHE/Noise/KeySwitch<br/>[CGGI20] Thm 4.1 average case (subgaussian)"]
  SGS["Common/Probability/SubgaussianSum"] --> KSN
  KSN --> BRN["TFHE/Noise/BlindRotate<br/>[CGGI20] Thm 3.13, 4.3 average case"]
  SGP["Common/Probability/SubgaussianProcess"] --> BRN
  NMC["Common/NegacyclicMulCoeff"] --> BRN
  BRN --> VN["TFHE/Noise/Variants<br/>[LMKCDEY23] §4.2, [BIPPS22] Lemma 5: LMKCDEY (Alg 3, 4, 6, 7) / FINAL average case"]
  LMKC --> VN
  SEC --> CIRC["TFHE/CircularSecurity<br/>CPA with public keys ≤ 2 circ + 2 LWE"]
  GLWEAssum --> RSEC["TFHE/RingSecurity<br/>[CGGI20] Def 3.1, 3.8: TRLWE/TGSW CPA ≤ 2 GLWE adv"]
  SEC --> RSEC
  LWEA["Lattice/LWE/Assumption"] --> SEC["TFHE/Security<br/>[CGGI20] §2: TLWE CPA ≤ 2 LWE adv"]
  GB --> PBS["Bootstrapping/Programmable<br/>[CJP21] §4.2: programmable bootstrapping (LUT)"]
  PBS --> GPBS["Bootstrapping/GeneralizedPBS<br/>[CLOT21] Alg 3, 6, Thm 4, 7: (κ, ϑ) modulus switching, PBSmanyLUT"]
  GPBS --> WOP["Bootstrapping/WoP<br/>[CLOT21] Alg 4–5, Thm 5–6: PBS without padding"]
  WOP --> LMT["Bootstrapping/LWEMultTensor<br/>[CLOT21] Alg 1 (N = 1), Thm 1: LWE multiplication"]
  LMT --> LMP["Bootstrapping/LWEMultPacked<br/>[CLOT21] Alg 1 (general k, N), Alg 2, Thm 1-3: PackingKS + GLWE mult"]
  SE --> LMP
  RKS --> LMP
  KS --> LMT
  KS --> GB
  Rnd --> GB
  TV --> GB
```

Worst-case (`‖Err‖∞`) statements only: `IsSample s c μ η` means `‖φ_s(c) - μ‖∞ ≤ η`. The
average-case (variance) corollaries and the independence heuristic are not formalized.

#### Follow-up blind rotations (`Schemes/TFHE/Variants`)

Later papers improve the blind rotation; they are separate modules on the same abstract
layer (`IsSample`, `IsTGSW`, `extProd`, `MonoAction`), so CGGI20 stays the base:

```mermaid
graph TD
  BR["TFHE/BlindRotate<br/>MonoAction"] --> GINX["Variants/GINX<br/>[MP21] Fig 4: subset-sum / ternary keys"]
  Ext["TFHE/ExternalProduct"] --> GINX
  BR --> AP["Variants/AP<br/>[MP21] Fig 3: FHEW/AP, base-B_r digits"]
  Gadget["Common/Gadget"] --> AP
  BR --> RKS["Variants/RingKeySwitch<br/>[LMKCDEY23] §2.1: g⁻¹, BV key switch, Auto_t"]
  RKS --> LMK["Variants/LMKCDEY<br/>[LMKCDEY23] Alg 3: automorphism blind rotation"]
  RKS --> FINAL["Variants/FINAL<br/>[BIPPS22] §4–5: NTRU accumulator, ternary CMux"]
  FINAL --> FINALB["Variants/FINALBase<br/>[BIPPS22] §3, §4.5: matrix NTRU, NAND, key switch (Lemma 7)"]
  FINALB --> FINALC["Variants/FINALCanonical<br/>[BIPPS22] §4.4 Lemma 6: modulus switch; Lemma 7 on T_N[X]"]
  FINALB --> FINALD["Variants/FINALDec<br/>[BIPPS22] Lemma 2, Theorem 1: NAND decryption over Z_q"]
  FINALC --> FINALBS["Variants/FINALBootstrap<br/>[BIPPS22] Algorithm 2 complete, worst case"]
  GB --> FINALBS
  Subg --> SGSc["Common/Probability/SubgaussianScaled<br/>real-scaled sum tail"]
  SGSc --> FINALH["TFHE/Noise/FINALHeuristic<br/>[BIPPS22] Heuristic (3), Theorem 1 average case"]
  VN --> FINALH
  FINALD --> FINALH
  NAUT["Common/NegacyclicAut<br/>X ↦ X^t on T_N[X]"] --> CAUT["Variants/CanonicalAut<br/>concrete AutAction"]
  RKS --> CAUT
  CAUT --> LMKC["Variants/LMKCDEYCanonical<br/>[LMKCDEY23] Alg 4, 6, 7"]
  LMK --> LMKC
  BR --> DM15["Variants/DM15<br/>[DM15] §5.1 Alg 1: Ring-GSW accumulator"]
  DM15 --> DM15M["Variants/DM15MsbExtract<br/>[DM15] Alg 2: msbExtract"]
  LMKC --> LMKW["Variants/LMKCDEYWindow<br/>[LMKCDEY23] Alg 3, window w"]
```

The papers analyse these algorithms through variances; every bound in `Variants/` is a
worst-case counterpart that we derived, and the module docstrings say so.

#### Scheme switching (`Schemes/CHIMERA`, [BGGJ20])

CHIMERA places the B/FV plaintext space inside `𝕋_N[X]` and switches with the TFHE layer's
functional key switch and external product:

```mermaid
graph TD
  Can["TFHE/Canonical<br/>T_N[X]"] --> ChSlots["CHIMERA/Slots<br/>§3.1 M = p⁻¹ℝ_ℤ/ℝ_ℤ, VDM slots, integer maps"]
  ChSlots --> ChB2T["CHIMERA/BFVtoTFHE<br/>Alg 1, Prop 2"]
  KS["TFHE/KeySwitch"] --> ChB2T
  ChSlots --> ChT2B["CHIMERA/TFHEtoBFV<br/>Alg 2"]
  Ext["TFHE/ExternalProduct"] --> ChT2B
  LMP["Bootstrapping/LWEMultPacked<br/>coeP, cliftR, tensor"] --> ChMult["CHIMERA/BFVMult<br/>Def 2, Def 3, Prop 1"]
  Ext --> ChMult
```

#### NTRU-based schemes (`Schemes/NTRU`, [LTV12], [LN14])

The roots of the NTRU family: the modified NTRU encryption of [LTV12, §2.7] with its
multikey evaluation (§3.3) and its security from DSPR and RLWE (§2.7.1), and YASHE as stated
in [LN14, §2.4], the flattened (GSW-style) F-NTRU of [DS16], the small-modulus NTRU bootstrapping NTRU-ν-um of [Klu22], and the sparse-key amortized NTRU bootstrapping of [LW26] (Algorithm 2 in a corrected form, with counterexamples to the version as written). Integer keys and noise live in `ℤ[X]/(X^N+1)` (`Common/NegacyclicIntPoly`).

```mermaid
flowchart TD
  NMap["Common/NegacyclicMap<br/>R → S coefficient maps"] --> IntP["Common/NegacyclicIntPoly<br/>ℤ[X]/(X^N+1), red q, ‖xy‖∞ ≤ N‖x‖∞‖y‖∞"]
  NTRUA["Lattice/NTRU/Assumption<br/>BIPPS22 Def 2"] --> DSPR["Lattice/NTRU/DSPR<br/>[LTV12] Def 2.14"]
  IntP --> DSPR
  IntP --> DecZ["Lattice/Decomp/IntLift<br/>digit polynomials over ℤ"]
  DSPR --> LTVD["NTRU/LTV/Defs<br/>[LTV12] §2.7, §3.3.2"]
  DecZ --> LTVD
  LTVD --> LTVC["NTRU/LTV/Correctness<br/>§2.7, Claim 3.2.1 (add, mult, relin)"]
  LTVD --> LTVS["NTRU/LTV/Security<br/>§2.7.1: CPA ≤ 2 DSPR + 2 RLWE"]
  DSPR --> YD["NTRU/YASHE/Defs<br/>[LN14] §2.4"]
  DecZ --> YD
  YD --> YC["NTRU/YASHE/Correctness<br/>[LN14] §3.3: dec, fresh, add, KeySwitch"]
  YC --> YM["NTRU/YASHE/Mult<br/>[LN14] §2.4 Mult: ⌊t/q·c₁c₂⌉, noise under f²"]
  LTVC --> FD["NTRU/FNTRU/Defs<br/>[DS16] §3: Flatten(μI + BitDecomp(c))"]
  FD --> FC["NTRU/FNTRU/Correctness<br/>[DS16] §3.1, §6: dec, fresh, XOR, AND"]
  Hyb["Common/Probability/IidHybrid<br/>hybrid over i.i.d. samples"] --> FS["NTRU/FNTRU/Security<br/>[DS16] §5: CPA ≤ 2 DSPR + 2ℓ RLWE"]
  FC --> FS
  YC --> NUD["NTRU/NTRUnu/Defs<br/>[Klu22] Def 3, 5"]
  NUD --> NUB["NTRU/NTRUnu/Basic<br/>Lemmas 2, 3, 5"]
  NUB --> NUM["NTRU/NTRUnu/ModSwitch<br/>Lemma 6"]
  NUM --> NUK["NTRU/NTRUnu/KeySwitch<br/>Def 4, Lemmas 4, 7"]
  NUK --> NUR["NTRU/NTRUnu/BlindRotate<br/>Fig 1"]
  NUR --> NUS["NTRU/NTRUnu/Bootstrap<br/>Fig 2, Theorem 1"]
  NUS --> NUT["NTRU/NTRUnu/TestPoly<br/>§4 rotation polynomial"]
  NUT --> NUF["NTRU/NTRUnu/FBootstrap<br/>Fig 2 F-Bootstrap, any F"]
  NUF --> NUC["NTRU/NTRUnu/Compute<br/>§4.2 multiplication, amortization"]
  NUC --> NUP["NTRU/NTRUnu/Pack<br/>§4.2 packing key: [LW26] §4.2, [WWHZH26] Alg 2"]
  PiT["Common/Gaussian/PiTsum<br/>Σ over ℤ^N of products"] --> Rho["Common/Gaussian/Rho<br/>ρ_σ, 1-D Poisson summation"]
  Rho --> Qary["Common/Gaussian/Qary<br/>q-ary lattices, character sums, Poisson over L_H"]
  Qary --> Smooth["Common/Gaussian/Smoothing<br/>[SS11] Lemma 2.2 (q-ary)"]
  SD --> SDF["Common/Probability/StatDistFinite<br/>Δ = ½ℓ¹ on finite sets"]
  Smooth --> DGq["Common/Gaussian/DiscreteGaussian<br/>D_ℤ^N,σ,c; [SS11] Lemma 2.4 (q-ary)"]
  SDF --> DGq
  DGq --> SmB["Common/Gaussian/SmoothingBound<br/>[SS11] Lemma 2.1 (both bounds), Banaszczyk tails"]
  SmB --> GTail["Common/Gaussian/Tail<br/>[SS11] Lemma 2.3 corrected + counterexample"]
  Qary --> PP["Common/Gaussian/PerpPerp<br/>(H^⊥)^⊥ = H over 𝔽_q"]
  Had["Common/Matrix/HadamardIneq<br/>|det A| ≤ ∏ ‖A_i‖"] --> IdL["Common/NegacyclicIdealLattice<br/>[ℤ^n : J] ≤ ‖t‖^n for ideals J ∋ t"]
  PP --> ML["Lattice/NTRU/Regularity/ModuleLattice<br/>a^⊥(I_S), L(a, I_S); [SS11] Lemma 3.1"]
  ML --> IM["Lattice/NTRU/Regularity/IdealMinimum<br/>L_S, index q^{|S|d}, λ₁^∞ ≥ q^{|S|/k}/√n"]
  IdL --> IM
  IM --> CRTr["Lattice/NTRU/Regularity/CRT<br/>R_q ≅ ∏ 𝔽_q[x]/Φ_j"]
  Pack["Common/PackingCount<br/>separated points in a cube"] --> SC["Lattice/NTRU/Regularity/ShortCount<br/>N(B,k): both bounds"]
  CRTr --> SC
  SC --> UB["Lattice/NTRU/Regularity/UnionBound<br/>union bound of Lemma 3.2"]
  UB --> L32["Lattice/NTRU/Regularity/Lemma32<br/>[SS11] Lemma 3.2"]
  L32 --> L33["Lattice/NTRU/Regularity/Lemma33<br/>[SS11] Lemma 3.3 (constant 2^{4mn})"]
  L32 --> L34["Lattice/NTRU/Regularity/Lemma34<br/>[SS11] Lemma 3.4"]
  ML --> L34
  SmB --> L34
  L34 --> T31["Lattice/NTRU/Regularity/Theorem31<br/>[SS11] Theorem 3.1"]
  L34 --> L35["Lattice/NTRU/Regularity/Lemma35<br/>[SS11] Lemma 3.5 (rejection probability)"]
  IdL --> NNorm["Common/NegacyclicNorm<br/>‖p·x‖ ≤ ‖p‖₁‖x‖"]
  L35 --> L36["Lattice/NTRU/Regularity/Lemma36<br/>[SS11] Fig. 1 key generation, Lemma 3.6"]
  NNorm --> L36
  FiltB["Common/Probability/FilterBound<br/>rejection sampling Pr ≤ Pr/acc"] --> L36
  DGProd["Common/Gaussian/DiscreteGaussianProd<br/>D_ℤ^2n = D_ℤ^n × D_ℤ^n"] --> T32S
  InclEx["Common/Probability/InclusionExclusion<br/>Pr[∀j ¬B_j] = Σ_S (−1)^|S| Pr[∀j∈S B_j]"] --> T32
  L36 --> T32S["Lattice/NTRU/Regularity/Theorem32Setup<br/>[SS11] Thm 3.2: ratio law, coset events"]
  T32S --> T32["Lattice/NTRU/Regularity/Theorem32<br/>[SS11] Theorem 3.2, first bound"]
  L34 --> T32
  Round["Common/Gaussian/Rounding<br/>rounding φ, D(C) ≤ D(N·ℤ^M)"] --> T32B
  T32 --> T32B["Lattice/NTRU/Regularity/Theorem32Second<br/>[SS11] Theorem 3.2, second bound (σ × √n)"]
  L33 --> T32B
  T32B --> DSPRS["Lattice/NTRU/Regularity/DSPRStatistical<br/>[SS11] ⇒ [LTV12] DSPR statistical for Fig. 1 keys"]
  NMap --> AutNeg["Common/NegacyclicAutNeg<br/>σ: X ↦ X⁻¹, coefficient formula"]
  AutNeg --> AOps["NTRU/AmortNTRU/Ops<br/>[LW26] select, aut. key switching (App D)"]
  NUR --> AOps
  AOps --> AMP["NTRU/AmortNTRU/MPMul<br/>[LW26] Alg 1"]
  NUB --> ASp["NTRU/AmortNTRU/Sparse<br/>[LW26] §4.1 sparse-key recurrence"]
  AMP --> ABS["NTRU/AmortNTRU/Bootstrap<br/>[LW26] Alg 2 (corrected), NAND refresh"]
  ASp --> ABS
  NUP --> ABS
  NUT --> ABS
  ABS --> ACE["NTRU/AmortNTRU/Counterexamples<br/>[LW26] Alg 1–2 as written fail"]
  ABS --> ANand["NTRU/AmortNTRU/Nand<br/>[LW26] §3.1 Enc, Nand, Lemma 2 (corrected); refreshed NAND"]
  NUD --> NUSec["NTRU/NTRUnu/Security<br/>Theorem 2 (DSPR, RLWE, circular)"]
  Hyb --> NUSec
  LTVS --> FS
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
