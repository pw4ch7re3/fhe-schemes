# References

Every PDF the formalization is based on lives in this folder as `<key>.pdf`.
Lean docstrings cite papers as `[key, §section / Definition n / Lemma n]`, using the
numbering of the PDF stored here (the version noted below).

To add a paper: put the PDF here as `<key>.pdf` and add a row below. Keys are
`<initials of authors><two-digit year>` as in the paper's own bibliography style.

| Key | Authors | Title | Venue | Version stored here |
|---|---|---|---|---|
| Reg05 | O. Regev | On Lattices, Learning with Errors, Random Linear Codes, and Cryptography | STOC 2005; J. ACM 56(6), 2009 | arXiv:2401.03703v1 |
| LPR10 | V. Lyubashevsky, C. Peikert, O. Regev | On Ideal Lattices and Learning with Errors over Rings | EUROCRYPT 2010; J. ACM 60(6), 2013 | IACR ePrint 2012/230 |
| BGV12 | Z. Brakerski, C. Gentry, V. Vaikuntanathan | (Leveled) Fully Homomorphic Encryption without Bootstrapping | ITCS 2012 | IACR ePrint 2011/277 |
| FV12 | J. Fan, F. Vercauteren | Somewhat Practical Fully Homomorphic Encryption | IACR ePrint 2012/144 | IACR ePrint 2012/144 |
| DM15 | L. Ducas, D. Micciancio | FHEW: Bootstrapping Homomorphic Encryption in less than a second | EUROCRYPT 2015 | IACR ePrint 2014/816 |
| CGGI20 | I. Chillotti, N. Gama, M. Georgieva, M. Izabachène | TFHE: Fast Fully Homomorphic Encryption over the Torus | J. Cryptology 33, 2020 | IACR ePrint 2018/421 |
| BIPPS22 | C. Bonte, I. Iliashenko, J. Park, H. V. L. Pereira, N. P. Smart | FINAL: Faster FHE instantiated with NTRU and LWE | ASIACRYPT 2022 | IACR ePrint 2022/074 |
| LMKCDEY23 | Y. Lee, D. Micciancio, A. Kim, R. Choi, M. Deryabin, J. Eom, D. Yoo | Efficient FHEW Bootstrapping with Small Evaluation Keys, and Applications to Threshold Homomorphic Encryption | EUROCRYPT 2023 | IACR ePrint 2022/198 (version of June 10, 2023) |
| CKKS17 | J. H. Cheon, A. Kim, M. Kim, Y. Song | Homomorphic Encryption for Arithmetic of Approximate Numbers | ASIACRYPT 2017 | IACR ePrint 2016/421 |
| DGHV10 | M. van Dijk, C. Gentry, S. Halevi, V. Vaikuntanathan | Fully Homomorphic Encryption over the Integers | EUROCRYPT 2010 | IACR ePrint 2009/616 |
| CMNT11 | J.-S. Coron, A. Mandal, D. Naccache, M. Tibouchi | Fully Homomorphic Encryption over the Integers with Shorter Public Keys | CRYPTO 2011 | IACR ePrint 2011/441 |
| CNT12 | J.-S. Coron, D. Naccache, M. Tibouchi | Public Key Compression and Modulus Switching for Fully Homomorphic Encryption over the Integers | EUROCRYPT 2012 | IACR ePrint 2011/440 |
| CLT13 | J.-S. Coron, T. Lepoint, M. Tibouchi | Batch Fully Homomorphic Encryption over the Integers | EUROCRYPT 2013 | IACR ePrint 2013/036 |
| CS15 | J. H. Cheon, D. Stehlé | Fully Homomorphic Encryption over the Integers Revisited | EUROCRYPT 2015 | IACR ePrint 2016/837 |
| CLT14 | J.-S. Coron, T. Lepoint, M. Tibouchi | Scale-Invariant Fully Homomorphic Encryption over the Integers | PKC 2014 | IACR ePrint 2014/032 |
| KLYC13 | J. Kim, M. S. Lee, A. Yun, J. H. Cheon | CRT-based Fully Homomorphic Encryption over the Integers | IACR ePrint 2013/057 | IACR ePrint 2013/057 |

## Where each paper is used

| Key | Lean modules |
|---|---|
| Reg05 | `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (§2 `A_{s,χ}`, §4), `Lattice/LWE/Algorithms`, `Lattice/Regev/*` (§5, Lemma 5.1, Lemma 5.4), `Common/Probability/LeftoverHash` (Claim 5.3) |
| LPR10 | `Lattice/RLWE/Defs` (Definition 3.1, original ring-LWE; we use the simplified form), `Common/CanonicalEmbedding` (§2.3.2 canonical embedding) |
| BGV12 | `Common/Centered`, `Common/NegacyclicRing` (§2), `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (Definition 2), `Lattice/RLWE/Defs`, `Lattice/RLWE/Assumption` (Definition 4), `Lattice/Encoding` (§3.1 `E.Dec`), `Lattice/Decomp` (§3.2 `BitDecomp`, `Powersof2`, Lemma 2), `Lattice/LPR/DecryptionFailure` (Definition 3, B-bounded), `Lattice/GLWE` (Definition 5), `Lattice/ModSwitch` (Definitions 6, 7, Lemma 4 for `ℤ` and `ℤ[X]/(X^N+1)`) |
| FV12 | `Common/Centered`, `Common/Rounding`, `Common/NegacyclicRing`, `Common/NegacyclicMul` (§2.1), `Lattice/Encoding`, `Lattice/LPR/*` (§3.2 `LPR.ES`, Lemma 1, semantic security), `Lattice/RLWE/Assumption` (Definition 1) |
| BIPPS22 | `Common/Probability/Subgaussian` (§2.2 Definition 1, Pythagorean additivity), `Lattice/NTRU/Assumption` (§2.4 Definitions 2, 3) |
| CKKS17 | `Common/CanonicalEmbedding` (§2.2 canonical embedding norm and its first two properties) |
| DGHV10 | `Lattice/ApproxGCD/*` (§3 `D_{γ,ρ}(p)`, Definition 4.1), `Common/MvPolyBound` (Lemma 3.5 bound), `Common/HammingWeightBits` (Lemma 6.3), `Schemes/DGHV/{Defs,Algorithms,Correctness}` (§3, Lemmas A.1, 3.5, A.2, 3.3; Lemma A.1 bound corrected), `Schemes/DGHV/Bootstrapping/{Squash,ColumnSum,DecCircuit}` (§6.1, Lemma 6.1, Theorem 6.2 with a boolean-interpolation final stage), `Common/EvalBound` (Lemma 3.5 bound carried through circuits), `Common/Crypto/{Bootstrappable,GentryBootstrap}` (Definitions 2.2–2.6, Theorem 2.7 correctness and compactness), `Common/Probability/SubsetSumUniform` (Lemma 4.4), `Common/CarrySave` (three-for-two trick of Theorem 6.2), `Schemes/DGHV/Security/Reduction` (deterministic steps of Theorem 4.2), `Schemes/DGHV/Security/Lemma43` (Lemma 4.3, precise fixed-key form), `Schemes/DGHV/Security/LearnLSB` + `Common/Probability/Amplify` (§4.1 Learn-LSB majority vote, §4.1.1 amplification), `Common/BinaryGCD` + `Schemes/DGHV/Security/BinaryGCDOracle` (§4.1 Steps 3–4), `Common/Probability/{OracleComp,OddCoprime}` + `Schemes/DGHV/Security/Solver` (§4.1 solver for one key, Step 4 gcd probability with explicit constant), `Schemes/DGHV/Security/{KeyStructure,KeyGenProb}` + `Common/Probability/{MaxDecomp,FiniteCoins}` + `Common/PowerSum` (§4.1 Step 1, KeyGen distribution, Pr[G] lower bound), `Schemes/DGHV/Security/KeyLemma44` (Lemma 4.4 averaged over KeyGen keys), `Common/Probability/Trials` + `Common/NearMultiples` + `Schemes/DGHV/Security/Verify` (§4.1.1 repetition with a candidate check), `Schemes/DGHV/Security/{SolverB,RunProb,Reshape}` (§4.1–4.1.1 one run of B and its success probability), `Schemes/DGHV/Security/Theorem42` (Theorem 4.2 with explicit constants) |
| CMNT11 | `Schemes/DGHV/Variants/QuadraticKey` + `Common/ArithCircuit` (§3.1 scheme with quadratic public key, §3.3 permitted circuits, Remark 3.3, Lemma 3.1 / App. B), `Common/Probability/PairwiseHash` (Definition 4.1, Lemma 4.1), `Common/BilinearZeros` + `Common/Probability/QuadraticHash` (Lemma 4.2; needs q ≥ 2^α), `Common/Probability/QuadraticHashCRT` (Corollary 4.1 / App. C; needs log q/log p ≤ p), `Schemes/DGHV/Variants/QuadraticKeyLemmaD1` (Lemma D.1 for a fixed key; quotient is Σb(pqq+qr+rq), not Σbqq), `…/QuadraticKeyLemmaD1Avg` (Lemma D.1 over pk: needs p ∤ q_0), `Lattice/ApproxGCD/ErrorFree` (Definition 4.2), `…/QuadraticKeyQ0` (q_0 structure, Pr[p ∣ q_0]), `…/QuadraticKeySolver` + `…/QuadraticKeyReshape` + `…/QuadraticKeyTheorem41` (Theorem 4.1 / App. D with explicit constants; good (p, q_0) density ε, not ε/2; a check step on fresh samples is added; needs α ≤ λ, λ ≥ 2) |
| CNT12 | `Lattice/ApproxGCD/Assumption` (Definitions 1, 3), `Schemes/DGHV/Variants/CompressedKey` (§3.1), `Schemes/DGHV/Variants/CompressedKeySecurity` (Lemma 1, corrected proof), `Common/Probability/StatDist` (§3.3 statistical distance), `Schemes/DGHV/Leveled/{ModSwitch,Correctness}` (§5.2–5.5, Lemmas 4, 5, SwitchKey, Theorem 3 induction step), `Schemes/DGHV/Leveled/Security` (simulation step of Theorem 4) |
| CLT13, CS15 | consulted for DGHV10 Theorem 4.2 (CLT13 Lemma 12 is again a sketch that defers to DGHV10; CS15 proves security of a different scheme from decisional AGCD); not formalized |
| DM15, CGGI20 | used by the TFHE/FHEW formalization (`Schemes/TFHE`) |
| CGGI20, LMKCDEY23 | shared layer: `Common/NegacyclicPoly` ([CGGI20, §2, Def. 2.4] `A_N[X]` as coefficient vectors with the `ℤ[X]` action), `Common/NegacyclicAut` ([LMKCDEY23, §2.1] automorphisms `X ↦ X^t`, norm-preserving signed permutations); used by TFHE (`Schemes/TFHE/Variants`) and by CKKS homomorphic linear maps |
| CLT13 | `Common/CRT` (§1 footnote 5), `Schemes/BatchDGHV/{Defs,Algorithms}` (§3.1, App. A permitted circuits), `Schemes/BatchDGHV/Correctness` (eq. (15) sharpened, last step of (15) refuted; Lemma 1 / Definition 4), `Schemes/BatchDGHV/Bootstrapping/Squash` (§4.1, App. D.1 hint KeyGen, Lemma 4 via the per-slot argument of [CMNT11, App. E]), `Schemes/BatchDGHV/Bootstrapping/Recrypt` (§4.2 Recrypt, Theorem 2, §4.3 ℓ-Permute) |
| CLT14 | consulted for CLT13 Lemma 12 (§6: decisional noise must exceed search noise by `log(τ+1) + λ`) |
| KLYC13 | consulted for CLT13 Lemmas 11–12 (Lemmas 2–3: DACD → k-DACD; DACD itself is assumed) |
