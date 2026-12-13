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
| BGV12 | Z. Brakerski, C. Gentry, V. Vaikuntanathan | (Leveled) Fully Homomorphic Encryption without Bootstrapping | ITCS 2012; ACM TOCT 6(3), 2014 | IACR ePrint 2011/277 |
| FV12 | J. Fan, F. Vercauteren | Somewhat Practical Fully Homomorphic Encryption | IACR ePrint 2012/144 | IACR ePrint 2012/144 |
| KPZ21 | A. Kim, Y. Polyakov, V. Zucca | Revisiting Homomorphic Encryption Schemes for Finite Fields | ASIACRYPT 2021 | IACR ePrint 2021/204 |
| CKKS17 | J. H. Cheon, A. Kim, M. Kim, Y. Song | Homomorphic Encryption for Arithmetic of Approximate Numbers | ASIACRYPT 2017 | IACR ePrint 2016/421 |
| CJP21 | I. Chillotti, M. Joye, P. Paillier | Programmable Bootstrapping Enables Efficient Homomorphic Inference of Deep Neural Networks | CSCML 2021 | IACR ePrint 2021/091 |
| KPP22 | A. Kim, A. Papadimitriou, Y. Polyakov | Approximate Homomorphic Encryption with Reduced Approximation Error | CT-RSA 2022 | IACR ePrint 2020/1118 |
| CHKKS19 | J. H. Cheon, K. Han, A. Kim, M. Kim, Y. Song | A Full RNS Variant of Approximate Homomorphic Encryption | SAC 2018 (LNCS 11349, 2019) | IACR ePrint 2018/931 |
| LM21 | B. Li, D. Micciancio | On the Security of Homomorphic Encryption on Approximate Numbers | EUROCRYPT 2021 | IACR ePrint 2020/1533 |
| GV23 | R. Geelen, F. Vercauteren | Bootstrapping for BGV and BFV Revisited | EUROCRYPT 2023 | IACR ePrint 2022/1363 |
| CH18 | H. Chen, K. Han | Homomorphic Lower Digits Removal and Improved FHE Bootstrapping | EUROCRYPT 2018 | IACR ePrint 2018/067 |
| LMSS22 | B. Li, D. Micciancio, M. Schultz, J. Sorrell | Securing Approximate Homomorphic Encryption Using Differential Privacy | CRYPTO 2022 | IACR ePrint 2022/816 |
| MW17 | D. Micciancio, M. Walter | Gaussian Sampling over the Integers: Efficient, Generic, Constant-Time | CRYPTO 2017 | IACR ePrint 2017/259 |
| MW18 | D. Micciancio, M. Walter | On the Bit Security of Cryptographic Primitives | EUROCRYPT 2018 | IACR ePrint 2018/077 |
| CHKKS18 | J. H. Cheon, K. Han, A. Kim, M. Kim, Y. Song | Bootstrapping for Approximate Homomorphic Encryption | EUROCRYPT 2018 | IACR ePrint 2018/153 |
| HK20 | K. Han, D. Ki | Better Bootstrapping for Approximate Homomorphic Encryption | CT-RSA 2020 | IACR ePrint 2019/688 |
| LLKKNK22 | Y. Lee, J.-W. Lee, Y.-S. Kim, Y. Kim, J.-S. No, H. Kang | High-Precision Bootstrapping for Approximate Homomorphic Encryption by Error Variance Minimization | EUROCRYPT 2022 | IACR ePrint 2020/1549 |
| BMTH21 | J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, J.-P. Hubaux | Efficient Bootstrapping for Approximate Homomorphic Encryption with Non-Sparse Keys | EUROCRYPT 2021 | IACR ePrint 2020/1203 |
| BTH22 | J.-P. Bossuat, J. R. Troncoso-Pastoriza, J.-P. Hubaux | Bootstrapping for Approximate Homomorphic Encryption with Negligible Failure-Probability by Using Sparse-Secret Encapsulation | ACNS 2022 | IACR ePrint 2022/024 |
| DM15 | L. Ducas, D. Micciancio | FHEW: Bootstrapping Homomorphic Encryption in less than a second | EUROCRYPT 2015 | IACR ePrint 2014/816 |
| CGGI20 | I. Chillotti, N. Gama, M. Georgieva, M. Izabachène | TFHE: Fast Fully Homomorphic Encryption over the Torus | J. Cryptology 33, 2020 | IACR ePrint 2018/421 |
| BIPPS22 | C. Bonte, I. Iliashenko, J. Park, H. V. L. Pereira, N. P. Smart | FINAL: Faster FHE instantiated with NTRU and LWE | ASIACRYPT 2022 | IACR ePrint 2022/074 |
| LMKCDEY23 | Y. Lee, D. Micciancio, A. Kim, R. Choi, M. Deryabin, J. Eom, D. Yoo | Efficient FHEW Bootstrapping with Small Evaluation Keys, and Applications to Threshold Homomorphic Encryption | EUROCRYPT 2023 | IACR ePrint 2022/198 (version of June 10, 2023) |
| DGHV10 | M. van Dijk, C. Gentry, S. Halevi, V. Vaikuntanathan | Fully Homomorphic Encryption over the Integers | EUROCRYPT 2010 | IACR ePrint 2009/616 |
| CMNT11 | J.-S. Coron, A. Mandal, D. Naccache, M. Tibouchi | Fully Homomorphic Encryption over the Integers with Shorter Public Keys | CRYPTO 2011 | IACR ePrint 2011/441 |
| CNT12 | J.-S. Coron, D. Naccache, M. Tibouchi | Public Key Compression and Modulus Switching for Fully Homomorphic Encryption over the Integers | EUROCRYPT 2012 | IACR ePrint 2011/440 |
| CLT13 | J.-S. Coron, T. Lepoint, M. Tibouchi | Batch Fully Homomorphic Encryption over the Integers | EUROCRYPT 2013 | IACR ePrint 2013/036 |
| CS15 | J. H. Cheon, D. Stehlé | Fully Homomorphic Encryption over the Integers Revisited | EUROCRYPT 2015 | IACR ePrint 2016/837 |

## Module map

| Key | Modules |
|---|---|
| Reg05 | `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (§2 `A_{s,χ}`, §4), `Lattice/LWE/Algorithms`, `Lattice/Regev/*` (§5, Lemma 5.1, Lemma 5.4), `Common/Probability/LeftoverHash` (Claim 5.3) |
| LPR10 | `Lattice/RLWE/Defs` (Definition 3.1, original ring-LWE; we use the simplified form), `Common/CanonicalEmbedding` (§2.3.2 canonical embedding) |
| BGV12 | `Common/Centered`, `Common/NegacyclicRing` (§2), `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (Definition 2), `Lattice/RLWE/Defs`, `Lattice/RLWE/Assumption` (Definition 4), `Lattice/Encoding` (§3.1 `E.Dec`), `Lattice/Decomp` (§3.2 `BitDecomp`, `Powersof2`, Lemma 2), `Lattice/LPR/DecryptionFailure` (Definition 3, B-bounded), `Lattice/GLWE` (Definition 5), `Lattice/ModSwitch` (Definitions 6, 7, Lemma 4 for `ℤ` and `ℤ[X]/(X^N+1)`) |
| FV12 | `Common/Centered`, `Common/Rounding`, `Common/NegacyclicRing`, `Common/NegacyclicMul` (§2.1), `Lattice/Encoding`, `Lattice/LPR/*` (§3.2 `LPR.ES`, Lemma 1, semantic security), `Lattice/RLWE/Assumption` (Definition 1), `Common/InfNorm` (§2.1 `δ_R`), `Schemes/BFV` (§3.2, root of the KPZ21 variant) |
| BIPPS22 | `Common/Probability/Subgaussian` (§2.2 Definition 1, Pythagorean additivity), `Lattice/NTRU/Assumption` (§2.4 Definitions 2, 3) |
| KPZ21 | `Common/InfNorm` (§2 `δ_R`), `Lattice/Encoding/Rounded` (§3.1), `Lattice/PolyEncoding` (§2.1–2.2, §3.1), `Lattice/PubKeyRLWE` (§2.2), `Schemes/BGV` (§2.2.1, incl. `ModSwitch`, `KeySwitch`), `Common/NegacyclicMap` (§2.2.1), `Schemes/BFV` (§2.2.2, §3.1, `KeySwitch`, `Mult` = §3.1 Eq. (10)), `Lattice/KeySwitch` (App. B.1.1, Remark 2.1), `Common/CoeffBound` (§2 `δ_R` over ℤ, ℚ) |
| DGHV10 | `Lattice/ApproxGCD/*` (§3 `D_{γ,ρ}(p)`, Definition 4.1), `Common/MvPolyBound` (Lemma 3.5 bound), `Common/HammingWeightBits` (Lemma 6.3), `Schemes/DGHV/{Defs,Algorithms,Correctness}` (§3, Lemmas A.1, 3.5, A.2, 3.3; Lemma A.1 bound corrected), `Schemes/DGHV/Bootstrapping/{Squash,ColumnSum,DecCircuit}` (§6.1, Lemma 6.1, Theorem 6.2 with a boolean-interpolation final stage), `Common/EvalBound` (Lemma 3.5 bound carried through circuits), `Common/Crypto/{Bootstrappable,GentryBootstrap}` (Definitions 2.2–2.6, Theorem 2.7 correctness and compactness), `Common/Probability/SubsetSumUniform` (Lemma 4.4), `Common/CarrySave` (three-for-two trick of Theorem 6.2), `Schemes/DGHV/Security/Reduction` (deterministic steps of Theorem 4.2), `Schemes/DGHV/Security/Lemma43` (Lemma 4.3, precise fixed-key form), `Schemes/DGHV/Security/LearnLSB` + `Common/Probability/Amplify` (§4.1 Learn-LSB majority vote, §4.1.1 amplification) |
| CMNT11 | cited by `Schemes/DGHV/Variants/CompressedKey` as the compression technique CNT12 improves; not formalized separately |
| CNT12 | `Lattice/ApproxGCD/Assumption` (Definitions 1, 3), `Schemes/DGHV/Variants/CompressedKey` (§3.1), `Schemes/DGHV/Variants/CompressedKeySecurity` (Lemma 1, corrected proof), `Common/Probability/StatDist` (§3.3 statistical distance), `Schemes/DGHV/Leveled/{ModSwitch,Correctness}` (§5.2–5.5, Lemmas 4, 5, SwitchKey, Theorem 3 induction step), `Schemes/DGHV/Leveled/Security` (simulation step of Theorem 4) |
| CLT13, CS15 | consulted for DGHV10 Theorem 4.2 (CLT13 Lemma 12 is again a sketch that defers to DGHV10; CS15 proves security of a different scheme from decisional AGCD); not formalized |
| DM15, CGGI20 | used by the TFHE/FHEW formalization (`Schemes/TFHE`) |
| CKKS17 | `Common/CanonicalEmbedding` (§2.2), `Common/CanonicalEmbeddingReal` (§2.2, `S = ℝ[X]/(X^N+1)`), `Lattice/IntLift` (§2.1 `[z]_q`, §3.3 rounding), `Schemes/CKKS` (§3.3–3.4: valid encryption, KeyGen/Enc/Dec/Add/Mult/RS, Lemma 1 noise part, Lemmas 2–3 with worst-case constants; `Encoding`: §3.2/§3.4 `Ecd`/`Dcd`, Lemma 1 decoding part), `Common/CanonicalEmbeddingInverse` (§3.2 `σ⁻¹`, `σ : S → H` onto), `Common/NegacyclicRingAut` (§3.4 κ_t: X ↦ X^t, action on σ_j), `Schemes/CKKS/PowerTransversal` (§3.2 slot set ⟨5⟩, from `ZMod.orderOf_five`; §3.4 κ_{5^k} rotates slots) |
| CJP21 | stored for the TFHE programmable-bootstrapping variant; no modules yet |
| LM21 | `Common/Crypto/HE` (§2 HE schemes, Definition 2 IND-CPA^D, Lemma 1 easy direction), `Schemes/CKKS/Security` (§4.1 Eq. (2), Theorem 1) |
| KPP22 | `Schemes/CKKS/ReducedError` (§3.2 `Mult'` = rescale then multiply) |
| GV23 | `Lattice/Bootstrapping/RoundDown` (§3.3 last step `[⌊w/p^{e-r}⌉]_{p^r}`), `Schemes/BGV/Bootstrapping/SimplifiedDecryption` (§3.2 Eq. (8), §3.3 Eqs. (10), (11)), `Schemes/BFV/Bootstrapping/SimplifiedDecryption` (§3.2 Eq. (9), §3.3 Eq. (12)), `Common/LiftingPolynomial` (§6.1 Lemma 3, via interpolation modulo `p^e`), `Common/DigitRetain` (§6.2 Lemma 4), `Lattice/Bootstrapping/DigitExtract` (§6.1 Algorithm 1 and §6.2 Algorithm 2, output `⌊w/p^v⌉ mod p^{e−v}` for odd `p`), `Common/DiagonalMethod` (§4.1 Eqs. (14), (15), baby-step/giant-step split) |
| CH18 | `Common/DigitRetain` (Lemma 3 = GV23 Lemma 4, via forward differences of `n − [n]_p`) |
| LMSS22 | `Common/Probability/FiniteDivergence` (Definitions 2, 3, 26; `Δ² ≤ 2H²`, `H² ≤ D/2`), `Common/Probability/BitSecurityDivergence` (Definition 7; Lemma 4 is false as stated, explicit counterexample; corrected `δ_BS ≤ D`), `Common/Probability/DiscreteGaussianKL` (Definitions 16, 17, Proposition 1, Lemma 6 for `n = 1`), `Common/Probability/DiscreteGaussianKLn` (Lemma 6 for `ℤⁿ`, KL additive over independent coordinates), `Common/Probability/AbortingDistinguisher` (Definition 6; Lemma 5 is false as stated, explicit counterexample; corrected one-sample `adv ≤ 2H² ≤ D`), `Common/Probability/AdaptiveTranscript` (Lemma 5 corrected: `adv ≤ q·max D`), `Common/Probability/DecisionBitSecurity` (Theorem 1 per adversary, Theorem 2 on the oracle-transcript model), `Common/Crypto/HEDecMech` (Definition 15, Algorithms 2, 3; `G₁` simulatable by a decryption-free adversary) |
| MW18 | `Common/Probability/AbortingDistinguisher` (Definitions 9, 10: `α`, `β`, `δ`, `adv = αδ²`), `Common/Probability/DecisionBitSecurity` (Corollary 2, Theorem 8 for `δ = √(D/2)`; restart game replaced by a conditional-KL bound) |
| MW17 | `Common/Probability/AdaptiveTranscript` (Lemma 3.2 + KL sub-additivity), `Common/Probability/Pinsker` (pythagorean property of `√(D/2)`, cited in §3), `Common/Probability/BitSecurityTransfer` (Lemma 3.3 for `δ = √(D/2)`) |
| CHKKS19 | `Common/RNS` (q̂_j, CRT lift `[·]_q`→ℤ with absolute value ≤ ℓQ/2, §2.2 Lemma 1 style `Conv`), `Lattice/RNS/ModSwitch` (§2.2 ModUp/ModDown), `Lattice/RNS/Rescale` (§4 RS = App. A rescaling, error ≤ 1/2), `convZ_cast`/`two_mul_abs_convZ_le` (Conv for any residue vector), `modDownZ`/`modDown_eq_toRNS` (integer computed by ModDown) |
| CHKKS18 | `Common/Approx/SineApprox` (§3.1), `Common/Approx/ExpTaylor` (§3.2 Taylor remainder), `Common/Approx/DoubleAngle` (§3.2 squaring, exact error `(1+e)^{2^r} − 1`), `Schemes/CKKS/Bootstrapping/EvalMod` (§3.2 algorithm, §3.1–3.2 accuracy), `Schemes/CKKS/Bootstrapping/ModRaise` (§5.1 ModRaise, §5.3 bound on `I`; even `q` needs `(h+2)/2`), `Schemes/CKKS/Bootstrapping/CoeffToSlot` (§4.1 `τ⁻¹`, §5.1 CoeffToSlot/SlotToCoeff, Fig. 2 slot pipeline; homomorphic linear maps not yet), `Schemes/CKKS/RNS/LinearTransform` (§4.3 Eq. (1), Algorithm 1 diagonal method homomorphically: `Σ_v δ_v ⊙ Rot_{5^v}`, worst-case bounds, slot formula), `Schemes/CKKS/Bootstrapping/HomCoeffToSlot` (§4.2 Conj = κ_{2N−1}, §4.3 Alg. 1 + §5.1 CoeffToSlot homomorphically: exact slot formula `Σ δA_v κ_{5^v} m + Σ δB_v κ_{5^v} m̄`, noise bound, diagonal-rounding slot error; SlotToCoeff `U₀z₀ + U₁z₁` likewise) |
| HK20 | `Common/Approx/Interpolation` (§4.1 Theorem 1 via generalized Rolle, Eq. 3 bound for `cos 2πt`), `Common/Approx/CosDoubleAngle` (§4.3 double angle, worst-case error `e ↦ 2e(2+e)`), `Schemes/CKKS/Bootstrapping/EvalModCos` (§4 EvalMod), `Common/Approx/ChebyshevNodes` (§4.1 bound on `‖w(t)‖`, stated without proof in the paper; far intervals need AM–GM since single factors reach `j + 2ε`), `Schemes/CKKS/Bootstrapping/EvalModCosNodes` (§4.1–4.3 end-to-end with optimized nodes), `Schemes/CKKS/RNS/Rotation` (rotation keys = §3.1 KSGen(κ_t(s), s)), `Schemes/CKKS/RNS/HybridKeySwitch` (§3.1 KSGen / generalized key switching with `dnum` blocks, App. A Theorem 2 in corrected worst-case form: the paper's `‖ε‖ < ‖s‖₁` drops the ModDown error and the ModUp factor `α`) |
| BMTH21 | `Common/Approx/ChebyshevSplit` (§3 Alg. 1 step 5: `p = q·T_n + r` with explicit `q, r`), `Schemes/CKKS/Bootstrapping/EvalRecurse` (§3.2 Alg. 2: value correctness, exact scales) |
| BTH22 | `Schemes/CKKS/Bootstrapping/EncapsulatedModRaise` (§3.2 Alg. 1, `I` bounded by sparse `h̃`; key switching abstract) |
| LLKKNK22 | `Common/Approx/VarianceMin` (§4.4 Eq. 3–4 Theorem 1, §5.1 Theorem 2; finitely supported `Pr_T`, `w_i > 0`), `Schemes/CKKS/Bootstrapping/EvalModVarMin` (`f_mod`, Chebyshev basis) |
| CGGI20, LMKCDEY23 | shared layer: `Common/NegacyclicPoly` ([CGGI20, §2, Def. 2.4] `A_N[X]` as coefficient vectors with the `ℤ[X]` action), `Common/NegacyclicAut` ([LMKCDEY23, §2.1] automorphisms `X ↦ X^t`, norm-preserving signed permutations); used by TFHE (`Schemes/TFHE/Variants`) and by CKKS homomorphic linear maps |
