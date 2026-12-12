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
| CJP21 | I. Chillotti, M. Joye, P. Paillier | Programmable Bootstrapping Enables Efficient Homomorphic Inference of Deep Neural Networks | CSCML 2021 | IACR ePrint 2021/091 |
| MP21 | D. Micciancio, Y. Polyakov | Bootstrapping in FHEW-like Cryptosystems | WAHC 2021 | IACR ePrint 2020/086 (version of April 18, 2024) |
| BIPPS22 | C. Bonte, I. Iliashenko, J. Park, H. V. L. Pereira, N. P. Smart | FINAL: Faster FHE instantiated with NTRU and LWE | ASIACRYPT 2022 | IACR ePrint 2022/074 |
| LMKCDEY23 | Y. Lee, D. Micciancio, A. Kim, R. Choi, M. Deryabin, J. Eom, D. Yoo | Efficient FHEW Bootstrapping with Small Evaluation Keys, and Applications to Threshold Homomorphic Encryption | EUROCRYPT 2023 | IACR ePrint 2022/198 (version of June 10, 2023) |
| CLOT21 | I. Chillotti, D. Ligier, J.-B. Orfila, S. Tap | Improved Programmable Bootstrapping with Larger Precision and Efficient Arithmetic Circuits for TFHE | ASIACRYPT 2021 | IACR ePrint 2021/729 (version of November 2021) |
| CKKS17 | J. H. Cheon, A. Kim, M. Kim, Y. Song | Homomorphic Encryption for Arithmetic of Approximate Numbers | ASIACRYPT 2017 | IACR ePrint 2016/421 |
| GSW13 | C. Gentry, A. Sahai, B. Waters | Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based | CRYPTO 2013 | IACR ePrint 2013/340 |
| AP14 | J. Alperin-Sheriff, C. Peikert | Faster Bootstrapping with Polynomial Error | CRYPTO 2014 | IACR ePrint 2014/094 (version of June 13, 2014) |
| HAO15 | R. Hiromasa, M. Abe, T. Okamoto | Packing Messages and Optimizing Bootstrapping in GSW-FHE | PKC 2015, LNCS 9020, pp. 699–715 | publisher version |
| BGGJ20 | C. Boura, N. Gama, M. Georgieva, D. Jetchev | CHIMERA: Combining Ring-LWE-based Fully Homomorphic Encryption Schemes | J. Mathematical Cryptology 14(1), 2020 | IACR ePrint 2018/758 |
| LHHMQ21 | W.-j. Lu, Z. Huang, C. Hong, Y. Ma, H. Qu | PEGASUS: Bridging Polynomial and Non-polynomial Evaluations in Homomorphic Encryption | IEEE S&P 2021 | IACR ePrint 2020/1606 |

## Where each paper is used

| Key | Lean modules |
|---|---|
| Reg05 | `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (§2 `A_{s,χ}`, §4), `Lattice/LWE/Algorithms`, `Lattice/Regev/*` (§5, Lemma 5.1, Lemma 5.4), `Common/Probability/LeftoverHash` (Claim 5.3) |
| LPR10 | `Lattice/RLWE/Defs` (Definition 3.1, original ring-LWE; we use the simplified form), `Common/CanonicalEmbedding` (§2.3.2 canonical embedding) |
| BGV12 | `Common/Centered`, `Common/NegacyclicRing` (§2), `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (Definition 2), `Lattice/RLWE/Defs`, `Lattice/RLWE/Assumption` (Definition 4), `Lattice/Encoding` (§3.1 `E.Dec`), `Lattice/Decomp` (§3.2 `BitDecomp`, `Powersof2`, Lemma 2), `Lattice/LPR/DecryptionFailure` (Definition 3, B-bounded), `Lattice/GLWE` (Definition 5), `Lattice/ModSwitch` (Definitions 6, 7, Lemma 4 for `ℤ` and `ℤ[X]/(X^N+1)`) |
| FV12 | `Common/Centered`, `Common/Rounding`, `Common/NegacyclicRing`, `Common/NegacyclicMul` (§2.1), `Lattice/Encoding`, `Lattice/LPR/*` (§3.2 `LPR.ES`, Lemma 1, semantic security), `Lattice/RLWE/Assumption` (Definition 1) |
| CGGI20 | `Schemes/TFHE/Noise/BlindRotate` (Theorems 3.13, 4.3 average case, subgaussian form), `Schemes/TFHE/CircularSecurity` (§5.3, §8 circular-security assumption, made explicit), `Schemes/TFHE/RingSecurity` (Definitions 3.1, 3.6, 3.8: semantic security of TRLWE and TGSW from decision GLWE, on the discretized torus of [CJP21, §3.2]), `Schemes/TFHE/Noise/KeySwitch` (Algorithm 2, Theorem 4.1 average case, subgaussian form), `Schemes/TFHE/Security` (§2 after Definition 2.5: semantic security of TLWE from decision LWE, on the discretized torus of [CJP21, §3.2]), `Common/Torus` (§2 Notations, §2.2), `Common/NegacyclicPoly` (§2, Def. 2.4, §4.2 antiperiodic indexes), `Common/Gadget` (Algorithm 1, Lemma 3.7, Algorithm 2), `Schemes/TFHE/*`: TLWE (Def. 2.5, 3.1–3.4, Fact 3.5, 3.10), TGSW (Def. 3.6, 3.8), ExternalProduct (Def. 3.12, Thm 3.13), CMux (Lemma 3.16), BlindRotate (Algorithm 4, Thm 4.3), Canonical (Algorithm 1, Lemma 3.7), SampleExtract (§4.2), KeySwitch (Algorithm 2, Thm 4.1, Remark 2), Bootstrapping/* (Algorithms 9–10, eq. (2), Thm 6.2–6.3) |
| DM15 | `Schemes/TFHE/Bootstrapping/GateBootstrapping` (remark: §4 Definition 1, Algorithm 1, Theorem 8, the FHEW refresh that TFHE's Algorithm 9 revisits); `Schemes/TFHE/Variants/DM15` (§4.2 Fact 9 / §5.1 Algorithm 1: Ring-GSW accumulator `ACC ← ACC ⊡ E_{i,j,c}`, worst-case bound; `Schemes/TFHE/Variants/DM15MsbExtract` (§5.1 Algorithm 2 lines 1–2: msbExtract via the coefficient-sum test vector)) |
| BGV12 | also `Common/Gadget` (§3.2 BitDecomp / Powersof2, Lemma 2, generalised to base B) |
| MP21 | `Schemes/TFHE/Variants/GINX` (§3.1, Figures 1, 2, 4: subset-sum keys, ternary `U = {1, −1}`), `Schemes/TFHE/Variants/AP` (§3.1, Figures 1–3) |
| LMKCDEY23 | `Schemes/TFHE/Variants/RingKeySwitch` (§2.1: BV key switching, automorphisms `Auto_t`), `Schemes/TFHE/Variants/LMKCDEY` (§3.1, Algorithm 3 with window `w = 1`); `Common/NegacyclicAut` + `Schemes/TFHE/Variants/CanonicalAut` (concrete `X ↦ X^t` on `T_N[X]`), `Schemes/TFHE/Variants/LMKCDEYCanonical` (Algorithm 4 for even `α_i`, Algorithm 6 `brk_nsum`, Algorithm 7 round-to-odd; see the module remark on the `X^{−Σs}` placement); `Schemes/TFHE/Variants/LMKCDEYWindow` (Algorithm 3 with window `w`, keys `ak_{g^u}`, `u ≤ w`), `Schemes/TFHE/Noise/Variants` (§4.2, Table 1: variance per `⊙`, average case for Algorithms 3, 4, 6, 7 under the independence heuristic for `ak`, and for `brk` in Algorithm 4) |
| BIPPS22 | `Common/Probability/Subgaussian` (§2.2 Definition 1, Pythagorean additivity), `Common/Probability/SubgaussianSum` (§2.2, iterated), `Lattice/NTRU/Assumption` (§2.4 Definitions 2, 3), `Schemes/TFHE/Variants/FINAL` (§2.3 decomposition, §4.1–4.3 NGS, Lemma 4, §5 ternary CMux eq. (1), Algorithm 2 lines 2–6); `Schemes/TFHE/Variants/FINALBase` (§3 matrix NTRU sample, NAND, §4.5 NTRU→MNTRU key switch, Lemma 7), `Schemes/TFHE/Variants/FINALCanonical` (§4.4 Lemma 6 modulus switching, Lemma 7 on `T_N[X]`), `Schemes/TFHE/Noise/Variants` (§4.3 Lemmas 4–5, §5: NGS blind rotation, average case) |
| CJP21 | `Schemes/TFHE/RingSecurity` (§3.2 discretized torus), `Schemes/TFHE/Bootstrapping/Programmable` (§4.1–4.2 look-up table test polynomial, Appendix B.1–B.3, Remark 1; see the module remark on the window around `m = 0`) |
| CLOT21 | `Schemes/TFHE/Bootstrapping/GeneralizedPBS` (§3.2, Algorithm 3, PTModSwitch, Theorem 4; §2 footnote 1 and §4.3 redundant LUT; Algorithm 6, Theorem 7; see the module remark on `κ ≤ −2`), `Schemes/TFHE/Bootstrapping/WoP` (§4.1–4.2, Algorithms 4–5, Theorems 5–6; LWE multiplication / Theorem 3 as an interface), `Schemes/TFHE/Bootstrapping/LWEMultTensor` (§3.1, Algorithm 1 with `N = 1`, Theorem 1 worst case), `Schemes/TFHE/Bootstrapping/LWEMultPacked` (§2 PackingKS, Theorem 2; §3.1, Algorithm 1 for general `(k, N)`, Algorithm 2, Theorems 1 and 3 worst case; Algorithm 4 Remark 2 key choice) |
| CKKS17 | `Common/CanonicalEmbedding` (§2.2 canonical embedding norm and its first two properties) |
| GSW13 | `Lattice/Decomp/Vec` (§1.3.3, §2.3 BitDecomp, BitDecomp⁻¹, Flatten, Powersof2 in base `B`), `Schemes/GSW/{Defs, Algorithms, Correctness}` (§3.1 basic scheme and Dec, see the module remark on the wrap-around in Dec; §3.3 MultConst, Add, Mult, NAND, Circuits; §3.4 depth-`L` bound) |
| AP14 | `Schemes/GSW/AP/Defs` (§3.1 gadget `G`, deterministic `G⁻¹`; §3.2 GSW variant; Definitions 3.2–3.3; Claim 3.4; Lemma 3.5 worst case), `Schemes/GSW/Bootstrapping/HEPerm` (§4.1–4.3 cyclic `ℤ_r` embedding, eq. (4.1), Lemma 4.1, Corollary 4.2 worst case), `Schemes/GSW/Bootstrapping/AP14` (§5.1–5.2 BootGen, Bootstrap, eqs. (5.1)–(5.2); Corollary 3.6, Lemma 5.2, Lemma 5.3 as a worst-case bound; CRT taken as a hypothesis, Lemma 2.2 not formalized) |
| HAO15 | `Schemes/GSW/HAO15/Defs` (§3.1 matrix GSW: KeyGen, SecEnc, PubEnc, Dec, ⊕, ⊡; Definition 4; Lemma 3; Lemma 5 worst case), `Schemes/GSW/HAO15/SlotSwitch` (Corollary 2 worst case; §3.2 SwitchKeyGen, SlotSwitch), `Schemes/GSW/Bootstrapping/HAO15` (§4.1 BootKeyGen, Bootstrap, eq. (1); Lemma 7; Lemma 8 as a worst-case bound. The inner product as stated iterates SlotSwitch with the accumulator as a left factor, so its noise is not covered by Corollary 2; we also give the right-nested chain form with additive noise) |
