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
| KPZ21 | A. Kim, Y. Polyakov, V. Zucca | Revisiting Homomorphic Encryption Schemes for Finite Fields | ASIACRYPT 2021 | IACR ePrint 2021/204 (version of Oct 31, 2022) |

## Where each paper is used

| Key | Lean modules |
|---|---|
| Reg05 | `Lattice/LWE/Defs` (§2 LWE distribution `A_{s,χ}`), `Lattice/LWE/Algorithms` (§5 cryptosystem) |
| LPR10 | `Lattice/RLWE/Defs` (Definition 3.1, original ring-LWE; we use the simplified form) |
| BGV12 | `Common/Centered`, `Common/NegacyclicRing` (§2), `Lattice/LWE/Defs` (Definition 2), `Lattice/RLWE/Defs` (Definition 4), `Lattice/Encoding` (§3.1 `E.Dec`) |
| FV12 | `Common/Centered`, `Common/Rounding`, `Common/NegacyclicRing` (§2.1), `Lattice/Encoding` (§3.2 `LPR.ES`, Lemma 1), `Common/InfNorm` (§2.1 `δ_R`), `Schemes/BFV` (§3.2, root of the KPZ21 variant) |
| KPZ21 | `Common/InfNorm` (§2 `δ_R`), `Lattice/Encoding/Rounded` (§3.1), `Lattice/PolyEncoding` (§2.1–2.2, §3.1), `Lattice/PubKeyRLWE` (§2.2), `Schemes/BGV` (§2.2.1), `Schemes/BFV` (§2.2.2, §3.1) |
| DM15, CGGI20 | used by the TFHE/FHEW formalization (`Schemes/TFHE`) |
