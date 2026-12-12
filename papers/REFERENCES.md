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
| BGV12 | `Common/Centered`, `Common/NegacyclicRing` (§2), `Lattice/LWE/Defs`, `Lattice/LWE/Assumption` (Definition 2), `Lattice/RLWE/Defs`, `Lattice/RLWE/Assumption` (Definition 4), `Lattice/Encoding` (§3.1 `E.Dec`), `Lattice/Decomp` (§3.2 `BitDecomp`, `Powersof2`, Lemma 2), `Lattice/LPR/DecryptionFailure` (Definition 3, B-bounded) |
| FV12 | `Common/Centered`, `Common/Rounding`, `Common/NegacyclicRing`, `Common/NegacyclicMul` (§2.1), `Lattice/Encoding`, `Lattice/LPR/*` (§3.2 `LPR.ES`, Lemma 1, semantic security), `Lattice/RLWE/Assumption` (Definition 1), `Common/InfNorm` (§2.1 `δ_R`), `Schemes/BFV` (§3.2, root of the KPZ21 variant) |
| KPZ21 | `Common/InfNorm` (§2 `δ_R`), `Lattice/Encoding/Rounded` (§3.1), `Lattice/PolyEncoding` (§2.1–2.2, §3.1), `Lattice/PubKeyRLWE` (§2.2), `Schemes/BGV` (§2.2.1, incl. `ModSwitch`, `KeySwitch`), `Common/NegacyclicMap` (§2.2.1), `Schemes/BFV` (§2.2.2, §3.1, `KeySwitch`), `Lattice/KeySwitch` (App. B.1.1, Remark 2.1) |
| DM15, CGGI20 | used by the TFHE/FHEW formalization (`Schemes/TFHE`) |
