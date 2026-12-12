/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.LTV.Correctness
import Mathlib.Data.Matrix.Mul

/-!
# F-NTRU: flattened NTRU ([DS16, §3])

Doröz and Sunar apply the flattening of [GSW13] to the NTRU' scheme of [LTV12, §2.7]
(Stehlé–Steinfeld). Over `R_q = ℤ_q[x]/(x^n + 1)` with `ℓ` such that `q ≤ 2^ℓ`:

* `BitDecomp(c) = (c_{ℓ-1}, …, c_0)` with `c = Σ_i 2^i c_i`, the `c_i` binary polynomials,
  and `BitDecomp⁻¹`, `Flatten = BitDecomp ∘ BitDecomp⁻¹`;
* `KeyGen`: the NTRU' key `f = 2f' + 1`, `h = 2g f⁻¹` (`NTRU.oddKey`, `NTRU.dsprKey`);
* `Encrypt`: `c = (Enc_{ℓ-1}(0), …, Enc_0(0))` with `Enc_i(0) = h s_i + 2e_i`,
  `C = Flatten(I_ℓ·μ + BitDecomp(cᵀ))`;
* `Decrypt`: `c₀ = BitDecomp⁻¹(row 0 of C)`, `μ = ⌊c₀ f⌉ mod 2` (NTRU' decryption);
* `Eval`: `Flatten(C + C̃)` (XOR) and `Flatten(C·C̃)` (AND).

[DS16, §3.1]: `BitDecomp⁻¹(C)` is "a vector that contains the encryptions of message bits
scaled by powers of 2", `(c_{ℓ-1} + 2^{ℓ-1}μ, …, c_0 + μ)` with each `c_i` an NTRU' encryption
of zero; `IsCt f C μ E` below says exactly this, with NTRU' noise `[f c_i]_q = 2e_i`,
`‖e_i‖_∞ ≤ E`.

## Modelling choices

* Row `i` of the matrix corresponds to `2^i` (the paper lists vectors from index `ℓ - 1` down
  to `0`; only the labelling differs). `BitDecomp` is `Decomp.digits 2 ℓ` ([BGV12, §3.2]).
* Messages are integers (bits for fresh ciphertexts); XOR and AND give `μ + μ̃` and `μ·μ̃`, and
  decryption returns the message mod 2. The paper also allows polynomial messages in its
  noise analysis ([DS16, §6]); we keep scalar messages, as in its definition of `Encrypt`.
* The radix-`2^ω` and matrix–vector optimizations of [DS16, §4] are not modelled.
-/

namespace FheSchemes.NTRU.FNTRU

open NegacyclicRing NTRU Matrix

variable {q N : ℕ} [NeZero N] {ℓ : ℕ}

/-- **Definition.** The vector `(1, 2, 4, …, 2^{ℓ-1})`, so that `BitDecomp⁻¹(c) = c ·ᵥ g`. -/
noncomputable def gadget (q N ℓ : ℕ) : Fin ℓ → Rq q N := fun j => (2 : Rq q N) ^ (j : ℕ)

/-- **Algorithm** ([DS16, §3] `BitDecomp`, applied to `cᵀ`). Row `i` is the bit decomposition
of `v_i`. -/
noncomputable def bitDecompM (v : Fin ℓ → Rq q N) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  fun i j => Decomp.digits 2 ℓ (v i) j

/-- **Algorithm** ([DS16, §3] `BitDecomp⁻¹`, row-wise). `(Σ_j 2^j C_{ij})_i`. -/
noncomputable def bitDecompInv (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) : Fin ℓ → Rq q N :=
  C *ᵥ gadget q N ℓ

/-- **Algorithm** ([DS16, §3] `Flatten`). `BitDecomp(BitDecomp⁻¹(C))`. -/
noncomputable def flatten (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  bitDecompM (bitDecompInv C)

/-- **Algorithm** ([DS16, §3] `Encrypt`). `C = Flatten(I_ℓ·μ + BitDecomp(cᵀ))` with
`c_i = Enc_i(0) = h s_i + 2e_i`. -/
noncomputable def enc (h : Rq q N) (μ : ℤ) (s e : Fin ℓ → Rz N) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  flatten ((μ : Rq q N) • (1 : Matrix (Fin ℓ) (Fin ℓ) (Rq q N))
    + bitDecompM fun i => LTV.enc h 0 (s i) (e i))

/-- **Algorithm** ([DS16, §3] `Decrypt`). NTRU' decryption of `BitDecomp⁻¹(row 0)`. -/
noncomputable def dec [NeZero ℓ] (f : Rz N) (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) : ZMod 2 :=
  LTV.dec f (bitDecompInv C 0)

/-- **Algorithm** ([DS16, §3] `Eval`, XOR). `Flatten(C + C̃)`. -/
noncomputable def add (C C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  flatten (C + C')

/-- **Algorithm** ([DS16, §3] `Eval`, AND). `Flatten(C·C̃)`. -/
noncomputable def mult (C C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  flatten (C * C')

/-- **Definition** ([DS16, §3.1]). `BitDecomp⁻¹(C)_i = c_i + 2^i μ` with `c_i` an NTRU'
encryption of zero under `f`: `[f·(c_i + 2^i μ)]_q = 2e_i + 2^i μ f`, `‖e_i‖_∞ ≤ E`. -/
def IsCt (f : Rz N) (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) (μ E : ℤ) : Prop :=
  ∃ e : Fin ℓ → Rz N, (∀ i, red q f * bitDecompInv C i
      = red q (2 * e i + ((2 ^ (i : ℕ) * μ : ℤ) : Rz N) * f))
    ∧ ∀ i k, |coeff (e i) k| ≤ E

end FheSchemes.NTRU.FNTRU
