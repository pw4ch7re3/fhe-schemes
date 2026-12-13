/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.YASHE.Correctness

/-!
# NTRU-ν-um: NTRU ciphertexts and gadget products ([Klu22, §3])

Kluczniak's NTRU-ν-um ([Klu22]) bootstraps NTRU ciphertexts with an FHEW/TFHE-style blind
rotation over a small modulus. Its basic objects over `R_Q = ℤ_Q[X]/(X^N + 1)`:

* [Klu22, Definition 3] `NTRU_σ(f, M) = e₁·g/f + e₂ + r + M`, decrypted by `f·c`. The scheme
  is used key-dependently: one encrypts `(Q/t)·m·f⁻¹`, so that `f·c = (Q/t)·m + e`.
* [Klu22, Definition 5] gadget ciphertexts `G-NTRU(f, m_G) = [NTRU(f, m_G·L^{k-1})]_k` and
  `GMul(c_G, c) = ⟨c_G, G⁻¹(c, L)⟩`.

## Modelling choices

* `IsNtru f c W E` says `f·c = W + e` in `R_Q` with `‖e‖_∞ ≤ E`, where `W = f·M` is the key
  times the message. For key-dependent messages `M = Δ·m·f⁻¹` this is `W = Δ·m`
  (`RLWE.encodeMSBPoly`, `Δ = ⌊Q/t⌋`); for the gadget ciphertexts of `m_G` it is
  `W = f·m_G·L^k`. The paper tracks the Gaussian part and the rounding part `r` of the noise
  separately (variance and `U(c)`); we bound their sum `e = e₁g + f(e₂ + r)` in `ℓ∞`.
* `G⁻¹(·, L)` uses the unsigned digits of `Decomp.digits` (in `[0, L)`) instead of the paper's
  digits in `[-L/2, L/2)`; for `L = 2` the latter cannot represent positive residues by a
  greedy decomposition without a final carry, while unsigned digits recompose exactly
  whenever `Q ≤ L^ℓ`. Only the digit bound (`L - 1` instead of `L/2`) changes.
* The paper's `⌊Q/t·m⌉` is `Δ·[m]_t` with `Δ = ⌊Q/t⌋` (the scaling of `RLWE.encodeMSBPoly`).
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE

variable {Q N : ℕ} [NeZero N]

/-- **Definition.** The monomial `X^k ∈ ℤ[X]/(X^N+1)`. -/
noncomputable def mono (N k : ℕ) : Rz N := AdjoinRoot.root (negacyclicPoly ℤ N) ^ k

/-- **Definition** ([Klu22, Definition 3], noise of `c = NTRU(f, M)`). `f·c = W + e` in `R_Q`
with `W = f·M` and `‖e‖_∞ ≤ E`. -/
def IsNtru (f : Rz N) (c W : Rq Q N) (E : ℤ) : Prop :=
  ∃ e : Rz N, red Q f * c = W + red Q e ∧ ∀ i, |coeff e i| ≤ E

/-- **Algorithm** ([Klu22, Definition 3], key-dependent version, §3: "we encrypt
`(Q/t)·m·f⁻¹`"). `c = e₁·g·f⁻¹ + e₂ + Δ·m·f⁻¹`. -/
noncomputable def enc (t : ℕ) (f g e₁ e₂ : Rz N) (m : Fin N → ZMod t) : Rq Q N :=
  (red Q (e₁ * g) + encodeMSBPoly t m) * Ring.inverse (red Q f) + red Q e₂

/-- **Algorithm** ([Klu22, Definition 3] decryption). `m = ⌊(t/Q)·[f·c]_Q⌉`, coefficient-wise. -/
noncomputable def dec (t : ℕ) (f : Rz N) (c : Rq Q N) : Fin N → ZMod t :=
  YASHE.dec t f c

/-- **Algorithm** ([Klu22, Definition 5] `GMul`). `⟨c_G, G⁻¹(c, L)⟩ = Σ_k G⁻¹(c)_k · c_G[k]`. -/
noncomputable def gmul (L : ℕ) {ℓ : ℕ} (cG : Fin ℓ → Rq Q N) (c : Rq Q N) : Rq Q N :=
  ∑ k, Decomp.digits L ℓ c k * cG k

/-- **Definition** ([Klu22, Definition 5], gadget ciphertexts). `c_G[k]` encrypts `V·L^k` for
`k < ℓ` (with `V = f·m_G` for `G-NTRU(f, m_G)`), each with noise at most `E`. -/
def IsGadget (L : ℕ) {ℓ : ℕ} (f : Rz N) (cG : Fin ℓ → Rq Q N) (V : Rq Q N) (E : ℤ) : Prop :=
  ∀ k, IsNtru f (cG k) (V * (L : Rq Q N) ^ (k : ℕ)) E

/-- **Algorithm** ([Klu22, Lemma 6] `ModSwitch`). `⌊(q/Q)·c⌉`, coefficient-wise on the
centered representative. -/
noncomputable def modSwitch (Q q : ℕ) (c : Rq Q N) : Rq q N :=
  ofCoeffs fun i => ((round ((q : ℚ) * (centered (coeff c i) : ℚ) / Q) : ℤ) : ZMod q)

end FheSchemes.NTRU.NTRUnu
