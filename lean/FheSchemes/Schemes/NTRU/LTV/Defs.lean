/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.DSPR
import FheSchemes.Lattice.Decomp.IntLift
import FheSchemes.Common.Centered

/-!
# LTV12: (multikey) NTRU encryption ([LTV12, §2.7, §3.3])

The modified NTRU scheme of Stehlé–Steinfeld as used by López-Alt, Tromer and Vaikuntanathan
([LTV12, §2.7]), over `R = ℤ[X]/(X^N+1)` and `R_q`, with message space `{0, 1}`:

* `Keygen`: `f', g ← χ`, `f := 2f' + 1` (invertible in `R_q`), `pk = h := [2g f⁻¹]_q`, `sk = f`;
* `Enc(h, m)`: `s, e ← χ`, `c := [h s + 2e + m]_q`;
* `Dec(f, c)`: `μ := [f c]_q`, `m := μ (mod 2)`.

[LTV12, §3.3.1–3.3.2] (`SH.Eval`): ciphertexts under different keys are added and multiplied
in `R_q` (`c_add = [c + c']_q`, `c_mult = [c·c']_q`) and decrypted with the product of the keys
involved; `ek = [h s̃ + 2ẽ + Pow(f)]_q` relinearizes a product, replacing `f_i²` by `f_i` in
the joint key: `c_j = [⟨Bit(c_{j-1}), ek_{i_j}⟩]_q`.

## Modelling choices

* Coins are explicit arguments; key generation takes `f', g` and the invertibility of `f` in
  `R_q` is a hypothesis of the correctness theorems ("If `f` is not invertible in `R_q`,
  resample `f'`").
* Messages are integers `m` (bits for fresh encryptions), so that sums and products of
  plaintexts are `m + m'`, `m·m'` and decryption returns `m mod 2`.
* Decryption reads the constant coefficient of `μ`: the other coefficients of `μ` are even
  ([LTV12, §2.7]: "`[f c]_q (mod 2) = f m (mod 2) = m`").
* The joint key of a multikey ciphertext is any element `F ∈ R` (a product of keys); the
  invariant `IsCt F c m E` says `[F·c]_q = 2e + m` with coefficients at most `E`, which is
  the "multikey error" of [LTV12, proof of Lemma 3.2].
* `Bit` and `Pow` are `Decomp.digits 2 L` and `Decomp.powers 2 L` ([BGV12, §3.2]), with
  `q ≤ 2^L` in place of `L = ⌈log q⌉`.
-/

namespace FheSchemes.NTRU.LTV

open NegacyclicRing NTRU

variable {q N : ℕ} [NeZero N]

/-- **Algorithm** ([LTV12, §2.7] `Enc`). `c = [h s + 2e + m]_q`. -/
noncomputable def enc (h : Rq q N) (m : ℤ) (s e : Rz N) : Rq q N :=
  h * red q s + red q (2 * e) + (m : Rq q N)

/-- **Algorithm** ([LTV12, §2.7] `Dec`, [LTV12, §3.3.2] `SH.Dec` with the joint key
`F = f₁ ⋯ f_N`). `[F c]_q mod 2`, read on the constant coefficient. -/
noncomputable def dec (F : Rz N) (c : Rq q N) : ZMod 2 :=
  ((centered (coeff (red q F * c) 0) : ℤ) : ZMod 2)

/-- **Algorithm** ([LTV12, §3.3.2] `SH.Eval`, addition). `c_add = [c + c']_q`. -/
noncomputable def add (c c' : Rq q N) : Rq q N := c + c'

/-- **Algorithm** ([LTV12, §3.3.2] `SH.Eval`, multiplication before relinearization).
`c_0 = [c·c']_q`. -/
noncomputable def mult (c c' : Rq q N) : Rq q N := c * c'

/-- **Algorithm** ([LTV12, §3.3.2] `SH.Keygen`, evaluation key).
`ek_τ = [h s̃_τ + 2ẽ_τ + 2^τ f]_q`, `τ < L`. -/
noncomputable def evalKey (L : ℕ) (h : Rq q N) (f : Rz N) (s e : Fin L → Rz N) :
    Fin L → Rq q N := fun τ =>
  h * red q (s τ) + red q (2 * e τ) + Decomp.powers 2 L (red q f) τ

/-- **Algorithm** ([LTV12, §3.3.2] `SH.Eval`, one relinearization step).
`c_j = [⟨Bit(c_{j-1}), ek⟩]_q`. -/
noncomputable def relin {L : ℕ} (ek : Fin L → Rq q N) (c : Rq q N) : Rq q N :=
  ∑ τ, Decomp.digits 2 L c τ * ek τ

/-- **Definition** (multikey error, [LTV12, proof of Lemma 3.2]). `c` encrypts `m` under the
joint key `F` with error at most `E`: `[F·c]_q = 2e + m` with `‖2e + m‖_∞ ≤ E`. -/
def IsCt (F : Rz N) (c : Rq q N) (m E : ℤ) : Prop :=
  ∃ e : Rz N, red q F * c = red q (2 * e + (m : Rz N)) ∧ ∀ i, |coeff (2 * e + (m : Rz N)) i| ≤ E

end FheSchemes.NTRU.LTV
