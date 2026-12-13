/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Algorithms
import FheSchemes.Common.NegacyclicMap

/-!
# BGV modulus switching ([KPZ21, §2.2.1])

For a chain `Q_i ∣ Q_j` with `P = Q_j / Q_i` coprime to `t`, [KPZ21, §2.2.1] switches a
level-`j` ciphertext `ct = (c₀, c₁)` to level `i` by
`δ = (t·[-c₀/t]_{Q_j/Q_i}, t·[-c₁/t]_{Q_j/Q_i})` and `ct' = (Q_i/Q_j)·(c₀ + δ₀, c₁ + δ₁) mod Q_i`.

Here `[-c/t]_P` is `[-c·t⁻¹]_P`, the centered representative of `-c·t⁻¹ ∈ ℤ_P`, so that
`c + δ ≡ 0 (mod P)` and the division by `P = Q_j/Q_i` is exact. We apply it to the centered
integer lift of each coefficient of `c ∈ R_{Q_j}`.

Relation to [BGV12, Definition 6] ("Scale"): `c' = (c + δ)/P` satisfies `|c' - c/P| ≤ t/2`
and `P·c' ≡ c (mod t)`. When `P ≡ 1 (mod t)` (as in [BGV12, Lemma 4], which assumes
`q ≡ p ≡ 1 (mod r)`), `c' ≡ c (mod t)`, so `c'` is an admissible output of
`Scale(c, Q_j, Q_i, t)`. [KPZ21, §2.2.1] (following Gentry–Halevi–Smart) drops the condition
and instead tracks the factor `P⁻¹ mod t` on the plaintext.
-/

namespace FheSchemes.BGV

open NegacyclicRing

variable {N : ℕ} [NeZero N]

/-- **Algorithm** (the correction `δ = t·[-c·t⁻¹]_P` of [KPZ21, §2.2.1], on an integer). -/
noncomputable def msCorr (t P : ℕ) (c : ℤ) : ℤ := t * centered (-(c : ZMod P) * (t : ZMod P)⁻¹)

/-- **Algorithm** (`(c + δ)/P`, exact by `dvd_add_msCorr`). -/
noncomputable def msCoeff (t P : ℕ) (c : ℤ) : ℤ := (c + msCorr t P c) / P

/-- **Algorithm** (modulus switching of one polynomial `R_{Q_j} → R_{Q_i}`). -/
noncomputable def modSwitchPoly {Qj : ℕ} (Qi t P : ℕ) (c : Rq Qj N) : Rq Qi N :=
  ofCoeffs fun k => ((msCoeff t P (centered (coeff c k)) : ℤ) : ZMod Qi)

/-- **Algorithm** (BGV modulus switching, [KPZ21, §2.2.1]). -/
noncomputable def modSwitch {Qj : ℕ} (Qi t P : ℕ) (ct : Ct Qj N) : Ct Qi N :=
  ⟨modSwitchPoly Qi t P ct.c0, modSwitchPoly Qi t P ct.c1⟩

end FheSchemes.BGV
