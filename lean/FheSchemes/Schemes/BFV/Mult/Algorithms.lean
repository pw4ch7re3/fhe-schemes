/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Algorithms
import FheSchemes.Common.NegacyclicMap

/-!
# BFV homomorphic multiplication ([KPZ21, §2.2.2, §3.1])

[KPZ21, §2.2.2]: "the product of `ct` and `ct'` cannot be reduced modulo `Q`, therefore it must
be done in `R`, i.e., without any modular reduction", and then "the product must be scaled down
by `t/Q`":

* tensoring: `ct_tensor = (c₀c₀', c₀c₁' + c₁c₀', c₁c₁') ∈ R³`, computed on the centered integer
  lifts of `c₀, c₁, c₀', c₁'`;
* scaling: `ct_scale = [⌊(t/Q)·ct_tensor⌉]_Q ∈ R_Q³`.

[KPZ21, §3.1] keeps this procedure and only changes the encoding; the resulting noise bound is
[KPZ21, Eq. (10)] (`BFV.Mult.Correctness`). Relinearization is `Lattice.KeySwitch.relin`.
-/

namespace FheSchemes.BFV

open NegacyclicRing

variable {Q N : ℕ} [NeZero N]

/-- **Algorithm** (centered integer lift `R_Q → R`, coefficientwise `[·]_Q`). -/
noncomputable def liftZ (x : Rq Q N) : NegacyclicRing ℤ N := ofCoeffs fun i => centered (coeff x i)

/-- **Algorithm** (scaling of one integer, `z ↦ ⌊(t/Q)·z⌉`). -/
def scaleRoundInt (Q t : ℕ) (z : ℤ) : ℤ := round ((t : ℚ) * (z : ℚ) / (Q : ℚ))

/-- **Algorithm** (scaling `x ↦ [⌊(t/Q)·x⌉]_Q`, [KPZ21, §2.2.2]). -/
noncomputable def scaleRound (Q t : ℕ) (x : NegacyclicRing ℤ N) : Rq Q N :=
  ofCoeffs fun i => ((scaleRoundInt Q t (coeff x i) : ℤ) : ZMod Q)

/-- **Algorithm** (tensoring in `R`, [KPZ21, §2.2.2]). -/
noncomputable def tensorZ (ct ct' : Ct Q N) :
    NegacyclicRing ℤ N × NegacyclicRing ℤ N × NegacyclicRing ℤ N :=
  (liftZ ct.c0 * liftZ ct'.c0, liftZ ct.c0 * liftZ ct'.c1 + liftZ ct.c1 * liftZ ct'.c0,
    liftZ ct.c1 * liftZ ct'.c1)

/-- **Algorithm** (BFV multiplication before relinearization, [KPZ21, §2.2.2]). -/
noncomputable def mul (t : ℕ) (ct ct' : Ct Q N) : PubKeyRLWE.Ct2 Q N :=
  ⟨scaleRound Q t (tensorZ ct ct').1, scaleRound Q t (tensorZ ct ct').2.1,
    scaleRound Q t (tensorZ ct ct').2.2⟩

/-- **Algorithm** (decryption of a degree-2 BFV ciphertext). -/
noncomputable def dec2 (t : ℕ) (s : Rq Q N) (ct : PubKeyRLWE.Ct2 Q N) : Rq t N :=
  decodeMSBPoly t (PubKeyRLWE.eval2 s ct)

/-- **Definition** (noise of a degree-2 ciphertext). `ct(s) - ⌊Q·[m]_t/t⌉`. -/
noncomputable def noise2 {t : ℕ} (s : Rq Q N) (m : Rq t N) (ct : PubKeyRLWE.Ct2 Q N) : Rq Q N :=
  PubKeyRLWE.eval2 s ct - encodeRoundPoly Q m

end FheSchemes.BFV
