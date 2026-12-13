/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.Rescale
import FheSchemes.Lattice.ModSwitch.HS20

/-!
# Modulus switching for integer matrices ([GL25, §4.2] via [HS20, §4.1])

[GL25, §4.2] ModSwitch: "For `ct = (b, a)` satisfying `b + a·s = m + t·e (mod q)`, output
`ct' = (b', a') ∈ R'_{q'}` such that `b' + a'·s = m + t·e' (mod q')` … `‖e'‖ ≤ (q'/q)‖e‖ + B_r`",
referring to [HS20] for the procedure. We use the HElib procedure of [HS20, §4.1]
(`Lattice/ModSwitch/HS20`), with `Q` (old modulus), `q` (new modulus) and plaintext modulus
`P = t`, applied to every nested integer coefficient of `b, a ∈ R'` (real and imaginary parts
of the `ℤ[i]` coefficients in the basis `W^ℓ X^j Y^k`).

* `msY`: `x ↦ x'` coefficientwise; `msY_mul`: `Q·x' = q·x + E(x)` with `E(x) = t·H(x)`
  (`msEY_eq`), every coefficient of `E(x)` at most `Q·t/2` (`smallY_msEY`, [HS20, §4.1.2]).
* `phase_msCt` ([HS20, Eq. (26)], exact form): if `b + a s = μ + Q·K` then
  `Q·(b' + a' s − q·K) = q·μ + E(b) + E(a)·s`, so the new pre-decryption is
  `(q/Q)·μ + (E(b) + E(a) s)/Q` with `|coeff E| ≤ Q t/2`.
* `phase_msCt_int` ([GL25, §4.2]): if `μ = m + t·e` and `u·Q = 1 + t·v`, then
  `b' + a' s − q·K = (u q)·m + t·e'` with an explicit `e'`.

*Remark* (plaintext factor). The new plaintext is `[q/Q]_t·m` (`u q ≡ q·Q⁻¹ (mod t)`): this is
[HS20]'s correction factor `κ' = [q/Q mod P]·κ`. [GL25, §4.2] writes `m`; that holds exactly when
`q ≡ Q (mod t)`, and otherwise the factor must be tracked as in [HS20].
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL

open TracePairing Polynomial GaussianInt AdjoinRootCoeff ModSwitch.HS20

/-! ### One Gaussian-integer coefficient -/

/-- **Algorithm** ([HS20, §4.1] on real and imaginary parts). -/
noncomputable def msG (P Q q : ℕ) (a : GaussianInt) : GaussianInt :=
  ⟨hsC P Q q a.re, hsC P Q q a.im⟩

/-- `Q·ê` on real and imaginary parts. -/
noncomputable def msEG (P Q q : ℕ) (a : GaussianInt) : GaussianInt :=
  ⟨hsE P Q q a.re, hsE P Q q a.im⟩

/-- `Q·ê/P`. -/
noncomputable def msHG (P Q q : ℕ) (a : GaussianInt) : GaussianInt :=
  ⟨hsE P Q q a.re / P, hsE P Q q a.im / P⟩

lemma msG_mul (P Q q : ℕ) (a : GaussianInt) :
    (Q : GaussianInt) * msG P Q q a = (q : GaussianInt) * a + msEG P Q q a := by
  apply Zsqrtd.ext <;> simp [msG, msEG, hsC_mul]

lemma msEG_eq {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ) (a : GaussianInt) :
    msEG P Q q a = (P : GaussianInt) * msHG P Q q a := by
  apply Zsqrtd.ext <;> simp [msEG, msHG, Int.mul_ediv_cancel' (hsE_dvd hPQ q _)]

lemma smallG_msEG {P Q : ℕ} [NeZero P] (hQ : 0 < Q) (q : ℕ) (a : GaussianInt) :
    SmallG (Q * P) (msEG P Q q a) := by
  refine ⟨?_, ?_⟩ <;> simp only [msEG] <;> push_cast <;> exact two_mul_abs_hsE_le hQ q _

/-! ### Lifts to `S_p`, `R`, `R'` -/

variable {p : ℕ} [NeZero p] {n : ℕ} [NeZero n]

/-- `msG` on `S_p`. -/
noncomputable def msS (p : ℕ) [NeZero p] (P Q q : ℕ) : BaseRing p → BaseRing p :=
  mapCoeff (baseRing_monic p) (msG P Q q)
/-- `msEG` on `S_p`. -/
noncomputable def msES (p : ℕ) [NeZero p] (P Q q : ℕ) : BaseRing p → BaseRing p :=
  mapCoeff (baseRing_monic p) (msEG P Q q)
/-- `msHG` on `S_p`. -/
noncomputable def msHS (p : ℕ) [NeZero p] (P Q q : ℕ) : BaseRing p → BaseRing p :=
  mapCoeff (baseRing_monic p) (msHG P Q q)

/-- `msG` on `R`. -/
noncomputable def msX (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RX (BaseRing.iS : BaseRing p) n → RX (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msS p P Q q)
/-- `msEG` on `R`. -/
noncomputable def msEX (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RX (BaseRing.iS : BaseRing p) n → RX (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msES p P Q q)
/-- `msHG` on `R`. -/
noncomputable def msHX (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RX (BaseRing.iS : BaseRing p) n → RX (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msHS p P Q q)

/-- **Algorithm** ([HS20, §4.1] coefficientwise on `R'`). -/
noncomputable def msY (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RY (BaseRing.iS : BaseRing p) n → RY (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msX p P Q q)
/-- `Q·ê` on `R'`. -/
noncomputable def msEY (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RY (BaseRing.iS : BaseRing p) n → RY (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msEX p P Q q)
/-- `Q·ê/P` on `R'`. -/
noncomputable def msHY (p : ℕ) [NeZero p] (P Q q : ℕ) :
    RY (BaseRing.iS : BaseRing p) n → RY (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (msHX p P Q q)

lemma msS_mul (P Q q : ℕ) (x : BaseRing p) :
    (Q : BaseRing p) * msS p P Q q x = (q : BaseRing p) * x + msES p P Q q x := by
  have := mapCoeff_linear (baseRing_monic p) baseRing_natDegree_pos (Q : GaussianInt)
    (q : GaussianInt) _ _ (msG_mul P Q q) x
  rwa [map_natCast, map_natCast] at this

lemma msX_mul (P Q q : ℕ) (x : RX (BaseRing.iS : BaseRing p) n) :
    (Q : RX (BaseRing.iS : BaseRing p) n) * msX p P Q q x = (q : RX _ n) * x + msEX p P Q q x := by
  have := mapCoeff_linear (twistPoly_monic _ _ n) (twist_natDegree_pos _) (Q : BaseRing p)
    (q : BaseRing p) _ _ (msS_mul P Q q) x
  rwa [map_natCast, map_natCast] at this

/-- **Lemma** ([HS20, Eq. (24)–(25)] on `R'`). `Q·x' = q·x + E(x)`. -/
theorem msY_mul (P Q q : ℕ) (x : RY (BaseRing.iS : BaseRing p) n) :
    (Q : RY (BaseRing.iS : BaseRing p) n) * msY p P Q q x = (q : RY _ n) * x + msEY p P Q q x := by
  have := mapCoeff_linear (twistPoly_monic _ _ n) (twist_natDegree_pos _)
    (Q : RX (BaseRing.iS : BaseRing p) n) (q : RX _ n) _ _ (msX_mul P Q q) x
  rwa [map_natCast, map_natCast] at this

lemma msES_eq {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ) (x : BaseRing p) :
    msES p P Q q x = (P : BaseRing p) * msHS p P Q q x := by
  have := mapCoeff_mul (baseRing_monic p) (P : GaussianInt) _ _ (msEG_eq hPQ q) x
  rwa [map_natCast] at this

lemma msEX_eq {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ) (x : RX (BaseRing.iS : BaseRing p) n) :
    msEX p P Q q x = (P : RX (BaseRing.iS : BaseRing p) n) * msHX p P Q q x := by
  have := mapCoeff_mul (twistPoly_monic _ _ n) (P : BaseRing p) _ _ (msES_eq hPQ q) x
  rwa [map_natCast] at this

/-- **Lemma** ([HS20, Eq. (25)]). `E(x) = t·H(x)`. -/
theorem msEY_eq {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ) (x : RY (BaseRing.iS : BaseRing p) n) :
    msEY p P Q q x = (P : RY (BaseRing.iS : BaseRing p) n) * msHY p P Q q x := by
  have := mapCoeff_mul (twistPoly_monic _ _ n) (P : RX (BaseRing.iS : BaseRing p) n) _ _
    (msEX_eq hPQ q) x
  rwa [map_natCast] at this

/-- **Lemma** ([HS20, §4.1.2]). Every nested integer coefficient of `E(x)` is at most `Q·t/2`. -/
theorem smallY_msEY {P Q : ℕ} [NeZero P] (hQ : 0 < Q) (q : ℕ)
    (x : RY (BaseRing.iS : BaseRing p) n) : AllCoeffY p (SmallG (Q * P)) (msEY p P Q q x) := by
  intro k hk j hj ℓ hℓ
  rw [msEY, coeff_mapCoeff _ _ _ (by rwa [TwistedRing.natDegree_twistPoly]), msEX,
    coeff_mapCoeff _ _ _ (by rwa [TwistedRing.natDegree_twistPoly]), msES,
    coeff_mapCoeff _ _ _ hℓ]
  exact smallG_msEG hQ q _

/-! ### Ciphertexts -/

/-- **Algorithm** (ModSwitch, [GL25, §4.2] with [HS20, §4.1]). `(b, a) ↦ (b', a')`. -/
noncomputable def msCt (P Q q : ℕ) (ct : Ct (BaseRing.iS : BaseRing p) n) :
    Ct (BaseRing.iS : BaseRing p) n :=
  ⟨msY p P Q q ct.b, msY p P Q q ct.a⟩

/-- **Theorem** ([HS20, Eq. (26)], exact form). If `b + a s = μ + Q·K`, then
`Q·(b' + a' s − q·K) = q·μ + E(b) + E(a)·s`. -/
theorem phase_msCt (P Q q : ℕ) (s : RX (BaseRing.iS : BaseRing p) n)
    (ct : Ct (BaseRing.iS : BaseRing p) n) {μ K : RY (BaseRing.iS : BaseRing p) n}
    (h : phase s ct = μ + (Q : RY _ n) * K) :
    (Q : RY (BaseRing.iS : BaseRing p) n) * (phase s (msCt P Q q ct) - (q : RY _ n) * K)
      = (q : RY _ n) * μ + msEY p P Q q ct.b + msEY p P Q q ct.a * ι s := by
  have hb := msY_mul P Q q ct.b
  have ha := msY_mul P Q q ct.a
  simp only [phase, msCt] at h ⊢
  linear_combination hb + ι s * ha + (q : RY (BaseRing.iS : BaseRing p) n) * h

/-- **Theorem** ([GL25, §4.2] ModSwitch, with [HS20]'s correction factor). If
`b + a s = m + t·e + Q·K` and `u·Q = 1 + t·v` (`Q` invertible mod `t`), then
`b' + a' s − q·K = (u q)·m + t·e'` with
`e' = u·(q e + H(b) + H(a)·s) − v·(b' + a' s − q K)` and `H = E/t`; the plaintext factor is
`u q ≡ q/Q (mod t)`. -/
theorem phase_msCt_int {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ)
    (s : RX (BaseRing.iS : BaseRing p) n) (ct : Ct (BaseRing.iS : BaseRing p) n)
    {m e K : RY (BaseRing.iS : BaseRing p) n}
    (h : phase s ct = m + (P : RY _ n) * e + (Q : RY _ n) * K) {u v : ℤ}
    (huv : u * Q = 1 + P * v) :
    let ph := phase s (msCt P Q q ct) - (q : RY (BaseRing.iS : BaseRing p) n) * K
    ph = ((u * q : ℤ) : RY _ n) * m
      + (P : RY _ n) * ((u : RY _ n) * ((q : RY _ n) * e + msHY p P Q q ct.b
          + msHY p P Q q ct.a * ι s) - (v : RY _ n) * ph) := by
  intro ph
  have h1 := phase_msCt P Q q s ct (μ := m + (P : RY _ n) * e) h
  rw [msEY_eq hPQ, msEY_eq hPQ] at h1
  have huv' : ((u : RY (BaseRing.iS : BaseRing p) n)) * Q = 1 + P * v := by
    exact_mod_cast congrArg (fun z : ℤ => (z : RY (BaseRing.iS : BaseRing p) n)) huv
  push_cast
  linear_combination (u : RY (BaseRing.iS : BaseRing p) n) * h1 - ph * huv'

end FheSchemes.GL
