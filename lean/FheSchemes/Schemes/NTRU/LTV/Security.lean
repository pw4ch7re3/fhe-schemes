/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.LTV.Defs
import FheSchemes.Common.Crypto.PKE

/-!
# IND-CPA security of the (modified) NTRU scheme from DSPR and RLWE ([LTV12, §2.7.1])

[LTV12, §2.7.1]: "The security proof uses a hybrid argument, in two steps.
1. The hardness of `DSPR_{φ,q,χ}` allows to change the public key `h = [2g f⁻¹]_q` to a
   uniformly sampled `h`.
2. Once this is done, we can use `RLWE_{φ,q,χ}` to change the challenge ciphertext
   `c* = [h s + 2e + m]_q` to `c* = [u + m]_q`, where `u` is uniformly sampled from `R_q`.
In this final hybrid, the advantage of the adversary is exactly `1/2`."

We prove the concrete form

  `cpaAdv (scheme Df' Dg χ) A ≤ Σ_b adv_DSPR(B₁(A, b)) + Σ_b adv_RLWE(B₂(A, b))`

for explicit reductions. The RLWE instance has secret `s ← χ` and error `2e`, `e ← χ`
(one sample `(h, h s + 2e)`), which is how step 2 uses the assumption.

Only the encryption scheme of [LTV12, §2.7] is covered: the evaluation key of
[LTV12, §3.3.2] contains encryptions of multiples of `f` under `h`, and [LTV12, §3.3.3] adds a
circular-security assumption for it, which is not modelled here.
-/

namespace FheSchemes.NTRU.LTV

open PMF NegacyclicRing RLWE NTRU

variable {q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)]

/-- **Definition** (`Enc` with its sampling, [LTV12, §2.7]). `s, e ← χ`. -/
noncomputable def encDist (χ : PMF (Rz N)) (h : Rq q N) (m : ZMod 2) : PMF (Rq q N) :=
  χ.bind fun s => χ.bind fun e => PMF.pure (enc h (m.val : ℤ) s e)

/-- **Definition** (the scheme of [LTV12, §2.7] with its sampling). `f' ← Df'`
(conditioned on invertibility of `2f' + 1`, as part of `Df'`), `g ← Dg`, `s, e ← χ`. -/
noncomputable def scheme (Df' Dg χ : PMF (Rz N)) : PKE (Rq q N) (Rz N) (ZMod 2) (Rq q N) where
  keyGen := Df'.bind fun f' => Dg.bind fun g => PMF.pure (dsprKey q f' g, oddKey f')
  enc := encDist χ

/-- **Definition.** The RLWE secret distribution `s ← χ`, reduced to `R_q`. -/
noncomputable def secretDist (χ : PMF (Rz N)) : PMF (Rq q N) :=
  χ.bind fun s => PMF.pure (red q s)

/-- **Definition.** The RLWE error distribution `2e`, `e ← χ`, as a coefficient vector. -/
noncomputable def errDist (χ : PMF (Rz N)) : PMF (Fin N → ℤ) :=
  χ.bind fun e => PMF.pure (coeff (2 * e))

variable {σ : Type*}

/-- **Definition** (DSPR reduction). Uses its input as the public key and plays the IND-CPA
game with challenge bit `b`. -/
noncomputable def reduction₁ (χ : PMF (Rz N))
    (A : CPAAdversary (Rq q N) (ZMod 2) (Rq q N) σ) (b : Bool) : Rq q N → PMF Bool := fun h =>
  (A.choose h).bind fun ch => (encDist χ h (if b then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

/-- **Definition** (RLWE reduction). Uses the sample `(a, b)` as public key `a` and challenge
ciphertext `b + m`. -/
noncomputable def reduction₂ (A : CPAAdversary (Rq q N) (ZMod 2) (Rq q N) σ) (b : Bool) :
    (Fin 1 → Rq q N × Rq q N) → PMF Bool := fun smp =>
  (A.choose (smp 0).1).bind fun ch =>
    A.guess ch.2.2 ((smp 0).2 + (((if b then ch.2.1 else ch.1).val : ℤ) : Rq q N))

/-- **Definition** (final game). Uniform public key and uniform ciphertext. -/
noncomputable def idealGame (A : CPAAdversary (Rq q N) (ZMod 2) (Rq q N) σ) : PMF Bool :=
  uniformRq.bind fun h => (A.choose h).bind fun ch =>
    uniformRq.bind fun c => A.guess ch.2.2 c

variable (Df' Dg χ : PMF (Rz N)) (A : CPAAdversary (Rq q N) (ZMod 2) (Rq q N) σ)

omit [NeZero q] [NeZero N] [Fact (1 < q)] in
/-- Step 1: the real game is `B₁` run on a DSPR public key. -/
lemma cpaExp_eq_dspr (b : Bool) :
    cpaExp (scheme Df' Dg χ) A b = (dsprDist Df' Dg).bind (reduction₁ χ A b) := by
  simp [cpaExp, scheme, dsprDist, reduction₁, bind_bind, pure_bind]

omit [Fact (1 < q)] in
/-- Step 2: with a uniform public key, `B₁` is `B₂` run on one real RLWE sample with secret
`s` and error `2e`. -/
lemma hybrid_eq_rlwe (b : Bool) :
    uniformRq.bind (reduction₁ χ A b)
      = (RLWE.realDist (secretDist χ) (errDist χ) 1).bind (reduction₂ A b) := by
  unfold reduction₁ reduction₂
  simp only [encDist, RLWE.realDist, secretDist, errDist, RLWE.sampleDist, iid,
    bind_bind, pure_bind, Fin.cons_zero, enc, red_eq_ofIntCoeffs]
  conv_rhs => rw [bind_comm]
  refine congrArg (uniformRq (q := q) (N := N)).bind (funext fun h => ?_)
  conv_lhs => rw [bind_comm]
  refine congrArg χ.bind (funext fun s => ?_)
  conv_lhs => rw [bind_comm]

/-- Step 3: on a uniform sample, `B₂` plays a game independent of the challenge bit. -/
lemma ideal_eq_idealGame (b : Bool) :
    (idealDist 1).bind (reduction₂ A b) = idealGame A := by
  simp only [idealDist, iid, uniformPair, reduction₂, idealGame, bind_bind, pure_bind,
    Fin.cons_zero]
  refine congrArg uniformRq.bind (funext fun h => ?_)
  rw [bind_comm]
  refine congrArg (A.choose h).bind (funext fun ch => ?_)
  exact bind_uniformRq_add _ (fun c => A.guess ch.2.2 c)

/-- **Theorem** (IND-CPA security, [LTV12, §2.7.1]). The IND-CPA advantage of any adversary
against the modified NTRU scheme is at most the sum of two DSPR advantages and two
decision-RLWE advantages (one sample, secret `s ← χ`, error `2e` with `e ← χ`). -/
theorem cpaAdv_le :
    cpaAdv (scheme Df' Dg χ) A ≤
      dsprAdvantage Df' Dg (reduction₁ χ A false) + dsprAdvantage Df' Dg (reduction₁ χ A true)
        + RLWE.advantage (secretDist χ) (errDist χ) 1 (reduction₂ A false)
        + RLWE.advantage (secretDist χ) (errDist χ) 1 (reduction₂ A true) := by
  unfold cpaAdv dsprAdvantage RLWE.advantage distAdv
  rw [cpaExp_eq_dspr, cpaExp_eq_dspr, hybrid_eq_rlwe, hybrid_eq_rlwe, ideal_eq_idealGame,
    ideal_eq_idealGame]
  set g₀ := probTrue ((dsprDist Df' Dg).bind (reduction₁ χ A false))
  set g₁ := probTrue ((dsprDist Df' Dg).bind (reduction₁ χ A true))
  set h₀ := probTrue ((RLWE.realDist (secretDist χ) (errDist χ) 1).bind (reduction₂ A false))
  set h₁ := probTrue ((RLWE.realDist (secretDist χ) (errDist χ) 1).bind (reduction₂ A true))
  set z := probTrue (idealGame A)
  have := abs_sub_le g₀ h₀ g₁
  have := abs_sub_le h₀ z g₁
  have := abs_sub_le z h₁ g₁
  have := abs_sub_comm z h₁
  have := abs_sub_comm h₁ g₁
  linarith

end FheSchemes.NTRU.LTV
