/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.FNTRU.Correctness
import FheSchemes.Schemes.NTRU.LTV.Security
import FheSchemes.Common.Probability.IidHybrid

/-!
# IND-CPA security of F-NTRU ([DS16, §5])

[DS16, §5]: "an attacker has access only to a ciphertext vector which holds NTRU'
ciphertexts built with fresh encryptions of zero. Therefore as long as NTRU' ciphertexts are
secure, our scheme is also secure."

We make this concrete. `Encrypt(μ)` is `Flatten(μ·I_ℓ + BitDecomp(c))` for `ℓ` independent
NTRU' encryptions of zero `c_i = h s_i + 2e_i` under the same `h` (`encDist`). Then

  `cpaAdv ≤ Σ_b adv_DSPR(B₁(A, b)) + Σ_b Σ_{i<ℓ} adv_RLWE(B₂(A, b, i))`

with one RLWE sample per reduction (secret `s ← χ`, error `2e`, as in `LTV.cpaAdv_le`):

1. DSPR replaces `h` by a uniform element (`cpaExp_eq_dspr`);
2. a hybrid over the `ℓ` encryptions of zero (`abs_probTrue_iid_sub_le`) replaces each
   `c_i` by a uniform element, one RLWE sample per step (`pairDist_bind_eq_rlwe`);
3. with uniform `c`, `BitDecomp⁻¹(μ·I + BitDecomp(c)) = c + μ·g` is uniform whatever `μ`
   (`ideal_indep`), so the final game does not depend on the challenge bit.

[DS16, §5] further argues, following Stehlé–Steinfeld, that with a wide key distribution
`h` is statistically close to uniform, so that DSPR is not needed; in our statement this is
the case where the DSPR advantage is bounded by that statistical distance. The regularity
result itself (Stehlé–Steinfeld, EUROCRYPT 2011) is not formalized here.
-/

namespace FheSchemes.NTRU.FNTRU

open PMF NegacyclicRing RLWE NTRU Matrix

variable {q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)] {ℓ : ℕ}

/-- **Definition** ([DS16, §3] `Encrypt`, from the NTRU' encryptions of zero). -/
noncomputable def ofEncs (μ : ZMod 2) (c : Fin ℓ → Rq q N) : Matrix (Fin ℓ) (Fin ℓ) (Rq q N) :=
  flatten ((((μ.val : ℤ)) : Rq q N) • (1 : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) + bitDecompM c)

omit [NeZero q] [Fact (1 < q)] in
lemma enc_eq_ofEncs (h : Rq q N) (μ : ZMod 2) (s e : Fin ℓ → Rz N) :
    enc h (μ.val : ℤ) s e = ofEncs μ (fun i => LTV.enc h 0 (s i) (e i)) := rfl

/-- **Definition** (`Encrypt` with its sampling, [DS16, §3]). `ℓ` independent NTRU'
encryptions of zero, `s_i, e_i ← χ`. -/
noncomputable def encDist (χ : PMF (Rz N)) (h : Rq q N) (μ : ZMod 2) :
    PMF (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) :=
  (iid (LTV.encDist χ h 0) ℓ).bind fun c => PMF.pure (ofEncs μ c)

/-- **Definition** (F-NTRU as a public-key scheme). Key generation is that of NTRU'
([LTV12, §2.7]). -/
noncomputable def scheme (Df' Dg χ : PMF (Rz N)) :
    PKE (Rq q N) (Rz N) (ZMod 2) (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) where
  keyGen := Df'.bind fun f' => Dg.bind fun g => PMF.pure (dsprKey q f' g, oddKey f')
  enc := encDist χ

variable {σ : Type*}

/-- **Definition** (DSPR reduction). -/
noncomputable def reduction₁ (χ : PMF (Rz N))
    (A : CPAAdversary (Rq q N) (ZMod 2) (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) σ) (b : Bool) :
    Rq q N → PMF Bool := fun h =>
  (A.choose h).bind fun ch => (encDist χ h (if b then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

/-- **Definition.** The game after step 1, as a test on `h` and the vector `c`. -/
noncomputable def game (A : CPAAdversary (Rq q N) (ZMod 2) (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) σ)
    (b : Bool) (h : Rq q N) (c : Fin ℓ → Rq q N) : PMF Bool :=
  (A.choose h).bind fun ch => A.guess ch.2.2 (ofEncs (if b then ch.2.1 else ch.1) c)

/-- **Definition** (RLWE reduction for hybrid step `i`). Uses the sample `(a, b)` as
`(h, c_i)`, uniform `c_j` for `j < i` and fresh encryptions of zero for `j > i`. -/
noncomputable def reduction₂ (χ : PMF (Rz N))
    (A : CPAAdversary (Rq q N) (ZMod 2) (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) σ) (b : Bool)
    (i : Fin ℓ) : (Fin 1 → Rq q N × Rq q N) → PMF Bool := fun smp =>
  hybRed (fun h => LTV.encDist χ h 0) uniformRq ℓ (game A b) i (smp 0)

variable (Df' Dg χ : PMF (Rz N))
  (A : CPAAdversary (Rq q N) (ZMod 2) (Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) σ)

omit [NeZero q] [Fact (1 < q)] in
/-- Step 1: the real game is `B₁` run on a DSPR public key. -/
lemma cpaExp_eq_dspr (b : Bool) :
    cpaExp (scheme Df' Dg χ) A b = (dsprDist Df' Dg).bind (reduction₁ χ A b) := by
  simp [cpaExp, scheme, dsprDist, reduction₁, bind_bind, pure_bind]

omit [NeZero q] [Fact (1 < q)] in
lemma reduction₁_eq (b : Bool) (h : Rq q N) :
    reduction₁ χ A b h = (iid (LTV.encDist χ h 0) ℓ).bind (game A b h) := by
  simp only [reduction₁, encDist, bind_bind, pure_bind]
  exact bind_comm _ _ _

omit [Fact (1 < q)] in
/-- One RLWE sample `(a, a s + 2e)` is the pair `(h, Enc_h(0))` with `h` uniform. -/
lemma pairDist_bind_eq_rlwe (R : Rq q N × Rq q N → PMF Bool) :
    (RLWE.realDist (LTV.secretDist χ) (LTV.errDist χ) 1).bind (fun smp => R (smp 0))
      = (pairDist uniformRq fun h => LTV.encDist χ h 0).bind R := by
  simp only [RLWE.realDist, LTV.secretDist, LTV.errDist, RLWE.sampleDist, iid, pairDist,
    LTV.encDist, bind_bind, pure_bind, Fin.cons_zero, LTV.enc, red_eq_ofIntCoeffs]
  rw [bind_comm]
  refine congrArg (uniformRq (q := q) (N := N)).bind (funext fun h => ?_)
  refine congrArg χ.bind (funext fun s => ?_)
  refine congrArg χ.bind (funext fun e => ?_)
  simp

omit [NeZero N] [Fact (1 < q)] in
lemma pairDist_bind_eq_ideal (R : Rq q N × Rq q N → PMF Bool) :
    (RLWE.idealDist 1).bind (fun smp => R (smp 0))
      = (pairDist uniformRq fun _ => (uniformRq : PMF (Rq q N))).bind R := by
  simp [RLWE.idealDist, iid, uniformPair, pairDist, bind_bind, pure_bind]

omit [NeZero q] in
lemma ofEncs_eq (hq : q ≤ 2 ^ ℓ) (μ : ZMod 2) (c : Fin ℓ → Rq q N) :
    ofEncs μ c = bitDecompM (c + (((μ.val : ℤ)) : Rq q N) • gadget q N ℓ) := by
  rw [ofEncs, flatten, bitDecompInv_add, bitDecompInv_bitDecompM hq, bitDecompInv,
    smul_mulVec, one_mulVec, add_comm]

/-- Step 3: with uniform `c`, the game does not depend on the challenge bit. -/
lemma ideal_indep (hq : q ≤ 2 ^ ℓ) (b : Bool) :
    (uniformRq.bind fun h => (iid uniformRq ℓ).bind (game A b h))
      = uniformRq.bind fun h => (A.choose h).bind fun ch =>
          (iid uniformRq ℓ).bind fun c => A.guess ch.2.2 (bitDecompM c) := by
  refine congrArg (uniformRq (q := q) (N := N)).bind (funext fun h => ?_)
  unfold game
  rw [bind_comm]
  refine congrArg (A.choose h).bind (funext fun ch => ?_)
  simp only [ofEncs_eq hq]
  have hu : ∀ (x : Rq q N) (F : Rq q N → PMF Bool),
      (uniformRq : PMF (Rq q N)).bind (fun a => F (a + x)) = uniformRq.bind F :=
    fun x F => bind_uniformRq_add x F
  exact iid_bind_add hu ℓ _ (fun c => A.guess ch.2.2 (bitDecompM c))

/-- **Theorem** (IND-CPA security, [DS16, §5]). The IND-CPA advantage of any adversary
against F-NTRU is at most two DSPR advantages plus `2ℓ` one-sample decision-RLWE advantages
(secret `s ← χ`, error `2e` with `e ← χ`). -/
theorem cpaAdv_le (hq : q ≤ 2 ^ ℓ) :
    cpaAdv (scheme (ℓ := ℓ) Df' Dg χ) A ≤
      dsprAdvantage Df' Dg (reduction₁ χ A false) + dsprAdvantage Df' Dg (reduction₁ χ A true)
        + ∑ i, RLWE.advantage (LTV.secretDist χ) (LTV.errDist χ) 1 (reduction₂ χ A false i)
        + ∑ i, RLWE.advantage (LTV.secretDist χ) (LTV.errDist χ) 1 (reduction₂ χ A true i) := by
  have hyb : ∀ b, |probTrue (uniformRq.bind (reduction₁ χ A b))
      - probTrue (uniformRq.bind fun h => (iid uniformRq ℓ).bind (game A b h))|
        ≤ ∑ i, RLWE.advantage (LTV.secretDist χ) (LTV.errDist χ) 1 (reduction₂ χ A b i) := by
    intro b
    have := abs_probTrue_iid_sub_le uniformRq (fun h => LTV.encDist χ h 0) uniformRq ℓ (game A b)
    have hr : (uniformRq : PMF (Rq q N)).bind (reduction₁ χ A b)
        = uniformRq.bind fun h => (iid (LTV.encDist χ h 0) ℓ).bind (game A b h) :=
      congrArg _ (funext fun h => reduction₁_eq χ A b h)
    rw [hr]
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [RLWE.advantage, distAdv, distAdv]
    unfold reduction₂
    rw [pairDist_bind_eq_rlwe, pairDist_bind_eq_ideal]
  have h0 := hyb false
  have h1 := hyb true
  rw [ideal_indep A hq] at h0 h1
  unfold cpaAdv dsprAdvantage distAdv
  rw [cpaExp_eq_dspr, cpaExp_eq_dspr]
  set g₀ := probTrue ((dsprDist Df' Dg).bind (reduction₁ χ A false))
  set g₁ := probTrue ((dsprDist Df' Dg).bind (reduction₁ χ A true))
  set u₀ := probTrue (uniformRq.bind (reduction₁ χ A false))
  set u₁ := probTrue (uniformRq.bind (reduction₁ χ A true))
  have := abs_sub_le g₀ u₀ g₁
  have := abs_sub_le u₀ u₁ g₁
  have := abs_sub_comm u₁ g₁
  have := abs_sub_le u₀ (probTrue (uniformRq.bind fun h => (A.choose h).bind fun ch =>
    (iid uniformRq ℓ).bind fun c => A.guess ch.2.2 (bitDecompM c))) u₁
  have := abs_sub_comm u₁ (probTrue (uniformRq.bind fun h => (A.choose h).bind fun ch =>
    (iid uniformRq ℓ).bind fun c => A.guess ch.2.2 (bitDecompM c)))
  linarith

end FheSchemes.NTRU.FNTRU
