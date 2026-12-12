/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LPR.Algorithms
import FheSchemes.Lattice.RLWE.Assumption
import FheSchemes.Common.Crypto.PKE

/-!
# IND-CPA security of `LPR.ES` from decision-RLWE

[FV12, §3.2]: "The above scheme can be shown to be semantically secure assuming the hardness
of RLWE given 3 samples [LPR10]." We prove the concrete form:

  `cpaAdv (scheme t χ) A ≤ Σ_{b} adv_RLWE^{(1)}(B₁(A, b)) + Σ_{b} adv_RLWE^{(2)}(B₂(A, b))`

for explicit reductions `B₁`, `B₂`, where the RLWE secret is distributed like the scheme's
secret (`s ← χ`, [FV12, §3.2]).

The proof is the standard hybrid argument:
1. `G_b` (real game) `= B₁(A,b)` run on one RLWE sample `(a, a·s + e)`, because
   `pk = (-(a·s + e), a)`.
2. Replacing the sample by a uniform pair makes `pk` uniform (`hybrid b`).
3. With `pk = (p₀, p₁)` uniform, `(p₀·u + e₁, p₁·u + e₂)` are two RLWE samples with secret `u`,
   so `hybrid b = B₂(A,b)` run on two RLWE samples.
4. Replacing them by uniform `(b₀, b₁)` makes `c₀ = b₀ + Δ·m_b` uniform, independent of `b`.
-/

namespace FheSchemes.LPR

open PMF NegacyclicRing RLWE

variable {q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)] {t : ℕ}

/-- **Definition** (`LPR.ES` with its sampling, [FV12, §3.2]). `s, e, u, e₁, e₂ ← χ`,
`a ← R_q`. -/
noncomputable def scheme (t : ℕ) (χ : PMF (Fin N → ℤ)) :
    PKE (PublicKey q N) (Rq q N) (Fin N → ZMod t) (Ciphertext q N) where
  keyGen := χ.bind fun s => uniformRq.bind fun a => χ.bind fun e =>
    PMF.pure (publicKeyGen (secretKeyGen s) a e, secretKeyGen s)
  enc pk m := χ.bind fun u => χ.bind fun e₁ => χ.bind fun e₂ =>
    PMF.pure (encrypt t pk m u e₁ e₂)

/-- **Definition.** The secret distribution `s ← χ`, as an element of `R_q`. -/
noncomputable def secretDist (χ : PMF (Fin N → ℤ)) : PMF (Rq q N) :=
  χ.bind fun s => PMF.pure (ofIntCoeffs s)

variable {σ : Type*}

/-- **Definition** (first reduction). Turns one RLWE sample `(a, b)` into the public key
`(-b, a)` and plays the IND-CPA game with challenge bit `b`. -/
noncomputable def reduction₁ (χ : PMF (Fin N → ℤ))
    (A : CPAAdversary (PublicKey q N) (Fin N → ZMod t) (Ciphertext q N) σ) (b : Bool) :
    (Fin 1 → Rq q N × Rq q N) → PMF Bool := fun smp =>
  (A.choose (-(smp 0).2, (smp 0).1)).bind fun ch =>
    ((scheme t χ).enc (-(smp 0).2, (smp 0).1) (if b then ch.2.1 else ch.1)).bind
      (A.guess ch.2.2)

/-- **Definition** (second reduction). Uses the first components of two RLWE samples as the
public key and the second components (plus `Δ·m_b`) as the challenge ciphertext. -/
noncomputable def reduction₂
    (A : CPAAdversary (PublicKey q N) (Fin N → ZMod t) (Ciphertext q N) σ) (b : Bool) :
    (Fin 2 → Rq q N × Rq q N) → PMF Bool := fun smp =>
  (A.choose ((smp 0).1, (smp 1).1)).bind fun ch =>
    A.guess ch.2.2 ((smp 0).2 + encodeMSBPoly t (if b then ch.2.1 else ch.1), (smp 1).2)

/-- **Definition** (intermediate game). The IND-CPA game with a uniform public key. -/
noncomputable def hybrid (χ : PMF (Fin N → ℤ))
    (A : CPAAdversary (PublicKey q N) (Fin N → ZMod t) (Ciphertext q N) σ) (b : Bool) :
    PMF Bool :=
  uniformRq.bind fun p₀ => uniformRq.bind fun p₁ =>
    (A.choose (p₀, p₁)).bind fun ch =>
      ((scheme t χ).enc (p₀, p₁) (if b then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

variable (χ : PMF (Fin N → ℤ))
  (A : CPAAdversary (PublicKey q N) (Fin N → ZMod t) (Ciphertext q N) σ)

omit [NeZero N] [Fact (1 < q)] in
/-- Step 1: the real game is `B₁` on a real RLWE sample. -/
lemma cpaExp_eq_real (b : Bool) :
    cpaExp (scheme t χ) A b = (realDist (secretDist χ) χ 1).bind (reduction₁ χ A b) := by
  simp [cpaExp, scheme, realDist, secretDist, sampleDist, iid, reduction₁, publicKeyGen,
    secretKeyGen, bind_bind, pure_bind]

omit [NeZero N] [Fact (1 < q)] in
/-- Step 2: on a uniform sample, `B₁` plays the hybrid game. -/
lemma ideal_eq_hybrid (b : Bool) :
    (idealDist 1).bind (reduction₁ χ A b) = hybrid χ A b := by
  simp only [idealDist, iid, uniformPair, reduction₁, hybrid, bind_bind, pure_bind,
    Fin.cons_zero]
  set G : Rq q N → Rq q N → PMF Bool := fun p₀ p₁ => (A.choose (p₀, p₁)).bind fun ch =>
    ((scheme t χ).enc (p₀, p₁) (if b = true then ch.2.1 else ch.1)).bind (A.guess ch.2.2)
  show (uniformRq.bind fun a => uniformRq.bind fun a₁ => G (-a₁) a)
    = uniformRq.bind fun p₀ => uniformRq.bind fun p₁ => G p₀ p₁
  rw [bind_comm]
  exact bind_uniformRq_neg (fun x => uniformRq.bind fun a => G x a)

omit [NeZero N] [Fact (1 < q)] in
/-- Step 3: the hybrid game is `B₂` on two real RLWE samples with secret `u`. -/
lemma hybrid_eq_real (b : Bool) :
    hybrid χ A b = (realDist (secretDist χ) χ 2).bind (reduction₂ A b) := by
  simp only [hybrid, scheme, realDist, secretDist, sampleDist, iid, reduction₂, encrypt,
    bind_bind, pure_bind, Fin.cons_zero, Fin.cons_one]
  have h₁ : ∀ (p : PublicKey q N) (f : (Fin N → ZMod t) × (Fin N → ZMod t) × σ →
      (Fin N → ℤ) → PMF Bool),
      ((A.choose p).bind fun ch => χ.bind (f ch)) = χ.bind fun u => (A.choose p).bind fun ch => f ch u :=
    fun p f => bind_comm _ _ _
  have h₂ : ∀ f : (Fin N → ℤ) → Rq q N → PMF Bool,
      (χ.bind fun u => uniformRq.bind (f u)) = uniformRq.bind fun a => χ.bind fun u => f u a :=
    fun f => bind_comm _ _ _
  simp_rw [h₁, h₂]

/-- **Definition** (final game). Uniform public key and uniform ciphertext; does not depend
on the challenge bit. -/
noncomputable def idealGame
    (A : CPAAdversary (PublicKey q N) (Fin N → ZMod t) (Ciphertext q N) σ) : PMF Bool :=
  uniformRq.bind fun p₀ => uniformRq.bind fun p₁ => (A.choose (p₀, p₁)).bind fun ch =>
    uniformRq.bind fun c₀ => uniformRq.bind fun c₁ => A.guess ch.2.2 (c₀, c₁)

/-- Step 4: on two uniform samples, `B₂` plays a game independent of the challenge bit. -/
lemma ideal_eq_idealGame (b : Bool) :
    (idealDist 2).bind (reduction₂ A b) = idealGame A := by
  simp only [idealDist, iid, uniformPair, reduction₂, idealGame, bind_bind, pure_bind,
    Fin.cons_zero, Fin.cons_one]
  refine congrArg uniformRq.bind (funext fun p₀ => ?_)
  rw [bind_comm]
  refine congrArg uniformRq.bind (funext fun p₁ => ?_)
  have h₃ : ∀ (p : PublicKey q N) (f : Rq q N → (Fin N → ZMod t) × (Fin N → ZMod t) × σ →
      PMF Bool),
      (uniformRq.bind fun x => (A.choose p).bind (f x))
        = (A.choose p).bind fun ch => uniformRq.bind fun x => f x ch :=
    fun p f => bind_comm _ _ _
  simp_rw [h₃]
  refine congrArg (A.choose (p₀, p₁)).bind (funext fun ch => ?_)
  exact bind_uniformRq_add (encodeMSBPoly t (if b = true then ch.2.1 else ch.1))
    (fun c₀ => uniformRq.bind fun c₁ => A.guess ch.2.2 (c₀, c₁))

/-- **Theorem** (IND-CPA security of `LPR.ES`, [FV12, §3.2]). The IND-CPA advantage of any
adversary is at most the sum of the decision-RLWE advantages of four explicit
distinguishers: two that see one sample (secret `s`) and two that see two samples
(secret `u`). -/
theorem cpaAdv_le :
    cpaAdv (scheme t χ) A ≤
      advantage (secretDist χ) χ 1 (reduction₁ χ A false)
        + advantage (secretDist χ) χ 1 (reduction₁ χ A true)
        + advantage (secretDist χ) χ 2 (reduction₂ A false)
        + advantage (secretDist χ) χ 2 (reduction₂ A true) := by
  unfold cpaAdv advantage distAdv
  rw [cpaExp_eq_real, cpaExp_eq_real, ideal_eq_hybrid, ideal_eq_hybrid, hybrid_eq_real,
    hybrid_eq_real, ideal_eq_idealGame, ideal_eq_idealGame]
  set g₀ := probTrue ((realDist (secretDist χ) χ 1).bind (reduction₁ χ A false))
  set g₁ := probTrue ((realDist (secretDist χ) χ 1).bind (reduction₁ χ A true))
  set h₀ := probTrue ((realDist (secretDist χ) χ 2).bind (reduction₂ A false))
  set h₁ := probTrue ((realDist (secretDist χ) χ 2).bind (reduction₂ A true))
  set z := probTrue (idealGame A)
  have := abs_sub_le g₀ h₀ g₁
  have := abs_sub_le h₀ z g₁
  have := abs_sub_le z h₁ g₁
  have := abs_sub_comm z h₁
  have := abs_sub_comm h₁ g₁
  linarith

end FheSchemes.LPR
