/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.Defs
import FheSchemes.Lattice.NTRU.DSPR
import FheSchemes.Common.Probability.IidHybrid

/-!
# Security of NTRU-ν-um ([Klu22, §5.1 and Appendix 8, Theorem 2])

[Klu22, Theorem 2]: "NTRU-ν-um is IND-CPA secure assuming the `DSPRA_{R_Q}`, the
`RLWE_{R_Q,X_sk,σ}` and `LWE_{n,σ',X_sk'}` assumptions hold over `R_Q`."

The proof (Appendix 8, Proof 10) argues on "an NTRU sample of zero `c = e₁·g/f + e₂ + r`":
DSPR replaces `g/f` by a uniform `u`, and then `(u, e₁·u + e₂)` is an RLWE sample with secret
`e₁` and error `e₂`.

## What we prove

We work with the encryption of [Klu22, Definition 3], `c = e₁·g·f⁻¹ + e₂ + Δ·m`
(`encPlain`; the rounding term `r` is the rounding inside `Δ·m = encodeMSBPoly t m`).
The scheme is symmetric: nothing about `g/f` is published ([Klu22, §5.1]). The adversary
chooses two lists of `k` messages and sees the `k` encryptions of one of them; it may also
see key material `kv` (below).

1. **One `g`** ([Klu22, §5.1]: "it is sufficient to use just one `g` across all
   ciphertexts"; `expOne`). With key material drawn independently of the keys (`K`),
   `advOne_le`: the advantage is at most two (one-sample) DSPR advantages
   (`NTRU.advantage`, [Klu22, Definition 2] with `m = 1`) plus `2k` one-sample RLWE
   advantages (secret `e₁ ← χ`, error `e₂ ← χ`).
2. **Fresh `g_i` per ciphertext** (the choice of the implementation, "as an additional
   defense"; `expFresh`). The keys `g_i/f` share `f`. [Klu22, Definition 2] samples a fresh
   `f_i` for each `g_i/f_i`, so it does not cover this case; [Klu22, §5.1] itself remarks
   that the concurrent work [13] "must assume a modified decision small polynomial ratio
   assumption" for reused `1/f`. We state that modified assumption (`sharedAdv`: `k` ratios
   `g_i/f` with one `f`) and prove `advFresh_le`: at most two `sharedAdv` plus `2k`
   one-sample RLWE advantages.
3. **Key material** (`expKeys`). The public key material of NTRU-ν-um is `Bk` (NTRU
   encryptions under `f` of the bits of the LWE key `s`, [Klu22, Figure 2]) and `Ksk` (LWE
   encryptions of `f` under `s`, [Klu22, Definition 4]). These form a key cycle, and `Bk`
   uses the key-dependent encryption `Δ·m·f⁻¹` of [Klu22, §3], which DSPR does not cover
   since it needs `f` to simulate. Proof 10 treats `Bk`, `Ksk` and ciphertexts separately
   and does not address the cycle. We make the missing assumption explicit, as for TFHE
   (`TFHE.circAdv`): `circAdv` distinguishes `(key material, g/f)` from
   `(independent key material, g/f)`. Then `advKeys_le`: the advantage is at most two
   `circAdv` plus the bound of item 1. The key material is any distribution `Keys f`
   (it may sample `s` and all noise itself), so this covers the `Bk`, `Ksk` of Figure 2.
   The LWE assumption of Theorem 2 is what one would use to argue `Ksk` alone
   pseudorandom; with the cycle it is subsumed by `circAdv`.

The experiments draw the encryption noise before the adversary's message choice; since the
choice does not see it, this is the same distribution.
-/

namespace FheSchemes.NTRU.NTRUnu

open PMF NegacyclicRing RLWE NTRU

variable {Q N : ℕ} [NeZero Q] [NeZero N] [Fact (1 < Q)] {t k : ℕ}

/-- **Definition.** The noise `(e₁, e₂)`, `e₁, e₂ ← χ`. -/
noncomputable def noiseDist (χ : PMF (Rz N)) : PMF (Rz N × Rz N) :=
  χ.bind fun e₁ => χ.bind fun e₂ => PMF.pure (e₁, e₂)

/-- **Definition** (an NTRU sample of zero, [Klu22, Proof 10]). `c = e₁·h + e₂`. -/
noncomputable def zeroOf (h : Rq Q N) (e : Rz N × Rz N) : Rq Q N :=
  red Q e.1 * h + red Q e.2

/-- **Definition.** The distribution of `e₁·h + e₂`. -/
noncomputable def zeroDist (χ : PMF (Rz N)) (h : Rq Q N) : PMF (Rq Q N) :=
  (noiseDist χ).bind fun e => PMF.pure (zeroOf h e)

/-- **Algorithm** ([Klu22, Definition 3]). `c = e₁·g·f⁻¹ + e₂ + Δ·m`, keys given by their
integer coefficient vectors. -/
noncomputable def encPlain (t : ℕ) (f g : Fin N → ℤ) (e₁ e₂ : Rz N) (m : Fin N → ZMod t) :
    Rq Q N :=
  red Q e₁ * ofIntCoeffs g * Ring.inverse (ofIntCoeffs f) + red Q e₂ + encodeMSBPoly t m

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma encPlain_eq (f g : Fin N → ℤ) (e₁ e₂ : Rz N) (m : Fin N → ZMod t) :
    encPlain (Q := Q) t f g e₁ e₂ m = zeroOf (ntruKey f g) (e₁, e₂) + encodeMSBPoly t m := by
  simp only [encPlain, zeroOf, ntruKey, mul_assoc]

/-- **Definition.** A left-or-right adversary for `k` messages that first sees key material
of type `κ`. -/
structure Adversary (Q N t k : ℕ) (κ σ : Type*) where
  choose : κ → PMF (σ × (Fin k → Fin N → ZMod t) × (Fin k → Fin N → ZMod t))
  guess : σ → (Fin k → Rq Q N) → PMF Bool

variable {κ σ : Type*}

/-- The challenge messages. -/
def pickMsg (b : Bool) (x : σ × (Fin k → Fin N → ZMod t) × (Fin k → Fin N → ZMod t)) :
    Fin k → Fin N → ZMod t :=
  if b then x.2.2 else x.2.1

/-- The adversary's output given key material and `k` samples `c_i` (encryptions of zero). -/
noncomputable def view (A : Adversary Q N t k κ σ) (b : Bool) (kv : κ) (c : Fin k → Rq Q N) :
    PMF Bool :=
  (A.choose kv).bind fun x => A.guess x.1 fun i => c i + encodeMSBPoly t (pickMsg b x i)

/-! ### Shared steps -/

/-- **Definition.** The RLWE secret `e₁ ← χ` in `R_Q`. -/
noncomputable def secretDist (χ : PMF (Rz N)) : PMF (Rq Q N) :=
  χ.bind fun e => PMF.pure (red Q e)

/-- **Definition.** The RLWE error `e₂ ← χ` as a coefficient vector. -/
noncomputable def errDist (χ : PMF (Rz N)) : PMF (Fin N → ℤ) :=
  χ.bind fun e => PMF.pure (coeff e)

omit [Fact (1 < Q)] in
/-- One RLWE sample `(a, a·e₁ + e₂)` is `(h, e₁·h + e₂)` with `h` uniform. -/
lemma rlwe_bind_eq (χ : PMF (Rz N)) (R : Rq Q N × Rq Q N → PMF Bool) :
    (RLWE.realDist (secretDist χ) (errDist χ) 1).bind (fun smp => R (smp 0))
      = (pairDist uniformRq (zeroDist (Q := Q) χ)).bind R := by
  simp only [RLWE.realDist, secretDist, errDist, RLWE.sampleDist, iid, pairDist, zeroDist,
    noiseDist, zeroOf, bind_bind, pure_bind, Fin.cons_zero, red_eq_ofIntCoeffs]
  rw [bind_comm]
  refine congrArg (uniformRq (q := Q) (N := N)).bind (funext fun h => ?_)
  refine congrArg χ.bind (funext fun s => ?_)
  refine congrArg χ.bind (funext fun e => ?_)
  simp [mul_comm]

omit [NeZero N] [Fact (1 < Q)] in
lemma ideal_bind_eq (R : Rq Q N × Rq Q N → PMF Bool) :
    (RLWE.idealDist 1).bind (fun smp => R (smp 0))
      = (pairDist uniformRq fun _ => (uniformRq : PMF (Rq Q N))).bind R := by
  simp [RLWE.idealDist, iid, uniformPair, pairDist, bind_bind, pure_bind]

/-- With uniform `c`, the view does not depend on the challenge bit. -/
lemma view_uniform (A : Adversary Q N t k κ σ) (b : Bool) (kv : κ) :
    (iid uniformRq k).bind (view A b kv)
      = (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1) := by
  unfold view
  rw [bind_comm]
  refine congrArg (A.choose kv).bind (funext fun x => ?_)
  have hu : ∀ (y : Rq Q N) (F : Rq Q N → PMF Bool),
      (uniformRq : PMF (Rq Q N)).bind (fun a => F (a + y)) = uniformRq.bind F :=
    fun y F => bind_uniformRq_add y F
  exact iid_bind_add hu k (fun i => encodeMSBPoly t (pickMsg b x i)) (A.guess x.1)

/-- The final combination: `|a₁ − a₀| ≤ |a₁ − u₁| + |a₀ − u₀| + |u₁ − w| + |u₀ − w|`. -/
lemma abs_sub_le_four (a₀ a₁ u₀ u₁ w : ℝ) :
    |a₁ - a₀| ≤ |a₁ - u₁| + |a₀ - u₀| + |u₁ - w| + |u₀ - w| := by
  calc |a₁ - a₀| = |(a₁ - u₁) - (a₀ - u₀) + ((u₁ - w) - (u₀ - w))| := by ring_nf
    _ ≤ |(a₁ - u₁) - (a₀ - u₀)| + |(u₁ - w) - (u₀ - w)| := abs_add_le _ _
    _ ≤ _ := by
      have := abs_sub (a₁ - u₁) (a₀ - u₀)
      have := abs_sub (u₁ - w) (u₀ - w)
      linarith

/-! ### 1. One `g` -/

variable (Df Dg : PMF (Fin N → ℤ)) (χ : PMF (Rz N)) (K : PMF κ)

/-- **Definition** (the experiment, one `g`). `f ← Df`, `g ← Dg`, key material `kv ← K`
independent of the keys, `k` encryptions ([Klu22, Definition 3]) of `m_b`. -/
noncomputable def expOne (A : Adversary Q N t k κ σ) (b : Bool) : PMF Bool :=
  Df.bind fun f => Dg.bind fun g => K.bind fun kv => (iid (noiseDist χ) k).bind fun es =>
    (A.choose kv).bind fun x =>
      A.guess x.1 fun i => encPlain t f g (es i).1 (es i).2 (pickMsg b x i)

/-- **Definition.** The advantage. -/
noncomputable def advOne (A : Adversary Q N t k κ σ) : ℝ :=
  |probTrue (expOne Df Dg χ K A true) - probTrue (expOne Df Dg χ K A false)|

/-- **Definition** (DSPR reduction). Uses its input as `h = g/f`. -/
noncomputable def dsprRed (A : Adversary Q N t k κ σ) (b : Bool) (h : Rq Q N) : PMF Bool :=
  K.bind fun kv => (iid (zeroDist χ h) k).bind (view A b kv)

/-- **Definition** (RLWE reduction for hybrid step `i`). -/
noncomputable def rlweRed (A : Adversary Q N t k κ σ) (b : Bool) (i : Fin k)
    (smp : Fin 1 → Rq Q N × Rq Q N) : PMF Bool :=
  hybRed (zeroDist χ) uniformRq k (fun _ c => K.bind fun kv => view A b kv c) i (smp 0)

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma iid_zeroDist (h : Rq Q N) (F : (Fin k → Rq Q N) → PMF Bool) :
    (iid (zeroDist χ h) k).bind F
      = (iid (noiseDist χ) k).bind fun es => F fun i => zeroOf h (es i) := by
  rw [zeroDist, ← iid_bind_pure_comp, bind_bind]
  simp only [pure_bind]

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma expOne_eq (A : Adversary Q N t k κ σ) (b : Bool) :
    expOne Df Dg χ K A b = (realDist Df Dg).bind (dsprRed χ K A b) := by
  simp only [expOne, realDist, dsprRed, bind_bind, pure_bind, iid_zeroDist, view, encPlain_eq]

/-- **Theorem** ([Klu22, Theorem 2] for [Klu22, Definition 3] encryptions with one `g`).
The advantage is at most two decisional-NTRU (DSPR) advantages plus `2k` one-sample
decision-RLWE advantages with secret and error from `χ`. -/
theorem advOne_le (A : Adversary Q N t k κ σ) :
    advOne Df Dg χ K A ≤
      NTRU.advantage Df Dg (dsprRed χ K A true) + NTRU.advantage Df Dg (dsprRed χ K A false)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRed χ K A true i)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRed χ K A false i) := by
  have hyb : ∀ b, |probTrue (uniformRq.bind (dsprRed χ K A b))
      - probTrue ((uniformRq : PMF (Rq Q N)).bind fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1))|
        ≤ ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRed χ K A b i) := by
    intro b
    have := abs_probTrue_iid_sub_le uniformRq (zeroDist (Q := Q) χ) uniformRq k
      (fun _ c => K.bind fun kv => view A b kv c)
    have h1 : (uniformRq : PMF (Rq Q N)).bind (dsprRed χ K A b)
        = uniformRq.bind fun h => (iid (zeroDist χ h) k).bind fun c =>
            K.bind fun kv => view A b kv c := by
      refine congrArg _ (funext fun h => ?_)
      exact bind_comm _ _ _
    have h2 : (uniformRq : PMF (Rq Q N)).bind (fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1))
        = (uniformRq : PMF (Rq Q N)).bind fun _ => (iid uniformRq k).bind fun c =>
            K.bind fun kv => view A b kv c := by
      refine congrArg _ (funext fun _ => ?_)
      rw [bind_comm]
      exact congrArg K.bind (funext fun kv => (view_uniform A b kv).symm)
    rw [h1, h2]
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [RLWE.advantage, distAdv, distAdv]
    unfold rlweRed
    rw [rlwe_bind_eq, ideal_bind_eq]
  have h0 := hyb false
  have h1 := hyb true
  unfold advOne NTRU.advantage distAdv
  rw [expOne_eq, expOne_eq]
  linarith [abs_sub_le_four (probTrue ((realDist Df Dg).bind (dsprRed χ K A false)))
    (probTrue ((realDist Df Dg).bind (dsprRed χ K A true)))
    (probTrue (uniformRq.bind (dsprRed χ K A false)))
    (probTrue (uniformRq.bind (dsprRed χ K A true)))
    (probTrue ((uniformRq : PMF (Rq Q N)).bind fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1)))]

/-! ### 2. Fresh `g_i` with one `f` -/

/-- **Definition** (the modified DSPR distribution, [Klu22, §5.1]). `k` ratios `g_i/f` with
one `f ← Df` and independent `g_i ← Dg`. -/
noncomputable def sharedDist (k : ℕ) : PMF (Fin k → Rq Q N) :=
  Df.bind fun f => iid (Dg.bind fun g => PMF.pure (ntruKey f g)) k

/-- **Definition** (the modified DSPR advantage; the assumption is that it is small). -/
noncomputable def sharedAdv (D : (Fin k → Rq Q N) → PMF Bool) : ℝ :=
  distAdv D (sharedDist Df Dg k) (iid uniformRq k)

/-- **Definition** (the experiment, fresh `g_i`). -/
noncomputable def expFresh (A : Adversary Q N t k κ σ) (b : Bool) : PMF Bool :=
  Df.bind fun f => K.bind fun kv => (iid Dg k).bind fun gs => (iid (noiseDist χ) k).bind
    fun es => (A.choose kv).bind fun x =>
      A.guess x.1 fun i => encPlain t f (gs i) (es i).1 (es i).2 (pickMsg b x i)

/-- **Definition.** The advantage. -/
noncomputable def advFresh (A : Adversary Q N t k κ σ) : ℝ :=
  |probTrue (expFresh Df Dg χ K A true) - probTrue (expFresh Df Dg χ K A false)|

/-- **Definition** (modified-DSPR reduction). Uses its input as `(g_i/f)_i`. -/
noncomputable def sharedRed (A : Adversary Q N t k κ σ) (b : Bool) (hs : Fin k → Rq Q N) :
    PMF Bool :=
  K.bind fun kv => (iid (noiseDist χ) k).bind fun es => view A b kv fun i => zeroOf (hs i) (es i)

/-- **Definition.** The distribution of `e₁·u + e₂` for uniform `u`. -/
noncomputable def ctDist : PMF (Rq Q N) :=
  uniformRq.bind fun h => (noiseDist χ).bind fun e => PMF.pure (zeroOf h e)

/-- **Definition** (RLWE reduction for hybrid step `i`; uses only the second component). -/
noncomputable def rlweRedFresh (A : Adversary Q N t k κ σ) (b : Bool) (i : Fin k)
    (smp : Fin 1 → Rq Q N × Rq Q N) : PMF Bool :=
  hybRed (fun _ : Unit => ctDist χ) uniformRq k (fun _ c => K.bind fun kv => view A b kv c) i
    ((), (smp 0).2)

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma expFresh_eq (A : Adversary Q N t k κ σ) (b : Bool) :
    expFresh Df Dg χ K A b = (sharedDist Df Dg k).bind (sharedRed χ K A b) := by
  simp only [expFresh, sharedDist, bind_bind, encPlain_eq]
  unfold sharedRed view
  refine congrArg Df.bind (funext fun f => ?_)
  rw [← iid_bind_pure_comp, bind_bind]
  simp only [pure_bind]
  exact bind_comm _ _ _

omit [NeZero N] [Fact (1 < Q)] in
lemma uniform_sharedRed (A : Adversary Q N t k κ σ) (b : Bool) :
    (iid uniformRq k).bind (sharedRed χ K A b)
      = (PMF.pure ()).bind fun _ => (iid (ctDist (Q := Q) χ) k).bind fun c =>
          K.bind fun kv => view A b kv c := by
  rw [pure_bind, ctDist, iid_bind_zip, bind_bind]
  simp only [bind_bind, pure_bind]
  unfold sharedRed
  have hc : ∀ hs : Fin k → Rq Q N, (K.bind fun kv => (iid (noiseDist χ) k).bind fun es =>
      view A b kv fun i => zeroOf (hs i) (es i))
      = (iid (noiseDist χ) k).bind fun es => K.bind fun kv =>
          view A b kv fun i => zeroOf (hs i) (es i) := fun hs => bind_comm _ _ _
  simp only [hc]

omit [Fact (1 < Q)] in
lemma rlwe_bind_eq_fresh (χ : PMF (Rz N)) (R : Unit × Rq Q N → PMF Bool) :
    (RLWE.realDist (secretDist χ) (errDist χ) 1).bind (fun smp => R ((), (smp 0).2))
      = (pairDist (PMF.pure ()) fun _ => ctDist (Q := Q) χ).bind R := by
  have := rlwe_bind_eq (Q := Q) (N := N) (χ := χ) fun hc => R ((), hc.2)
  rw [this]
  simp [pairDist, ctDist, zeroDist, bind_bind, pure_bind]

omit [NeZero N] [Fact (1 < Q)] in
lemma ideal_bind_eq_fresh (R : Unit × Rq Q N → PMF Bool) :
    (RLWE.idealDist 1).bind (fun smp => R ((), (smp 0).2))
      = (pairDist (PMF.pure ()) fun _ => (uniformRq : PMF (Rq Q N))).bind R := by
  have := ideal_bind_eq (Q := Q) (N := N) fun hc => R ((), hc.2)
  rw [this]
  simp only [pairDist, bind_bind, pure_bind]
  have : ∀ F : Rq Q N → PMF Bool, (uniformRq : PMF (Rq Q N)).bind (fun _ => uniformRq.bind F)
      = uniformRq.bind F := fun F => PMF.bind_const _ _
  exact this _

/-- **Theorem** ([Klu22, Theorem 2] for fresh `g_i`, under the modified DSPR assumption
of [Klu22, §5.1]). -/
theorem advFresh_le (A : Adversary Q N t k κ σ) :
    advFresh Df Dg χ K A ≤
      sharedAdv Df Dg (sharedRed χ K A true) + sharedAdv Df Dg (sharedRed χ K A false)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRedFresh χ K A true i)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRedFresh χ K A false i) := by
  have hyb : ∀ b, |probTrue ((iid uniformRq k).bind (sharedRed χ K A b))
      - probTrue ((PMF.pure ()).bind fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1))|
        ≤ ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRedFresh χ K A b i) := by
    intro b
    have := abs_probTrue_iid_sub_le (PMF.pure ()) (fun _ => ctDist (Q := Q) χ) uniformRq k
      (fun _ c => K.bind fun kv => view A b kv c)
    have h2 : ((PMF.pure ()).bind fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid uniformRq k).bind (A.guess x.1))
        = (PMF.pure ()).bind fun _ => (iid (uniformRq : PMF (Rq Q N)) k).bind fun c =>
            K.bind fun kv => view A b kv c := by
      refine congrArg _ (funext fun _ => ?_)
      rw [bind_comm]
      exact congrArg K.bind (funext fun kv => (view_uniform A b kv).symm)
    rw [uniform_sharedRed, h2]
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [RLWE.advantage, distAdv, distAdv]
    unfold rlweRedFresh
    rw [rlwe_bind_eq_fresh, ideal_bind_eq_fresh]
  have h0 := hyb false
  have h1 := hyb true
  unfold advFresh sharedAdv distAdv
  rw [expFresh_eq, expFresh_eq]
  linarith [abs_sub_le_four (probTrue ((sharedDist Df Dg k).bind (sharedRed χ K A false)))
    (probTrue ((sharedDist Df Dg k).bind (sharedRed χ K A true)))
    (probTrue ((iid uniformRq k).bind (sharedRed χ K A false)))
    (probTrue ((iid uniformRq k).bind (sharedRed χ K A true)))
    (probTrue ((PMF.pure ()).bind fun _ => K.bind fun kv =>
          (A.choose kv).bind fun x => (iid (uniformRq : PMF (Rq Q N)) k).bind (A.guess x.1)))]

/-! ### 3. Key material and the circular-security assumption -/

variable (Keys : (Fin N → ℤ) → PMF κ)

/-- **Definition** (the experiment with key material, one `g`). `Keys f` is the key
material (e.g. `Bk`, `Ksk` of [Klu22, Figure 2], sampling `s` itself). -/
noncomputable def expKeys (A : Adversary Q N t k κ σ) (b : Bool) : PMF Bool :=
  Df.bind fun f => Dg.bind fun g => (Keys f).bind fun kv => (iid (noiseDist χ) k).bind
    fun es => (A.choose kv).bind fun x =>
      A.guess x.1 fun i => encPlain t f g (es i).1 (es i).2 (pickMsg b x i)

/-- **Definition.** The advantage. -/
noncomputable def advKeys (A : Adversary Q N t k κ σ) : ℝ :=
  |probTrue (expKeys Df Dg χ Keys A true) - probTrue (expKeys Df Dg χ Keys A false)|

/-- **Definition.** Real world of the circular-security game: `(Keys f, g/f)`. -/
noncomputable def circReal : PMF (κ × Rq Q N) :=
  Df.bind fun f => Dg.bind fun g => (Keys f).bind fun kv => PMF.pure (kv, ntruKey f g)

/-- **Definition.** Ideal world: key material from `K`, independent of `f, g`. -/
noncomputable def circIdeal : PMF (κ × Rq Q N) :=
  (realDist Df Dg).bind fun h => K.bind fun kv => PMF.pure (kv, h)

/-- **Definition** (circular-security advantage; the assumption is that it is small).
[Klu22] does not state this assumption; Theorem 2 needs it for the key cycle. -/
noncomputable def circAdv (D : κ × Rq Q N → PMF Bool) : ℝ :=
  distAdv D (circReal Df Dg Keys) (circIdeal Df Dg K)

/-- **Definition** (circular-security reduction). -/
noncomputable def circRed (A : Adversary Q N t k κ σ) (b : Bool) (v : κ × Rq Q N) : PMF Bool :=
  (iid (zeroDist χ v.2) k).bind (view A b v.1)

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma expKeys_eq (A : Adversary Q N t k κ σ) (b : Bool) :
    expKeys Df Dg χ Keys A b = (circReal Df Dg Keys).bind (circRed χ A b) := by
  simp only [expKeys, circReal, circRed, bind_bind, pure_bind, iid_zeroDist, view, encPlain_eq]

omit [NeZero Q] [NeZero N] [Fact (1 < Q)] in
lemma circIdeal_bind (A : Adversary Q N t k κ σ) (b : Bool) :
    (circIdeal Df Dg K).bind (circRed χ A b) = expOne Df Dg χ K A b := by
  rw [expOne_eq]
  simp only [circIdeal, circRed, bind_bind, pure_bind]
  rfl

/-- **Theorem** ([Klu22, Theorem 2] with key material, under an explicit circular-security
assumption). -/
theorem advKeys_le (A : Adversary Q N t k κ σ) :
    advKeys Df Dg χ Keys A ≤
      circAdv Df Dg K Keys (circRed χ A true) + circAdv Df Dg K Keys (circRed χ A false)
        + (NTRU.advantage Df Dg (dsprRed χ K A true) + NTRU.advantage Df Dg (dsprRed χ K A false)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRed χ K A true i)
        + ∑ i, RLWE.advantage (secretDist χ) (errDist χ) 1 (rlweRed χ K A false i)) := by
  have h := advOne_le Df Dg χ K A
  unfold advOne at h
  unfold advKeys circAdv distAdv
  rw [expKeys_eq, expKeys_eq, circIdeal_bind, circIdeal_bind]
  have := abs_sub_le_four (probTrue ((circReal Df Dg Keys).bind (circRed χ A false)))
    (probTrue ((circReal Df Dg Keys).bind (circRed χ A true)))
    (probTrue (expOne Df Dg χ K A false)) (probTrue (expOne Df Dg χ K A true))
    (probTrue (expOne Df Dg χ K A false))
  have := abs_sub (probTrue (expOne Df Dg χ K A true)) (probTrue (expOne Df Dg χ K A false))
  simp only [sub_self, abs_zero, add_zero] at *
  linarith

end FheSchemes.NTRU.NTRUnu
