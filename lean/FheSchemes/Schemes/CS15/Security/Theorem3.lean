/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Security.Hybrid
import FheSchemes.Schemes.CS15.Correctness
import FheSchemes.Lattice.ApproxGCD.Decision
import FheSchemes.Common.Crypto.PKE
import FheSchemes.Common.Probability.Restart

/-!
# CS15 Theorem 3: IND-CPA security of AHE ([CS15, §3.3])

"Theorem 3 (Security). Under the assumptions that `AGCD_{X,⌊D_α⌉}(D*_σ)` is hard and that
`τ ≥ log X + 2λ + 2`, the AHE scheme described above is IND-CPA secure."

The proof in the paper has two steps.

1. "We replace the sampling of the `x_i`'s by `x_i ← U(ℤ ∩ [0, X))`, independently. We still
   sort them so that `x_0` is the largest, and `x_1` is such that `⌊x_1/p⌉` is odd (we resample
   if we cannot find such an `x_1`). The resulting public key distribution is computationally
   indistinguishable from the genuine public key distribution, under the assumption that
   `AGCD_{X,⌊D_α⌉}(D*_σ)` is hard."
2. In that experiment the challenge ciphertext is statistically close to uniform mod `x_0`.

Step 1 is not a reduction to `AGCD_{X,φ}(D)` as defined in [CS15, Definition 1]: the relabeling
that makes `⌊x_1/p⌉` odd uses `p`, which a distinguisher for `AGCD` does not know. We therefore
state step 1 as an assumption on the key distributions themselves (`relAdv`: distinguishing
AHE public keys from relabeled uniform samples) and prove the rest. Step 2 is proved in
`Security/Hybrid` (`abs_sum_gap_le`), with a corrected argument.

The noise distribution `φ` and the key distribution `D` are arbitrary: the proof does not use
that they are (rounded) Gaussians.

* `realCoins`, `hybCoins`: `p ← D` and the samples, from `A^{AGCD}_{X,φ}(p)` resp. uniform.
* `keyDist C h`: AHE.KeyGen with restarts on coins `C`; `ahe C h` the scheme as a `PKE`.
* `theorem_3`: for every IND-CPA adversary `A`,
  `Adv^{IND-CPA}(A) ≤ relAdv(B_0) + relAdv(B_1) + 4·((τ+1)τ/X + ½·√(X/2^τ)) / Pr[KeyGen ok]`,
  where `B_b` runs the IND-CPA experiment with challenge bit `b` on the given key.
-/

namespace FheSchemes.CS15

open PMF ApproxGCD Finset
open scoped Classical

variable {τ : ℕ} [NeZero τ]

instance : Inhabited (PublicKey τ) := ⟨⟨0, 0⟩⟩

/-- KeyGen does not restart on these coins. -/
def KeyOk (c : ℕ × (Fin (τ + 1) → ℤ)) : Prop := (keyGen c.1 c.2).isSome

/-- The key pair read off the coins (meaningful when `KeyOk`). -/
noncomputable def pairOf (c : ℕ × (Fin (τ + 1) → ℤ)) : PublicKey τ × ℕ :=
  ((keyGen c.1 c.2).getD default, c.1)

variable (τ) in
/-- **Definition** (coins of AHE.KeyGen, [CS15, §3.1]): `p ← D`, `x_i ← A^{AGCD}_{X,φ}(p)`. -/
noncomputable def realCoins (D : PMF ℕ) (X : ℕ) (φ : PMF ℤ) : PMF (ℕ × (Fin (τ + 1) → ℤ)) :=
  D.bind fun p => (iid (sampleCS X φ p) (τ + 1)).map fun xs => (p, xs)

variable (τ) in
/-- **Definition** (the hybrid coins, [CS15, proof of Theorem 3]): `p ← D`,
`x_i ← U(ℤ ∩ [0, X))`. -/
noncomputable def hybCoins (D : PMF ℕ) (X : ℕ) [NeZero X] : PMF (ℕ × (Fin (τ + 1) → ℤ)) :=
  D.bind fun p => (uniform (Fin (τ + 1) → Fin X)).map fun us => (p, coinsZ us)

/-- **Algorithm** (AHE.KeyGen with its restarts): the coins conditioned on `KeyOk`. -/
noncomputable def keyDist (C : PMF (ℕ × (Fin (τ + 1) → ℤ)))
    (h : ∃ c ∈ {c | KeyOk c}, c ∈ C.support) : PMF (PublicKey τ × ℕ) :=
  (C.filter {c | KeyOk c} h).map pairOf

/-- **Algorithm** (AHE.Enc with a uniform subset `S`). -/
noncomputable def encDist (pk : PublicKey τ) (m : ZMod 2) : PMF ℤ :=
  (uniform (Finset (Fin τ))).map (enc pk m)

/-- **Definition.** AHE as a public-key encryption scheme. -/
noncomputable def ahe (C : PMF (ℕ × (Fin (τ + 1) → ℤ))) (h : ∃ c ∈ {c | KeyOk c}, c ∈ C.support) :
    PKE (PublicKey τ) ℕ (ZMod 2) ℤ :=
  ⟨keyDist C h, encDist⟩

variable {σ : Type*}

/-- **Definition.** The IND-CPA experiment after key generation, with challenge bit `b`: the
distinguisher `B_b` of step 1. -/
noncomputable def cont (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ) (b : Bool)
    (pk : PublicKey τ) : PMF Bool :=
  (A.choose pk).bind fun ch => (encDist pk (if b then ch.2.1 else ch.1)).bind fun c => A.guess ch.2.2 c

lemma cpaExp_eq (C : PMF (ℕ × (Fin (τ + 1) → ℤ))) (h : ∃ c ∈ {c | KeyOk c}, c ∈ C.support)
    (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ) (b : Bool) :
    cpaExp (ahe C h) A b = ((keyDist C h).map Prod.fst).bind (cont A b) := by
  rw [bind_map]; rfl

/-- **Definition** (the step-1 assumption): the advantage of `B` in distinguishing AHE public
keys from public keys built the same way from uniform samples. -/
noncomputable def relAdv (D : PMF ℕ) (X : ℕ) [NeZero X] (φ : PMF ℤ)
    (hR : ∃ c ∈ {c | KeyOk c}, c ∈ (realCoins τ D X φ).support)
    (hH : ∃ c ∈ {c | KeyOk c}, c ∈ (hybCoins τ D X).support) (B : PublicKey τ → PMF Bool) : ℝ :=
  distAdv B ((keyDist (realCoins τ D X φ) hR).map Prod.fst) ((keyDist (hybCoins τ D X) hH).map Prod.fst)

/-! ### The experiment after key generation, as tests on `(pk, c)` -/

/-- The probability that `A` outputs `true` on `c`, restricted to choices whose challenge
message (for bit `b`) is `m`. -/
noncomputable def dT (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ) (b : Bool) (m : ZMod 2)
    (pk : PublicKey τ) (c : ℤ) : ℝ :=
  (∑' ch, A.choose pk ch * (if (if b then ch.2.1 else ch.1) = m then A.guess ch.2.2 c true else 0)).toReal

/-- The probability that `A` outputs `true` on `c`. -/
noncomputable def dAll (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ) (pk : PublicKey τ) (c : ℤ) : ℝ :=
  (∑' ch, A.choose pk ch * A.guess ch.2.2 c true).toReal

section
variable (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ)

omit [NeZero τ] in
lemma tsum_choose_le (pk : PublicKey τ) (g : (ZMod 2 × ZMod 2 × σ) → ENNReal) (hg : ∀ ch, g ch ≤ 1) :
    ∑' ch, A.choose pk ch * g ch ≤ 1 :=
  calc ∑' ch, A.choose pk ch * g ch ≤ ∑' ch, A.choose pk ch * 1 :=
        tsum_le_tsum fun ch => by gcongr; exact hg ch
    _ = 1 := by simp

omit [NeZero τ] in
lemma dT_nonneg (b m pk c) : 0 ≤ dT A b m pk c := ENNReal.toReal_nonneg

omit [NeZero τ] in
lemma dT_le_one (b m pk c) : dT A b m pk c ≤ 1 := by
  unfold dT
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  refine tsum_choose_le A pk _ fun ch => ?_
  split_ifs
  all_goals first | exact PMF.coe_le_one _ _ | exact zero_le_one

omit [NeZero τ] in
lemma dAll_nonneg (pk c) : 0 ≤ dAll A pk c := ENNReal.toReal_nonneg

omit [NeZero τ] in
lemma dAll_le_one (pk c) : dAll A pk c ≤ 1 := by
  unfold dAll
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact tsum_choose_le A pk _ fun ch => PMF.coe_le_one _ _

omit [NeZero τ] in
lemma dT_add (b : Bool) (pk : PublicKey τ) (c : ℤ) : dT A b 0 pk c + dT A b 1 pk c = dAll A pk c := by
  unfold dT dAll
  have hf : ∀ m : ZMod 2, ∑' ch, A.choose pk ch *
      (if (if b then ch.2.1 else ch.1) = m then A.guess ch.2.2 c true else 0) ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_choose_le A pk _ fun ch => by
      split_ifs
      all_goals first | exact PMF.coe_le_one _ _ | exact zero_le_one)
  rw [← ENNReal.toReal_add (hf 0) (hf 1), ← tsum_add]
  congr 2; funext ch
  rw [← mul_add]; congr 1
  rcases zmod2_cases (if b then ch.2.1 else ch.1) with h | h <;> simp [h]

lemma tsum_encDist_mul (pk : PublicKey τ) (m : ZMod 2) (G : ℤ → ENNReal) :
    ∑' c, encDist pk m c * G c
      = ∑ S : Finset (Fin τ), ((2 : ENNReal) ^ τ)⁻¹ * G (enc pk m S) := by
  unfold encDist
  rw [← bind_pure_comp, tsum_bind_mul]
  simp only [Function.comp, tsum_pure_mul, uniform_apply, tsum_fintype, Fintype.card_finset,
    Fintype.card_fin]
  push_cast; rfl

/-- **The experiment as tests**: `Pr[B_b(pk) = true] = E_S[dT_{b,0}(pk, Enc(0))] +
E_S[dT_{b,1}(pk, Enc(1))]`. -/
theorem probTrue_cont (b : Bool) (pk : PublicKey τ) :
    probTrue (cont A b pk) = encAvg (dT A b 0) 0 pk + encAvg (dT A b 1) 1 pk := by
  set E : ZMod 2 → Finset (Fin τ) → ENNReal := fun m S => ∑' ch, A.choose pk ch *
    (if (if b then ch.2.1 else ch.1) = m then A.guess ch.2.2 (enc pk m S) true else 0) with hE
  have hEle : ∀ m S, E m S ≤ 1 := fun m S => tsum_choose_le A pk _ fun ch => by
    split_ifs
    all_goals first | exact PMF.coe_le_one _ _ | exact zero_le_one
  have hEne : ∀ m S, E m S ≠ ⊤ := fun m S => ne_top_of_le_ne_top ENNReal.one_ne_top (hEle m S)
  have h1 : cont A b pk true = ∑ S : Finset (Fin τ), ((2 : ENNReal) ^ τ)⁻¹ * (E 0 S + E 1 S) := by
    unfold cont
    rw [bind_apply]
    simp_rw [bind_apply, tsum_encDist_mul]
    have : ∀ ch : ZMod 2 × ZMod 2 × σ, A.choose pk ch * ∑ S : Finset (Fin τ), ((2 : ENNReal) ^ τ)⁻¹ *
        A.guess ch.2.2 (enc pk (if b then ch.2.1 else ch.1) S) true
        = ∑ S : Finset (Fin τ), ((2 : ENNReal) ^ τ)⁻¹ *
          (A.choose pk ch * (if (if b then ch.2.1 else ch.1) = 0 then A.guess ch.2.2 (enc pk 0 S) true else 0)
          + A.choose pk ch * (if (if b then ch.2.1 else ch.1) = 1 then A.guess ch.2.2 (enc pk 1 S) true else 0)) := by
      intro ch
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rcases zmod2_cases (if b then ch.2.1 else ch.1) with h | h
      · rw [h]; simp; ring
      · rw [h]; simp; ring
    simp_rw [this]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.tsum_mul_left, tsum_add]
  unfold probTrue
  rw [h1, ENNReal.toReal_sum (fun S _ => ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hEne 0 S, hEne 1 S⟩))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (hEne 0 _) (hEne 1 _), ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  unfold encAvg dT
  rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [inv_mul_eq_div]

end

/-! ### The hybrid experiment -/

section
variable (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ)

/-- `Pr[B_b(pk) = true]` on a key, `0` on a restart. -/
noncomputable def valOf (b : Bool) : Option (PublicKey τ) → ℝ
  | some pk => probTrue (cont A b pk)
  | none => 0

/-- `idealAvg` on a key, `0` on a restart. -/
noncomputable def idl (d : PublicKey τ → ℤ → ℝ) : Option (PublicKey τ) → ℝ
  | some pk => idealAvg d pk
  | none => 0

lemma valOf_eq (b : Bool) (o : Option (PublicKey τ)) :
    valOf A b o = gap (dT A b 0) 0 o + gap (dT A b 1) 1 o + idl (dAll A) o := by
  cases o with
  | none => simp [valOf, gap, idl]
  | some pk =>
    simp only [valOf, gap, idl, probTrue_cont]
    have : idealAvg (dT A b 0) pk + idealAvg (dT A b 1) pk = idealAvg (dAll A) pk := by
      unfold idealAvg; rw [← add_div, ← Finset.sum_add_distrib]
      simp_rw [dT_add]
    linarith

/-- **Step 2 of Theorem 3** for a fixed `p`: in the hybrid world the two challenge bits give
the same sum up to `4·((τ+1)τX^τ + X^{τ+1}·½√(X/2^τ))`. -/
theorem abs_sum_valOf_sub_le (p X : ℕ) :
    |∑ us : Fin (τ + 1) → Fin X, (valOf A false (keyGen p (coinsZ us)) - valOf A true (keyGen p (coinsZ us)))|
      ≤ 4 * ((τ + 1) * τ * (X : ℝ) ^ τ + (X : ℝ) ^ (τ + 1) * (√(X / 2 ^ τ) / 2)) := by
  simp_rw [valOf_eq]
  have e : ∀ us : Fin (τ + 1) → Fin X,
      gap (dT A false 0) 0 (keyGen p (coinsZ us)) + gap (dT A false 1) 1 (keyGen p (coinsZ us))
        + idl (dAll A) (keyGen p (coinsZ us))
      - (gap (dT A true 0) 0 (keyGen p (coinsZ us)) + gap (dT A true 1) 1 (keyGen p (coinsZ us))
        + idl (dAll A) (keyGen p (coinsZ us)))
      = (gap (dT A false 0) 0 (keyGen p (coinsZ us)) + gap (dT A false 1) 1 (keyGen p (coinsZ us)))
        - (gap (dT A true 0) 0 (keyGen p (coinsZ us)) + gap (dT A true 1) 1 (keyGen p (coinsZ us))) := by
    intro us; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hb := fun b m => abs_sum_gap_le (d := dT A b m) (dT_nonneg A b m) (dT_le_one A b m) p X m
  have h1 := hb false 0; have h2 := hb false 1; have h3 := hb true 0; have h4 := hb true 1
  set B := (τ + 1) * τ * (X : ℝ) ^ τ + (X : ℝ) ^ (τ + 1) * (√(X / 2 ^ τ) / 2)
  calc _ ≤ |∑ us : Fin (τ + 1) → Fin X, gap (dT A false 0) 0 (keyGen p (coinsZ us))|
        + |∑ us : Fin (τ + 1) → Fin X, gap (dT A false 1) 1 (keyGen p (coinsZ us))|
        + |∑ us : Fin (τ + 1) → Fin X, gap (dT A true 0) 0 (keyGen p (coinsZ us))|
        + |∑ us : Fin (τ + 1) → Fin X, gap (dT A true 1) 1 (keyGen p (coinsZ us))| := by
        refine (abs_sub _ _).trans ?_
        have := abs_add_le (∑ us : Fin (τ + 1) → Fin X, gap (dT A false 0) 0 (keyGen p (coinsZ us)))
          (∑ us : Fin (τ + 1) → Fin X, gap (dT A false 1) 1 (keyGen p (coinsZ us)))
        have := abs_add_le (∑ us : Fin (τ + 1) → Fin X, gap (dT A true 0) 0 (keyGen p (coinsZ us)))
          (∑ us : Fin (τ + 1) → Fin X, gap (dT A true 1) 1 (keyGen p (coinsZ us)))
        linarith
    _ ≤ 4 * B := by linarith

end

/-! ### Theorem 3 -/

variable (τ) in
/-- `Pr[KeyGen does not restart]` on the hybrid coins. -/
noncomputable def okHyb (D : PMF ℕ) (X : ℕ) [NeZero X] : ℝ :=
  (∑' c, {c | KeyOk c}.indicator (hybCoins τ D X) c).toReal

section
variable (A : CPAAdversary (PublicKey τ) (ZMod 2) ℤ σ)

lemma valOf_nonneg (b : Bool) (o : Option (PublicKey τ)) : 0 ≤ valOf A b o := by
  cases o <;> simp [valOf, probTrue_nonneg]

lemma valOf_le_one (b : Bool) (o : Option (PublicKey τ)) : valOf A b o ≤ 1 := by
  cases o <;> simp [valOf, probTrue_le_one]

lemma indicator_keyOk (b : Bool) (p : ℕ) (xs : Fin (τ + 1) → ℤ) :
    {c : ℕ × (Fin (τ + 1) → ℤ) | KeyOk c}.indicator (fun c => cont A b (pairOf c).1 true) (p, xs)
      = ENNReal.ofReal (valOf A b (keyGen p xs)) := by
  rcases h : keyGen p xs with _ | pk
  · simp [Set.indicator, KeyOk, h, valOf]
  · simp only [Set.indicator, Set.mem_ofPred_eq, KeyOk, h, Option.isSome_some, ite_true, valOf, pairOf,
      Option.getD_some]
    unfold probTrue
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- The numerator of the hybrid experiment. -/
lemma num_hyb (D : PMF ℕ) (X : ℕ) [NeZero X] (b : Bool) :
    ∑' c, {c | KeyOk c}.indicator (hybCoins τ D X) c * cont A b (pairOf c).1 true
      = ∑' p, D p * ENNReal.ofReal
          ((∑ us : Fin (τ + 1) → Fin X, valOf A b (keyGen p (coinsZ us))) / (X : ℝ) ^ (τ + 1)) := by
  unfold hybCoins
  rw [tsum_indicator_bind_mul]
  congr 1; funext p; congr 1
  rw [tsum_indicator_map_mul, tsum_fintype]
  simp only [uniform_apply, Fintype.card_fun, Fintype.card_fin, indicator_keyOk]
  rw [Finset.sum_div]
  have hnn : ∀ us ∈ (Finset.univ : Finset (Fin (τ + 1) → Fin X)),
      0 ≤ valOf A b (keyGen p (coinsZ us)) / (X : ℝ) ^ (τ + 1) :=
    fun us _ => div_nonneg (valOf_nonneg A b _) (by have := NeZero.pos X; positivity)
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun us _ => ?_
  have hXp : (0 : ℝ) < (X : ℝ) ^ (τ + 1) := by have := NeZero.pos X; positivity
  rw [ENNReal.ofReal_div_of_pos hXp, ENNReal.div_eq_inv_mul, ← Nat.cast_pow,
    ENNReal.ofReal_natCast]

/-- **Step 2 of Theorem 3**: in the hybrid experiment the challenge bit is hidden up to
`4·((τ+1)τ/X + ½√(X/2^τ)) / Pr[KeyGen ok]`. -/
theorem hyb_bound (D : PMF ℕ) (X : ℕ) [NeZero X] (hH : ∃ c ∈ {c | KeyOk c}, c ∈ (hybCoins τ D X).support) :
    |probTrue (((keyDist (hybCoins τ D X) hH).map Prod.fst).bind (cont A false))
      - probTrue (((keyDist (hybCoins τ D X) hH).map Prod.fst).bind (cont A true))|
      ≤ 4 * ((τ + 1) * τ / X + √(X / 2 ^ τ) / 2) / okHyb τ D X := by
  unfold keyDist
  rw [map_comp, probTrue_filter_map_bind, probTrue_filter_map_bind]
  simp only [Function.comp]
  rw [num_hyb, num_hyb]
  set δ : ℝ := 4 * ((τ + 1) * τ / X + √(X / 2 ^ τ) / 2) with hδ
  have hX : (0 : ℝ) < X := by exact_mod_cast NeZero.pos X
  have hXp : (0 : ℝ) < (X : ℝ) ^ (τ + 1) := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  set n : Bool → ℕ → ℝ := fun b p =>
    (∑ us : Fin (τ + 1) → Fin X, valOf A b (keyGen p (coinsZ us))) / (X : ℝ) ^ (τ + 1) with hn
  have hn0 : ∀ b p, 0 ≤ n b p := fun b p =>
    div_nonneg (Finset.sum_nonneg fun _ _ => valOf_nonneg A b _) hXp.le
  have hn1 : ∀ b p, n b p ≤ 1 := by
    intro b p
    rw [hn, div_le_one hXp]
    calc ∑ us : Fin (τ + 1) → Fin X, valOf A b (keyGen p (coinsZ us))
        ≤ ∑ _us : Fin (τ + 1) → Fin X, (1 : ℝ) := Finset.sum_le_sum fun _ _ => valOf_le_one A b _
      _ = (X : ℝ) ^ (τ + 1) := by simp
  have hnd : ∀ p, |n false p - n true p| ≤ δ := by
    intro p
    rw [hn]; simp only
    rw [← sub_div, abs_div, abs_of_pos hXp, div_le_iff₀ hXp, ← Finset.sum_sub_distrib]
    refine (abs_sum_valOf_sub_le A p X).trans (le_of_eq ?_)
    rw [hδ]; field_simp; ring
  set N : Bool → ENNReal := fun b => ∑' p, D p * ENNReal.ofReal (n b p) with hN
  have hN1 : ∀ b, N b ≤ 1 := fun b =>
    calc N b ≤ ∑' p, D p * 1 := tsum_le_tsum fun p => by
          gcongr; rw [ENNReal.ofReal_le_one]; exact hn1 b p
      _ = 1 := by simp
  have hNt : ∀ b, N b ≠ ⊤ := fun b => ne_top_of_le_ne_top ENNReal.one_ne_top (hN1 b)
  have hle : ∀ b b', (∀ p, n b p ≤ n b' p + δ) → (N b).toReal ≤ (N b').toReal + δ := by
    intro b b' h
    have : N b ≤ N b' + ENNReal.ofReal δ := by
      calc N b ≤ ∑' p, D p * (ENNReal.ofReal (n b' p) + ENNReal.ofReal δ) :=
            tsum_le_tsum fun p => by
              gcongr
              rw [← ENNReal.ofReal_add (hn0 b' p) hδ0]
              exact ENNReal.ofReal_le_ofReal (h p)
        _ = N b' + ENNReal.ofReal δ := by
          simp_rw [mul_add]; rw [tsum_add, ENNReal.tsum_mul_right]; simp [hN]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hNt b', ENNReal.ofReal_ne_top⟩) this
    rwa [ENNReal.toReal_add (hNt b') ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0] at h2
  have h01 := hle false true fun p => by have := hnd p; rw [abs_le] at this; linarith
  have h10 := hle true false fun p => by have := hnd p; rw [abs_le] at this; linarith
  change |(N false).toReal / _ - (N true).toReal / _| ≤ δ / okHyb τ D X
  rw [← sub_div, abs_div, okHyb, abs_of_nonneg ENNReal.toReal_nonneg]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

/-- **Theorem 3** ([CS15, §3.3]), with step 1 as the assumption `relAdv`: for every IND-CPA
adversary `A` against AHE,
`Adv^{IND-CPA}(A) ≤ relAdv(B_0) + relAdv(B_1) + 4·((τ+1)τ/X + ½√(X/2^τ)) / Pr[KeyGen ok]`,
where `B_b = cont A b` runs the experiment with challenge bit `b` on the given public key. -/
theorem theorem_3 (D : PMF ℕ) (X : ℕ) [NeZero X] (φ : PMF ℤ)
    (hR : ∃ c ∈ {c | KeyOk c}, c ∈ (realCoins τ D X φ).support)
    (hH : ∃ c ∈ {c | KeyOk c}, c ∈ (hybCoins τ D X).support) :
    cpaAdv (ahe (realCoins τ D X φ) hR) A
      ≤ relAdv D X φ hR hH (cont A false) + relAdv D X φ hR hH (cont A true)
        + 4 * ((τ + 1) * τ / X + √(X / 2 ^ τ) / 2) / okHyb τ D X := by
  unfold cpaAdv relAdv distAdv
  rw [cpaExp_eq, cpaExp_eq]
  have := hyb_bound A D X hH
  set R0 := probTrue (((keyDist (realCoins τ D X φ) hR).map Prod.fst).bind (cont A false))
  set R1 := probTrue (((keyDist (realCoins τ D X φ) hR).map Prod.fst).bind (cont A true))
  set H0 := probTrue (((keyDist (hybCoins τ D X) hH).map Prod.fst).bind (cont A false))
  set H1 := probTrue (((keyDist (hybCoins τ D X) hH).map Prod.fst).bind (cont A true))
  calc |R0 - R1| ≤ |R0 - H0| + |H0 - H1| + |H1 - R1| := by
        have := abs_sub_le R0 H0 R1; have := abs_sub_le H0 H1 R1; linarith
    _ ≤ |R0 - H0| + |R1 - H1| + 4 * ((τ + 1) * τ / X + √(X / 2 ^ τ) / 2) / okHyb τ D X := by
        rw [abs_sub_comm H1 R1]; linarith

end

end FheSchemes.CS15
