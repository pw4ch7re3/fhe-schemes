/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Regev.Algorithms
import FheSchemes.Lattice.LWE.Assumption
import FheSchemes.Common.Crypto.PKE
import FheSchemes.Common.Probability.LeftoverHash

/-!
# IND-CPA security of Regev's cryptosystem ([Reg05, Lemma 5.4])

[Reg05, Lemma 5.4]: for `m ≥ (1 + ε)(n + 1) log p`, a distinguisher between encryptions of
`0` and `1` gives a distinguisher between `A_{s,χ}` and the uniform distribution. Its proof
uses two facts:

1. if the public key `(a_i, b_i)_{i ≤ m}` is uniform in `(ℤ_p^n × ℤ_p)^m`, then by
   [Reg05, Claim 5.3] (with `G = ℤ_p^n × ℤ_p`) the ciphertext `Σ_{i∈S} (a_i, b_i)` is
   statistically close to uniform, for both bits;
2. the public key is `m` samples of `A_{s,χ}`.

We prove the concrete, game-based form of this argument:

  `cpaAdv (scheme S χ) A ≤ adv_LWE(B(A, 0)) + adv_LWE(B(A, 1)) + √(p^{n+1} / 2^m)`

for an explicit reduction `B` that sees `m` LWE samples. The paper instead fixes the
challenge bit by a shift `(a, b) ↦ (a, ⌊p/2⌋ + b)`, averages over `s` and estimates
acceptance probabilities by sampling; the direct hybrid below needs none of this and keeps
the same two ingredients. The term `√(p^{n+1}/2^m)` is exponentially small exactly under the
paper's condition `m ≥ (1 + ε)(n + 1) log p`.

## Modelling choices

* The private key is drawn from an arbitrary distribution `S` ([Reg05, §5] draws it
  uniformly), the errors from an arbitrary `χ : PMF ℤ` (the paper's `Ψ̄_α`).
* The subset `S ⊆ [m]` is drawn uniformly, as a uniform indicator `b ∈ {0,1}^m`.
-/

namespace FheSchemes.Regev

open PMF LWE Finset LeftoverHash

variable {n m q : ℕ}

/-- **Definition.** The subset `{i | b_i = 1}` selected by an indicator vector. -/
def subsetOf (b : Fin m → Bool) : Finset (Fin m) := univ.filter fun i => b i = true

/-- **Definition.** The public key made of `m` LWE samples. -/
def pkOfSamples (smp : Fin m → Ciphertext n q) : PublicKey n m q :=
  ⟨fun i => (smp i).a, fun i => (smp i).b⟩

/-- The public key of [Reg05, §5] is `m` samples of `A_{s,χ}`. -/
lemma pkOfSamples_sample (s : Secret n q) (a : Fin m → Fin n → ZMod q) (e : Fin m → ℤ) :
    pkOfSamples (fun i => sample s (a i) (e i)) = publicKeyGen s a e := rfl

/-- **Algorithm** (randomized encryption, [Reg05, §5]). `S ⊆ [m]` uniform. -/
noncomputable def encDist (pk : PublicKey n m q) (bit : Bool) : PMF (Ciphertext n q) :=
  (uniform (Fin m → Bool)).bind fun b => PMF.pure (encrypt pk bit (subsetOf b))

variable [NeZero q]

/-- **Definition** (Regev's cryptosystem with its sampling, [Reg05, §5]). -/
noncomputable def scheme (S : PMF (Secret n q)) (χ : PMF ℤ) :
    PKE (PublicKey n m q) (Secret n q) Bool (Ciphertext n q) where
  keyGen := S.bind fun s => (iid (sampleDist χ s) m).bind fun smp =>
    PMF.pure (pkOfSamples smp, s)
  enc := encDist

variable {σ : Type*}

/-- **Definition** (the reduction). Uses `m` samples as the public key and plays the
IND-CPA game with challenge bit `c`. -/
noncomputable def reduction (A : CPAAdversary (PublicKey n m q) Bool (Ciphertext n q) σ)
    (c : Bool) : (Fin m → Ciphertext n q) → PMF Bool := fun smp =>
  (A.choose (pkOfSamples smp)).bind fun ch =>
    (encDist (pkOfSamples smp) (if c then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

variable (S : PMF (Secret n q)) (χ : PMF ℤ)
  (A : CPAAdversary (PublicKey n m q) Bool (Ciphertext n q) σ)

/-- Step 1: the real game is the reduction run on `m` real LWE samples. -/
lemma cpaExp_eq_real (c : Bool) :
    cpaExp (scheme (m := m) S χ) A c = (realDist S χ m).bind (reduction A c) := by
  simp [cpaExp, scheme, realDist, bind_bind, pure_bind]
  rfl

/-! ### The ideal world: a uniform public key -/

/-- The group `G = ℤ_p^n × ℤ_p` of [Reg05, Lemma 5.4, proof]. -/
abbrev Grp (n q : ℕ) := (Fin n → ZMod q) × ZMod q

/-- A group element as an LWE ciphertext. -/
def toCt (x : Grp n q) : Ciphertext n q := ⟨x.1, x.2⟩

omit [NeZero q] in
lemma pkOfSamples_toCt (g : Fin m → Grp n q) :
    pkOfSamples (fun i => toCt (g i)) = ⟨fun i => (g i).1, fun i => (g i).2⟩ := rfl

/-- A uniform LWE sample is a uniform element of `G`. -/
lemma isUniformVia_uniformSample :
    IsUniformVia (uniformSample (n := n) (q := q)) toCt := by
  intro F
  simp only [uniformSample, bind_bind, pure_bind]
  rw [probTrue_bind_uniform]
  simp_rw [probTrue_bind_uniform]
  rw [← Finset.sum_div, div_div, Fintype.card_prod, Fintype.sum_prod_type]
  push_cast
  rw [mul_comm]
  rfl

/-- The shift `(0, bit·⌊p/2⌋)` of an encryption. -/
def shift (bit : Bool) : Grp n q := (0, if bit then ((q / 2 : ℕ) : ZMod q) else 0)

omit [NeZero q] in
/-- An encryption is `Σ_{i∈S} (a_i, b_i) + shift bit`. -/
lemma encrypt_eq (g : Fin m → Grp n q) (bit : Bool) (b : Fin m → Bool) :
    encrypt ⟨fun i => (g i).1, fun i => (g i).2⟩ bit (subsetOf b)
      = toCt (subsetSum g b + shift bit) := by
  simp only [encrypt, subsetOf, toCt, shift, subsetSum, Prod.fst_add, Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum, add_zero, sum_filter]
  congr 1
  · refine sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
  · rw [add_comm]; congr 1; refine sum_congr rfl fun i _ => ?_; split_ifs <;> rfl

/-- **Definition.** The test `d_c(g, h)`: the adversary, given the public key `g`, is
challenged with `h + shift(m_c)`. -/
noncomputable def test (c : Bool) (g : Fin m → Grp n q) (h : Grp n q) : ℝ :=
  probTrue ((A.choose ⟨fun i => (g i).1, fun i => (g i).2⟩).bind fun ch =>
    A.guess ch.2.2 (toCt (h + shift (if c then ch.2.1 else ch.1))))

/-- Step 2: on uniform samples, the reduction's acceptance probability is the average of
`d_c(g, Σ_{i∈S} g_i)` over uniform `g` and `S`. -/
lemma probTrue_ideal (c : Bool) :
    probTrue ((idealDist m).bind (reduction A c))
      = (∑ g : Fin m → Grp n q, ∑ b : Fin m → Bool, test A c g (subsetSum g b))
          / ((Fintype.card (Grp n q) : ℝ) ^ m * 2 ^ m) := by
  rw [idealDist, isUniformVia_iid isUniformVia_uniformSample m]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hg : ∀ g : Fin m → Grp n q, probTrue (reduction A c fun i => toCt (g i))
      = (∑ b : Fin m → Bool, test A c g (subsetSum g b)) / 2 ^ m := by
    intro g
    simp only [reduction, encDist, bind_bind, pure_bind, pkOfSamples_toCt]
    rw [bind_comm, probTrue_bind_uniform]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    simp only [test, encrypt_eq]
  rw [sum_congr rfl fun g _ => hg g, ← sum_div, div_div, mul_comm]

/-- Step 3: averaged over a uniform `h ∈ G`, the test does not depend on the challenge
bit (a uniform `h` absorbs the shift). -/
lemma sum_test (c : Bool) (g : Fin m → Grp n q) :
    ∑ h, test A c g h = Fintype.card (Grp n q) *
      probTrue ((A.choose ⟨fun i => (g i).1, fun i => (g i).2⟩).bind fun ch =>
        (uniform (Grp n q)).bind fun h => A.guess ch.2.2 (toCt h)) := by
  have hK : (0 : ℝ) < Fintype.card (Grp n q) := Nat.cast_pos.mpr Fintype.card_pos
  set pk : PublicKey n m q := ⟨fun i => (g i).1, fun i => (g i).2⟩
  have := probTrue_bind_uniform (α := Grp n q) fun h =>
    (A.choose pk).bind fun ch =>
      A.guess ch.2.2 (toCt (h + shift (if c then ch.2.1 else ch.1)))
  rw [bind_comm] at this
  have e : ((A.choose pk).bind fun ch => (uniform (Grp n q)).bind fun h =>
        A.guess ch.2.2 (toCt (h + shift (if c then ch.2.1 else ch.1))))
      = (A.choose pk).bind fun ch => (uniform (Grp n q)).bind fun h => A.guess ch.2.2 (toCt h) :=
    congrArg _ (funext fun ch => bind_uniform_add (shift _) (fun h => A.guess ch.2.2 (toCt h)))
  rw [e] at this
  simp only [test]
  rw [this]
  field_simp
  rfl

omit [NeZero q] in
lemma test_nonneg (c : Bool) (g : Fin m → Grp n q) (h : Grp n q) : 0 ≤ test A c g h :=
  probTrue_nonneg _

omit [NeZero q] in
lemma test_le_one (c : Bool) (g : Fin m → Grp n q) (h : Grp n q) : test A c g h ≤ 1 :=
  probTrue_le_one _

omit [NeZero q] in
lemma card_grp [NeZero q] : Fintype.card (Grp n q) = q ^ (n + 1) := by
  simp [Fintype.card_prod, ZMod.card, pow_succ]

/-- **Theorem** (IND-CPA security of Regev's cryptosystem, [Reg05, Lemma 5.4], concrete
form). The IND-CPA advantage of any adversary is at most the decision-LWE advantages of two
explicit `m`-sample distinguishers plus the statistical term `√(p^{n+1}/2^m)` from
[Reg05, Claim 5.3]. -/
theorem cpaAdv_le :
    cpaAdv (scheme (m := m) S χ) A ≤
      advantage S χ m (reduction A false) + advantage S χ m (reduction A true)
        + √((q : ℝ) ^ (n + 1) / 2 ^ m) := by
  set K : ℝ := (Fintype.card (Grp n q) : ℝ) with hK
  set Z : ℝ := (∑ g : Fin m → Grp n q, ∑ h, test A false g h) / (K ^ m * K) with hZdef
  have hZ : (∑ g : Fin m → Grp n q, ∑ h, test A true g h) / (K ^ m * K) = Z := by
    rw [hZdef, sum_congr rfl fun g _ => sum_test A true g,
      sum_congr rfl fun g _ => sum_test A false g]
  have hlhl : ∀ c, |probTrue ((idealDist m).bind (reduction A c)) - Z|
      ≤ √(K / 2 ^ m) / 2 := by
    intro c
    rw [probTrue_ideal]
    have := abs_avg_sub_le (test A c) (test_nonneg A c) (test_le_one A c)
    cases c
    · exact this
    · rw [← hZ]; exact this
  have hKq : K = (q : ℝ) ^ (n + 1) := by rw [hK, card_grp]; push_cast; rfl
  unfold cpaAdv advantage distAdv
  rw [cpaExp_eq_real, cpaExp_eq_real]
  have h0 := hlhl false
  have h1 := hlhl true
  rw [hKq] at h0 h1
  set r₀ := probTrue ((realDist S χ m).bind (reduction A false))
  set r₁ := probTrue ((realDist S χ m).bind (reduction A true))
  set i₀ := probTrue ((idealDist m).bind (reduction A false))
  set i₁ := probTrue ((idealDist m).bind (reduction A true))
  have := abs_sub_le r₀ i₀ r₁
  have := abs_sub_le i₀ Z r₁
  have := abs_sub_le Z i₁ r₁
  have := abs_sub_comm Z i₁
  have := abs_sub_comm i₁ r₁
  linarith

end FheSchemes.Regev
