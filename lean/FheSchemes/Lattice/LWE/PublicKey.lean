/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Regev.Security
import FheSchemes.Lattice.LWE.Correctness

/-!
# Public-key LWE encryption of [BGV12, §3.1] (`E.PublicKeyGen`, `E.Enc`), case `R = ℤ`

[BGV12, §3.1]: "`E.PublicKeyGen(params, sk)`: … Generate matrix `A' ← R_q^{N×n}` uniformly and a
vector `e ← χ^N` and set `b ← A's' + 2e`. Set `A` to be the `(n + 1)`-column matrix consisting of
`b` followed by the `n` columns of `−A'`. (Observe: `A·s = 2e`.)" and "`E.Enc(params, pk, m)`: To
encrypt a message `m ∈ R_2`, set `m ← (m, 0, …, 0) ∈ R_q^{n+1}`, sample `r ← R_2^N` and output the
ciphertext `c ← m + Aᵀr`." "Correctness is easy to see, and it is straightforward to base
security on … the GLWE assumption".

We take the LWE case `R = ℤ` (`d = 1`) with plaintext modulus `t` (`t = 2` in the paper). In the
repository's convention a ciphertext is `(a, b)` with phase `b − ⟨a, s⟩`; `c = m + Aᵀr` is
`(a, b) = (Σ_i r_i a_i, m + Σ_i r_i b_i)` with `r ∈ {0,1}^N`.

* `publicKeyGen`, `enc` : the algorithms;
* `phase_enc` : `⟨c, s⟩ = m + t·⟨r, e⟩` ("correctness is easy to see");
* `dec_enc` : `E.Dec` recovers `m` when `2(t·N·B + t − 1) < q` and `|e_i| ≤ B`;
* `cpaAdv_le` : IND-CPA security from decision-LWE with error distribution `t·χ` (the
  distribution of the public key's errors `t·e`) plus the leftover-hash term
  `√(q^{n+1}/2^N)` ([Reg05, Claim 5.3]); the argument is that of `Regev.cpaAdv_le` with the
  message shift `(0, m)` in place of `(0, bit·⌊q/2⌋)`.
-/

namespace FheSchemes.LWE.PubKey

open PMF LWE Finset LeftoverHash Regev

variable {n m q t : ℕ}

/-- **Algorithm** (`E.PublicKeyGen`, [BGV12, §3.1], `R = ℤ`). `b_i = ⟨a_i, s⟩ + t·e_i`. -/
def publicKeyGen (t : ℕ) (s : Secret n q) (a : Fin m → Fin n → ZMod q) (e : Fin m → ℤ) :
    PublicKey n m q :=
  Regev.publicKeyGen s a fun i => t * e i

/-- **Algorithm** (`E.Enc`, [BGV12, §3.1], `R = ℤ`). `c = (Σ r_i a_i, m + Σ r_i b_i)`. -/
def enc (t : ℕ) (pk : PublicKey n m q) (msg : ZMod t) (r : Fin m → Bool) : Ciphertext n q :=
  ⟨∑ i, if r i then pk.a i else 0, (msg.val : ZMod q) + ∑ i, if r i then pk.b i else 0⟩

/-- **Theorem** ([BGV12, §3.1], "correctness is easy to see"). `⟨c, s⟩ = m + t·⟨r, e⟩`. -/
theorem phase_enc (s : Secret n q) (a : Fin m → Fin n → ZMod q) (e : Fin m → ℤ) (msg : ZMod t)
    (r : Fin m → Bool) :
    phase s (enc t (publicKeyGen t s a e) msg r)
      = (((t : ℤ) * ∑ i, (if r i then e i else 0) + msg.val : ℤ) : ZMod q) := by
  have h1 : ∀ i, (if r i then (a i ⬝ᵥ s + (((t : ℤ) * e i : ℤ) : ZMod q)) else 0)
      - (if r i then a i else 0) ⬝ᵥ s
      = (t : ZMod q) * (if r i then (e i : ZMod q) else 0) := by
    intro i; split_ifs <;> simp
  have h2 : phase s (enc t (publicKeyGen t s a e) msg r)
      = (msg.val : ZMod q) + ∑ i, ((if r i then (a i ⬝ᵥ s + (((t : ℤ) * e i : ℤ) : ZMod q))
          else 0) - (if r i then a i else 0) ⬝ᵥ s) := by
    unfold phase enc publicKeyGen Regev.publicKeyGen
    dsimp only
    rw [sum_dotProduct, Finset.sum_sub_distrib]; ring
  rw [h2, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  push_cast
  ring

/-- **Theorem** (correctness of `E.Dec ∘ E.Enc`). With `|e_i| ≤ B` and
`2(t·N·B + t − 1) < q`, `[[⟨c, s⟩]_q]_t = m`. -/
theorem dec_enc [NeZero q] [NeZero t] (s : Secret n q) (a : Fin m → Fin n → ZMod q)
    (e : Fin m → ℤ) {B : ℤ} (he : ∀ i, |e i| ≤ B) (hq : 2 * (t * (m * B) + (t - 1)) < q)
    (msg : ZMod t) (r : Fin m → Bool) :
    decLSB t s (enc t (publicKeyGen t s a e) msg r) = msg := by
  set E := ∑ i, (if r i then e i else 0) with hE
  have hEB : |E| ≤ m * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |if r i then e i else 0| ≤ ∑ _i : Fin m, B :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> simp [he i, (abs_nonneg _).trans (he i)]
      _ = m * B := by simp
  have hv : (msg.val : ℤ) ≤ t - 1 := by
    have := ZMod.val_lt msg; omega
  have hv0 : (0 : ℤ) ≤ msg.val := by positivity
  unfold decLSB
  rw [phase_enc]
  refine decodeLSB_correct msg _ (by simp) E ?_
  have ht : (0 : ℤ) ≤ t := by positivity
  have h1 : |(t : ℤ) * E + msg.val| ≤ t * (m * B) + (t - 1) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left hEB ht
    · rw [abs_of_nonneg hv0]; exact hv
  linarith

variable [NeZero q]

/-- **Algorithm** (randomized `E.Enc`): `r ← {0,1}^N` uniform. -/
noncomputable def encDist (t : ℕ) (pk : PublicKey n m q) (msg : ZMod t) : PMF (Ciphertext n q) :=
  (uniform (Fin m → Bool)).bind fun r => PMF.pure (enc t pk msg r)

/-- **Definition** (the scheme with its sampling). The public key is `N = m` samples of
`A_{s, t·χ}`. -/
noncomputable def scheme (t : ℕ) (S : PMF (Secret n q)) (χ : PMF ℤ) :
    PKE (PublicKey n m q) (Secret n q) (ZMod t) (Ciphertext n q) where
  keyGen := S.bind fun s => (iid (sampleDist (χ.map fun e => (t : ℤ) * e) s) m).bind fun smp =>
    PMF.pure (pkOfSamples smp, s)
  enc := encDist t

variable {σ : Type*}

/-- **Definition** (the reduction to decision-LWE). -/
noncomputable def reduction (A : CPAAdversary (PublicKey n m q) (ZMod t) (Ciphertext n q) σ)
    (c : Bool) : (Fin m → Ciphertext n q) → PMF Bool := fun smp =>
  (A.choose (pkOfSamples smp)).bind fun ch =>
    (encDist t (pkOfSamples smp) (if c then ch.2.1 else ch.1)).bind (A.guess ch.2.2)

variable (S : PMF (Secret n q)) (χ : PMF ℤ)
  (A : CPAAdversary (PublicKey n m q) (ZMod t) (Ciphertext n q) σ)

lemma cpaExp_eq_real (c : Bool) :
    cpaExp (scheme (m := m) t S χ) A c
      = (realDist S (χ.map fun e => (t : ℤ) * e) m).bind (reduction A c) := by
  simp [cpaExp, scheme, realDist, bind_bind, pure_bind]
  rfl

/-- The message shift `(0, m)`. -/
def shiftM (msg : ZMod t) : Grp n q := (0, (msg.val : ZMod q))

omit [NeZero q] in
lemma enc_eq (g : Fin m → Grp n q) (msg : ZMod t) (b : Fin m → Bool) :
    enc t ⟨fun i => (g i).1, fun i => (g i).2⟩ msg b = toCt (subsetSum g b + shiftM msg) := by
  simp only [enc, toCt, shiftM, subsetSum, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
    Prod.snd_sum, add_zero]
  congr 1
  · refine sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
  · rw [add_comm]; congr 1; refine sum_congr rfl fun i _ => ?_; split_ifs <;> rfl

/-- The test: the adversary, given the public key `g`, is challenged with `h + (0, m_c)`. -/
noncomputable def test (c : Bool) (g : Fin m → Grp n q) (h : Grp n q) : ℝ :=
  probTrue ((A.choose ⟨fun i => (g i).1, fun i => (g i).2⟩).bind fun ch =>
    A.guess ch.2.2 (toCt (h + shiftM (if c then ch.2.1 else ch.1))))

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
    simp only [test, enc_eq]
  rw [sum_congr rfl fun g _ => hg g, ← sum_div, div_div, mul_comm]

lemma sum_test (c : Bool) (g : Fin m → Grp n q) :
    ∑ h, test A c g h = Fintype.card (Grp n q) *
      probTrue ((A.choose ⟨fun i => (g i).1, fun i => (g i).2⟩).bind fun ch =>
        (uniform (Grp n q)).bind fun h => A.guess ch.2.2 (toCt h)) := by
  have hK : (0 : ℝ) < Fintype.card (Grp n q) := Nat.cast_pos.mpr Fintype.card_pos
  set pk : PublicKey n m q := ⟨fun i => (g i).1, fun i => (g i).2⟩
  have := probTrue_bind_uniform (α := Grp n q) fun h =>
    (A.choose pk).bind fun ch =>
      A.guess ch.2.2 (toCt (h + shiftM (if c then ch.2.1 else ch.1)))
  rw [bind_comm] at this
  have e : ((A.choose pk).bind fun ch => (uniform (Grp n q)).bind fun h =>
        A.guess ch.2.2 (toCt (h + shiftM (if c then ch.2.1 else ch.1))))
      = (A.choose pk).bind fun ch => (uniform (Grp n q)).bind fun h => A.guess ch.2.2 (toCt h) :=
    congrArg _ (funext fun ch => bind_uniform_add (shiftM _) (fun h => A.guess ch.2.2 (toCt h)))
  rw [e] at this
  simp only [test]
  rw [this]
  field_simp
  rfl

/-- **Theorem** (IND-CPA security of [BGV12, §3.1] `E`, `R = ℤ`, concrete form). The advantage
is at most two decision-LWE advantages (`m` samples of `A_{s, t·χ}`) plus `√(q^{n+1}/2^m)`. -/
theorem cpaAdv_le :
    cpaAdv (scheme (m := m) t S χ) A ≤
      advantage S (χ.map fun e => (t : ℤ) * e) m (reduction A false)
        + advantage S (χ.map fun e => (t : ℤ) * e) m (reduction A true)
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
    have := abs_avg_sub_le (test A c) (fun _ _ => probTrue_nonneg _)
      (fun _ _ => probTrue_le_one _)
    cases c
    · exact this
    · rw [← hZ]; exact this
  have hKq : K = (q : ℝ) ^ (n + 1) := by rw [hK, card_grp]; push_cast; rfl
  unfold cpaAdv advantage distAdv
  rw [cpaExp_eq_real, cpaExp_eq_real]
  have h0 := hlhl false
  have h1 := hlhl true
  rw [hKq] at h0 h1
  set r₀ := probTrue ((realDist S (χ.map fun e => (t : ℤ) * e) m).bind (reduction A false))
  set r₁ := probTrue ((realDist S (χ.map fun e => (t : ℤ) * e) m).bind (reduction A true))
  set i₀ := probTrue ((idealDist m).bind (reduction A false))
  set i₁ := probTrue ((idealDist m).bind (reduction A true))
  have := abs_sub_le r₀ i₀ r₁
  have := abs_sub_le i₀ Z r₁
  have := abs_sub_le Z i₁ r₁
  have := abs_sub_comm Z i₁
  have := abs_sub_comm i₁ r₁
  have hs : 0 ≤ √((q : ℝ) ^ (n + 1) / 2 ^ m) := Real.sqrt_nonneg _
  linarith

end FheSchemes.LWE.PubKey
