/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.Reshape
import FheSchemes.Lattice.ApproxGCD.Assumption

/-!
# [DGHV10, Theorem 4.2]: an attack on the scheme gives an approximate-GCD solver

"Any attack `A` with advantage `ε` on the encryption scheme can be converted into an algorithm
`B` for solving `(ρ, η, γ)`-approximate-gcd with success probability at least `ε/2`."

* `attackExp`, `attackAdv`: "`A` takes as input a public key and a ciphertext (as produced by
  KeyGen and Encrypt of our scheme), and outputs the correct plaintext bit with probability
  `1/2 + ε` (the probability is over KeyGen and Encrypt, as well as the choice of the plaintext
  bit and the internal randomness of `A`)";
* `solverB`: `T` independent runs of `B` (`runB`), each on its own block of samples
  (`reshape`), returning the first candidate that passes the check (`verifyOK`);
* `theorem_4_2`: with explicit constants,
  `searchAdv(B) ≥ ε·(1 − (1 − s₀)^T − T·β₀^L)`, where `s₀` is a lower bound on the success of
  one run for `p ∈ P` and `β₀ < 1/2` bounds a wrong candidate's chance to pass one check sample.

Differences from the paper's sketch, all forced by the proof: the density of `P` is `≥ ε` (not
`ε/2`); `Pr[G]` is `≥ ¼(1 − 2^{−ρ})(1 − 2(τ+1)/N)` rather than `½`; one run also needs the first
pair to be good and `q_p(x_0) ≥ N/2`; repetition needs the check of the candidates.
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset
open scoped Classical

/-- KeyGen for the secret key `p` (on keys for which KeyGen cannot succeed, which do not occur
for `η`-bit `p`, any distribution). -/
noncomputable def keyGenD (γ ρ τ p : ℕ) : PMF (PublicKey τ) :=
  if h : ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (ApproxGCD.dist γ ρ p) (τ + 1)).support then
    keyGenDist γ ρ p h
  else (iid (ApproxGCD.dist γ ρ p) (τ + 1)).map pkOf

/-- **Definition** (the attack of [DGHV10, Theorem 4.2]): `p` a random `η`-bit odd integer,
`pk ← KeyGen`, `m ← {0, 1}`, `c ← Encrypt(pk, m)`; `A` wins if it outputs `m`. -/
noncomputable def attackExp (γ ρ η τ ρ' : ℕ) (A : PublicKey τ → ℤ → PMF (ZMod 2)) : PMF Bool :=
  (keyDist η).bind fun p => (keyGenD γ ρ τ p).bind fun pk =>
    (uniform (ZMod 2)).bind fun m => (encDist pk ρ' m).bind fun c =>
      (A pk c).map fun a => decide (a = m)

/-- **Definition** (advantage: `A` wins with probability `1/2 + ε`). -/
noncomputable def attackAdv (γ ρ η τ ρ' : ℕ) (A : PublicKey τ → ℤ → PMF (ZMod 2)) : ℝ :=
  probTrue (attackExp γ ρ η τ ρ' A) - 1 / 2

/-- **Algorithm** (the solver `B` of [DGHV10, Theorem 4.2]): `T` runs of `runB` on independent
blocks of samples; the first accepted candidate is the output (`0` if none). -/
noncomputable def solverB {τ : ℕ} (η ρ ρ' n fuel k K Kz L T : ℕ)
    (A : PublicKey τ → ℤ → PMF (ZMod 2)) (xs : Fin (nSamples τ K Kz L T) → ℤ) : PMF ℕ :=
  (tryRuns (runB η ρ ρ' n fuel k A) T (reshape T xs)).map fun o => (o.getD 0).toNat

/-! ### Averaging -/

lemma probTrue_eq_prob (P : PMF Bool) : probTrue P = prob P {true} := by
  unfold probTrue prob; rw [toOuterMeasure_apply_singleton]

/-- If `E[g] ≥ 1/2 + e` for `0 ≤ g ≤ 1`, then `g ≥ 1/2 + e/2` with probability `≥ e`. -/
theorem prob_ge_of_avg {α : Type*} (P : PMF α) (g : α → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) {e : ℝ} (he : 0 < e) (h : 1 / 2 + e ≤ ∑' x, (P x).toReal * g x) :
    e ≤ prob P {x | 1 / 2 + e / 2 ≤ g x} := by
  set f : α → ℝ := fun x => max 0 (2 * (g x - 1 / 2))
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le (by norm_num) (by linarith [hg1 x])
  have hsum : Summable fun x => (P x).toReal :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; simp)
  have htot : ∑' x, (P x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top P x), P.tsum_coe, ENNReal.toReal_one]
  have hsg : Summable fun x => (P x).toReal * g x :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hg0 x))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 x))
  have hsf : Summable fun x => (P x).toReal * f x :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 x))
  have hlin : ∑' x, (P x).toReal * (2 * g x - 1) = 2 * ∑' x, (P x).toReal * g x - 1 := by
    have : (fun x => (P x).toReal * (2 * g x - 1)) =
        fun x => 2 * ((P x).toReal * g x) - (P x).toReal := by funext x; ring
    rw [this, (hsg.mul_left 2).tsum_sub hsum, tsum_mul_left, htot]
  have hle : ∑' x, (P x).toReal * (2 * g x - 1) ≤ ∑' x, (P x).toReal * f x := by
    refine Summable.tsum_le_tsum (fun x => ?_) ?_ hsf
    · exact mul_le_mul_of_nonneg_left (by simp only [f]; exact le_max_of_le_right (by linarith))
        ENNReal.toReal_nonneg
    · have : (fun x => (P x).toReal * (2 * g x - 1)) =
          fun x => 2 * ((P x).toReal * g x) - (P x).toReal := by funext x; ring
      rw [this]; exact (hsg.mul_left 2).sub hsum
  have h2 : 2 * e ≤ ∑' x, (P x).toReal * f x := by linarith
  have := prob_ge_half_of_avg P f hf0 hf1 h2
  rw [show 2 * e / 2 = e by ring] at this
  refine this.trans (prob_mono _ fun x hx => ?_)
  simp only [Set.mem_setOf_eq, f] at hx ⊢
  rcases le_total 0 (2 * (g x - 1 / 2)) with h | h
  · rw [max_eq_right h] at hx; linarith
  · rw [max_eq_left h] at hx; linarith

/-! ### Explicit constants

All bounds below depend only on the parameters, not on `p`: `N = qCount γ p` is replaced by
`nLo = 2^{γ−η} ≤ N ≤ nHi = 2^{γ−η+1}` (`qCount_ge`, `qCount_le`). -/

/-- `2^{γ−η}`, a lower bound on `N = ⌊(2^γ − 1)/p⌋ + 1` for `η`-bit `p`. -/
noncomputable def nLo (γ η : ℕ) : ℝ := 2 ^ (γ - η)

/-- `2^{γ−η+1}`, an upper bound on `N` for `η`-bit `p`. -/
noncomputable def nHi (γ η : ℕ) : ℝ := 2 ^ (γ - η + 1)

/-- Lower bound on `Pr[the first pair of B is good]` (`prob_pairGood_ge` with `v₀ = ⌊N/2⌋`). -/
noncomputable def pzLo (γ ρ η : ℕ) : ℝ :=
  ((1 - 1 / nLo γ η) / 2) ^ 2 * (7 / 18 - 2 * (2 * 2 ^ ρ + 4) / (nLo γ η - 1))

/-- Lower bound on `Pr[G]` (`prob_keyGood_ge`). -/
noncomputable def gLo (γ ρ η τ : ℕ) : ℝ :=
  (1 / 4) * (1 - 1 / 2 ^ ρ) * (1 - 2 * (τ + 1) / nLo γ η)

/-- Upper bound on the Markov term of Lemma 4.4 (`prob_keyGen_le`). -/
noncomputable def mkHi (γ η τ : ℕ) (σ : ℝ) : ℝ :=
  (τ + 1) * ((1 / 2) * √(nHi γ η / 2 ^ τ) + τ / nLo γ η) / σ

/-- The error of Learn-LSB over the whole run (`runB_correct`) with `η_A = ε/8`. -/
noncomputable def errB (n fuel k : ℕ) (ε : ℝ) : ℝ := (2 * n + 3 * fuel) * (1 - 2 * (ε / 8) ^ 2) ^ k

/-- **The success bound `s₀` of one run of `B`** for `p ∈ P`. -/
noncomputable def sOne (γ ρ η τ n fuel k : ℕ) (ε σ : ℝ) : ℝ :=
  (1 - errB n fuel k ε) * pzLo γ ρ η * (gLo γ ρ η τ * (ε / 2) - mkHi γ η τ σ - (1 / 2) ^ (τ + 1))

/-- **The false-pass bound `β₀`** of one check sample (`prob_verify_wrong_le`). -/
noncomputable def betaOne (γ ρ η : ℕ) : ℝ :=
  1 / 3 + 2 ^ (ρ + 2) / 2 ^ (η - 1) + (2 ^ (ρ + 2) + 1) / nLo γ η

lemma qCount_ge {γ η p : ℕ} (hp : 0 < p) (hhi : p < 2 ^ η) (hγ : η ≤ γ) :
    2 ^ (γ - η) ≤ qCount γ p := by
  have he : 2 ^ γ = 2 ^ (γ - η) * 2 ^ η := by rw [← pow_add]; congr 1; omega
  have ha : 1 ≤ 2 ^ (γ - η) := Nat.one_le_two_pow
  obtain ⟨a, ha'⟩ : ∃ a, 2 ^ (γ - η) = a + 1 := ⟨2 ^ (γ - η) - 1, by omega⟩
  have h1 : a * p ≤ a * 2 ^ η := Nat.mul_le_mul_left _ hhi.le
  have h2 : a ≤ (2 ^ γ - 1) / p := by
    rw [Nat.le_div_iff_mul_le hp]
    rw [he, ha']
    have : (a + 1) * 2 ^ η = a * 2 ^ η + 2 ^ η := by ring
    have : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    omega
  simp only [qCount]; omega

lemma qCount_le {γ η p : ℕ} (hlo : 2 ^ (η - 1) ≤ p) (hη : 1 ≤ η) (hγ : η ≤ γ) :
    qCount γ p ≤ 2 ^ (γ - η + 1) := by
  have hp : 0 < 2 ^ (η - 1) := by positivity
  have he : 2 ^ γ = 2 ^ (γ - η + 1) * 2 ^ (η - 1) := by rw [← pow_add]; congr 1; omega
  have h1 : (2 ^ γ - 1) / p ≤ (2 ^ γ - 1) / 2 ^ (η - 1) := Nat.div_le_div_left hlo hp
  have h2 : (2 ^ γ - 1) / 2 ^ (η - 1) < 2 ^ (γ - η + 1) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← he]
    have : 1 ≤ 2 ^ γ := Nat.one_le_two_pow
    omega
  simp only [qCount]; omega

/-! ### One run -/

/-- **One run of `B` succeeds with probability `≥ s₀`** for every odd `η`-bit `p` on which `A`
has success `≥ 1/2 + ε/4` for a fraction `≥ ε/2` of the public keys. -/
theorem sOne_le {γ ρ η τ ρ' n fuel k K Kz L p : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (hη : 2 ≤ η) (hγ : η + 1 ≤ γ)
    (hρ : 1 ≤ ρ) (h4 : 4 * 2 ^ ρ < 2 ^ (η - 1)) (hn2 : 2 * γ < n) (hf2 : γ < fuel)
    {ε σ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hσ0 : 0 < σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ ε / 8)
    (herr : errB n fuel k ε ≤ 1)
    (hpz0 : 0 ≤ 7 / 18 - 2 * (2 * 2 ^ ρ + 4) / (nLo γ η - 1))
    (hsucc : ε / 2 ≤ prob (keyGenD γ ρ τ p) {pk | 1 / 2 + ε / 8 + ε / 8 ≤ succ pk ρ' (A pk)}) :
    sOne γ ρ η τ n fuel k ε σ ≤
      prob ((blkD (ApproxGCD.dist γ ρ p) τ K Kz L).bind (runB η ρ ρ' n fuel k A))
        {some (p : ℤ)} := by
  have hp0 : 0 < p := hp.pos
  have hpγ : 2 * p ≤ 2 ^ γ := by
    have : 2 ^ (η + 1) ≤ 2 ^ γ := Nat.pow_le_pow_right (by norm_num) hγ
    rw [pow_succ] at this; omega
  have hk := keyGood_exists (τ := τ) (ρ := ρ) hp hpγ
  have hKG : keyGenD γ ρ τ p = keyGenDist γ ρ p hk := by unfold keyGenD; rw [dif_pos hk]
  rw [hKG] at hsucc
  have hNlo := qCount_ge hp0 hhi (by omega : η ≤ γ)
  have hNhi := qCount_le hlo (by omega) (by omega : η ≤ γ)
  have hlo2 : 2 ≤ 2 ^ (γ - η) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ γ - η by omega)
    simpa using this
  set N := qCount γ p with hN
  set v0 := N / 2 with hv0
  have hv0p : 0 < v0 := by omega
  have hvN : v0 ≤ N := Nat.div_le_self _ _
  have h2v : N ≤ 2 * v0 + 1 := by omega
  have h2v' : 2 * v0 ≤ N := by omega
  -- real versions
  have rNlo : nLo γ η ≤ (N : ℝ) := by unfold nLo; exact_mod_cast hNlo
  have rNhi : (N : ℝ) ≤ nHi γ η := by unfold nHi; exact_mod_cast hNhi
  have rlo2 : (2 : ℝ) ≤ nLo γ η := by unfold nLo; exact_mod_cast hlo2
  have rN0 : (0 : ℝ) < N := by linarith
  have rv0 : (0 : ℝ) < v0 := by exact_mod_cast hv0p
  have r2v : (N : ℝ) ≤ 2 * v0 + 1 := by exact_mod_cast h2v
  have r2v' : 2 * (v0 : ℝ) ≤ N := by exact_mod_cast h2v'
  have h4' : 4 * 2 ^ ρ < p := by omega
  have herr' : 0 ≤ 1 - errB n fuel k ε := by linarith
  have hc0 : (0 : ℝ) ≤ 2 * 2 ^ ρ + 4 := by positivity
  -- the pair term
  have hq : (1 - 1 / nLo γ η) / 2 ≤ (v0 : ℝ) / N := by
    rw [le_div_iff₀ rN0]
    have : 1 ≤ (N : ℝ) / nLo γ η := by rw [le_div_iff₀ (by linarith)]; linarith
    have : (1 - 1 / nLo γ η) * N = N - N / nLo γ η := by field_simp
    nlinarith
  have hq0 : 0 ≤ (1 - 1 / nLo γ η) / 2 := by
    have : 1 / nLo γ η ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hb : 7 / 18 - 2 * (2 * 2 ^ ρ + 4) / (nLo γ η - 1) ≤ 7 / 18 - (2 * 2 ^ ρ + 4) / v0 := by
    have : (2 * 2 ^ ρ + 4) / (v0 : ℝ) ≤ (2 * 2 ^ ρ + 4) / ((nLo γ η - 1) / 2) :=
      div_le_div_of_nonneg_left hc0 (by linarith) (by linarith)
    rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ)] at this
    linarith
  have hpz : 0 ≤ ((v0 : ℝ) / N) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) :=
    mul_nonneg (sq_nonneg _) (hpz0.trans hb)
  have hpzle : pzLo γ ρ η ≤ ((v0 : ℝ) / N) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) :=
    mul_le_mul (pow_le_pow_left₀ hq0 hq 2) hb hpz0 (sq_nonneg _)
  have hpzLo0 : 0 ≤ pzLo γ ρ η := mul_nonneg (sq_nonneg _) hpz0
  set X := gLo γ ρ η τ * (ε / 2) - mkHi γ η τ σ - (1 / 2) ^ (τ + 1) with hX
  have hmk0 : 0 ≤ mkHi γ η τ σ := by unfold mkHi; positivity
  by_cases hXn : X < 0
  · refine le_trans ?_ (prob_nonneg _ _)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg herr' hpzLo0) hXn.le
  push Not at hXn
  have hg0 : 0 ≤ gLo γ ρ η τ := by
    by_contra h; push Not at h
    have : 0 ≤ (1 / 2 : ℝ) ^ (τ + 1) := by positivity
    nlinarith
  have hηA1 : ε / 8 ≤ 1 / 2 := by linarith
  have main := prob_run_succ_ge (v0 := v0) (K := K) (Kz := Kz) (L := L) (δ := ε / 8)
    (ηA := ε / 8) A hp hlo hhi h4' hn2 hf2 hv0p hvN hk hσ0 hσδ (by positivity) (by positivity)
    hηA1 herr hpz
  refine le_trans ?_ main
  -- the key term
  have hG : gLo γ ρ η τ ≤ prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} := by
    refine le_trans ?_ (prob_keyGood_ge τ hp (by omega) hρ)
    unfold gLo
    have h1 : 1 / (2 : ℝ) ^ ρ ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
    have : 2 * ((τ : ℝ) + 1) / N ≤ 2 * (τ + 1) / nLo γ η :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) rNlo
    linarith
  have hGP : gLo γ ρ η τ * (ε / 2) ≤
      prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} *
        prob (keyGenDist γ ρ p hk) {pk | 1 / 2 + ε / 8 + ε / 8 ≤ succ pk ρ' (A pk)} :=
    (mul_le_mul_of_nonneg_left hsucc hg0).trans
      (mul_le_mul_of_nonneg_right hG (prob_nonneg _ _))
  have hMk : (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ ≤
      mkHi γ η τ σ := by
    unfold mkHi
    gcongr
  have hpow : ((v0 : ℝ) / qCount γ p) ^ (τ + 1) ≤ (1 / 2) ^ (τ + 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ rN0]; linarith
  have hXp : X ≤ prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} *
        prob (keyGenDist γ ρ p hk) {pk | 1 / 2 + ε / 8 + ε / 8 ≤ succ pk ρ' (A pk)} -
      (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ -
      ((v0 : ℝ) / qCount γ p) ^ (τ + 1) := by
    simp only [hX]; linarith
  unfold sOne
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpzle herr') hXp hXn (mul_nonneg herr' hpz)

/-! ### `T` runs -/

/-- **`T` runs of `B` on fresh samples output `p` with probability `≥ 1 − (1−s₀)^T − T·β₀^L`.** -/
theorem solverB_succ_ge {γ ρ η τ ρ' n fuel k K Kz L T p : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hhi : p < 2 ^ η) (hγ : η ≤ γ) {s : ℝ}
    (hs : s ≤ prob ((blkD (ApproxGCD.dist γ ρ p) τ K Kz L).bind (runB η ρ ρ' n fuel k A))
      {some (p : ℤ)}) :
    1 - (1 - s) ^ T - T * betaOne γ ρ η ^ L ≤
      prob ((iid (ApproxGCD.dist γ ρ p) (nSamples τ K Kz L T)).bind
        (solverB η ρ ρ' n fuel k K Kz L T A)) {p} := by
  set D := blkD (ApproxGCD.dist γ ρ p) τ K Kz L
  set run := runB η ρ ρ' n fuel k A
  have e : (iid (ApproxGCD.dist γ ρ p) (nSamples τ K Kz L T)).bind
      (solverB η ρ ρ' n fuel k K Kz L T A) =
      ((iid D T).bind (tryRuns run T)).map fun o => (o.getD 0).toNat := by
    rw [← iid_map_reshape T, PMF.bind_map, PMF.map_bind]; rfl
  rw [e, prob_map]
  have hsub : ({some (p : ℤ)} : Set (Option ℤ)) ⊆ (fun o : Option ℤ => (o.getD 0).toNat) ⁻¹' {p} := by
    intro o ho; simp only [Set.mem_singleton_iff] at ho; subst ho; simp
  refine le_trans ?_ (prob_mono _ hsub)
  have hN0 : 0 < qCount γ p := Nat.succ_pos _
  have hNlo := qCount_ge hp.pos hhi hγ
  have rNlo : nLo γ η ≤ (qCount γ p : ℝ) := by unfold nLo; exact_mod_cast hNlo
  have rlo0 : (0 : ℝ) < nLo γ η := by unfold nLo; positivity
  have hβ : (1 / 3 + 2 ^ (ρ + 2) / 2 ^ (η - 1) + (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ)) ^ L ≤
      betaOne γ ρ η ^ L := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    unfold betaOne
    have : (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ) ≤ (2 ^ (ρ + 2) + 1) / nLo γ η :=
      div_le_div_of_nonneg_left (by positivity) rlo0 rNlo
    linarith
  have hf := (runB_wrong_le (K := K) (Kz := Kz) (L := L) (ρ := ρ) (ρ' := ρ') (n := n)
    (fuel := fuel) (k := k) A hp hhi hN0).trans hβ
  have hp1 := prob_le_one (D.bind run) {some (p : ℤ)}
  have hm1 : max s 0 ≤ 1 := max_le (hs.trans hp1) zero_le_one
  have herr := tryRuns_err D run (p : ℤ) (s := max s 0) (max_le hs (prob_nonneg _ _)) hf
    (le_max_right _ _) hm1 T
  have hc : ({o | o ≠ some (p : ℤ)} : Set (Option ℤ)) = {some (p : ℤ)}ᶜ := rfl
  rw [hc, prob_compl] at herr
  have hpow : (1 - max s 0) ^ T ≤ (1 - s) ^ T :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left s 0]) _
  linarith

/-! ### Theorem 4.2 -/

/-- **[DGHV10, Theorem 4.2]** (with explicit constants): if `A` has advantage `ε` against the
scheme, then `B` (`solverB`) solves the `(ρ, η, γ)`-approximate-gcd problem with
`nSamples` samples with probability at least `ε·(1 − (1 − s₀)^T − T·β₀^L)`. -/
theorem theorem_4_2 {γ ρ η τ ρ' n fuel k K Kz L T : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hη : 2 ≤ η) (hγ : η + 1 ≤ γ) (hρ : 1 ≤ ρ) (h4 : 4 * 2 ^ ρ < 2 ^ (η - 1))
    (hn2 : 2 * γ < n) (hf2 : γ < fuel) {ε σ : ℝ} (hε0 : 0 < ε) (hσ0 : 0 < σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ ε / 8)
    (herr : errB n fuel k ε ≤ 1)
    (hpz0 : 0 ≤ 7 / 18 - 2 * (2 * 2 ^ ρ + 4) / (nLo γ η - 1))
    (hA : ε ≤ attackAdv γ ρ η τ ρ' A) :
    ε * (1 - (1 - sOne γ ρ η τ n fuel k ε σ) ^ T - T * betaOne γ ρ η ^ L) ≤
      searchAdv γ ρ η (nSamples τ K Kz L T) (solverB η ρ ρ' n fuel k K Kz L T A) := by
  set W := 1 - (1 - sOne γ ρ η τ n fuel k ε σ) ^ T - T * betaOne γ ρ η ^ L
  by_cases hW : W < 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hε0.le hW.le).trans (probTrue_nonneg _)
  push Not at hW
  have hε1 : ε ≤ 1 := by
    have := probTrue_le_one (attackExp γ ρ η τ ρ' A); unfold attackAdv at hA; linarith
  -- `g p`: the success of `A` for the key `p`
  set g : ℕ → ℝ := fun p => probTrue ((keyGenD γ ρ τ p).bind fun pk =>
    (uniform (ZMod 2)).bind fun m => (encDist pk ρ' m).bind fun c =>
      (A pk c).map fun a => decide (a = m))
  have hAvg : 1 / 2 + ε ≤ ∑' p, (keyDist η p).toReal * g p := by
    have := probTrue_bind (keyDist η) fun p => (keyGenD γ ρ τ p).bind fun pk =>
      (uniform (ZMod 2)).bind fun m => (encDist pk ρ' m).bind fun c =>
        (A pk c).map fun a => decide (a = m)
    unfold attackAdv attackExp at hA
    rw [this] at hA; linarith
  have hP := prob_ge_of_avg (keyDist η) g (fun _ => probTrue_nonneg _) (fun _ => probTrue_le_one _)
    hε0 hAvg
  unfold searchAdv searchExp
  rw [probTrue_eq_prob]
  refine (mul_le_mul_of_nonneg_right hP hW).trans ?_
  refine prob_bind_ge_mul _ _ _ _ hW fun p hpP hps => ?_
  obtain ⟨j, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hps
  have hodd := oddKey_odd hη j
  obtain ⟨hlo, hhi⟩ := oddKey_mem hη j
  set p := oddKey η j
  -- the keys on which `A` is good
  have hsucc : ε / 2 ≤ prob (keyGenD γ ρ τ p) {pk | 1 / 2 + ε / 8 + ε / 8 ≤ succ pk ρ' (A pk)} := by
    have hgp : 1 / 2 + ε / 2 ≤ ∑' pk, (keyGenD γ ρ τ p pk).toReal * succ pk ρ' (A pk) := by
      have := probTrue_bind (keyGenD γ ρ τ p) fun pk =>
        (uniform (ZMod 2)).bind fun m => (encDist pk ρ' m).bind fun c =>
          (A pk c).map fun a => decide (a = m)
      simp only [Set.mem_setOf_eq] at hpP
      exact hpP.trans (le_of_eq this)
    have := prob_ge_of_avg (keyGenD γ ρ τ p) (fun pk => succ pk ρ' (A pk))
      (fun _ => probTrue_nonneg _) (fun _ => probTrue_le_one _) (by positivity) hgp
    have e : (1 : ℝ) / 2 + ε / 8 + ε / 8 = 1 / 2 + ε / 2 / 2 := by ring
    rw [e]; exact this
  have hs := sOne_le (K := K) (Kz := Kz) (L := L) A hodd hlo hhi hη hγ hρ h4 hn2 hf2 hε0 hε1 hσ0
    hσδ herr hpz0 hsucc
  have hB := solverB_succ_ge (T := T) A hodd hhi (by omega) hs
  rw [← PMF.map_bind, prob_map]
  refine hB.trans (prob_mono _ fun x hx => ?_)
  simp only [Set.mem_singleton_iff] at hx
  simp [hx]

end FheSchemes.DGHV
