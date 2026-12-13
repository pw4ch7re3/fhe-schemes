/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyReshape

/-!
# [CMNT11, Theorem 4.1]: semantic security from error-free approximate GCD

"**Theorem 4.1.** Let `A` be an attacker with advantage `ε` against our variant encryption
scheme with parameters `(ρ, ρ', η, γ, τ = β²)` polynomial in the security parameter `λ`. There
exists an algorithm `B` for solving the `(ρ, η, γ)`-error-free-approximate-GCD problem that
succeeds with probability at least `ε/2`. The running time of `B` is polynomial in the running
time of `A`, `λ` and `1/ε`."

* `attackExpEF`, `attackAdvEF`: KeyGen of [CMNT11, §3.1] (`p` a random `η`-bit prime, `q_0` a
  random square-free `2^λ`-rough integer in `[0, 2^γ/p)`, `x_{i,b} ← D'_ρ(p, q_0)`), a uniform bit
  `m`, `c ← Encrypt(pk, m)`; `A` wins if it outputs `m`;
* `solverEF`: `T` independent runs of `runEF` on blocks of fresh samples, the first accepted
  candidate is the output;
* `theorem_4_1`: with explicit constants,
  `efSearchAdv(B) ≥ max(0, ε − bad)·(1 − (1 − s₀)^T − T·β₀^L)`.

Differences from the paper's proof, all forced by the details: `bad` bounds the `q_0` for which
the reduction gives nothing (`p ∣ q_0`, so that Lemma D.1's hash is not uniform, or `q_0 < M`),
using a Chebyshev count of the admissible `q_0`; the density of good `(p, q_0)` is `≥ ε` (not
`ε/2`); the candidate must be checked (`checkB`); Lemma D.1 needs `α ≤ λ` and Corollary 4.1 needs
`q_0`'s prime factors `≥ 2^α`.
-/

namespace FheSchemes.DGHV.CMNT11

open PMF ApproxGCD Finset QuadraticHash

variable {β : ℕ}

/-- **Definition** (the attack on the scheme): KeyGen, a uniform bit, an encryption. -/
noncomputable def attackExpEF (γ ρ η lam α ρ' : ℕ) (A : PublicKey β → ℤ → PMF (ZMod 2)) :
    PMF Bool :=
  (primeDist η).bind fun p => (q0Dist γ lam p).bind fun q0 =>
    (iid (iid (sampEF p ρ q0) 2) β).bind fun key =>
      (uniform (ZMod 2)).bind fun m => (encDist (pkEF ((q0 : ℤ) * p) key) α ρ' m).bind fun c =>
        (A (pkEF ((q0 : ℤ) * p) key) c).map fun a => decide (a = m)

/-- **Definition** (advantage: `A` wins with probability `1/2 + ε`). -/
noncomputable def attackAdvEF (γ ρ η lam α ρ' : ℕ) (A : PublicKey β → ℤ → PMF (ZMod 2)) : ℝ :=
  probTrue (attackExpEF γ ρ η lam α ρ' A) - 1 / 2

/-- **Algorithm** (the solver `B` of [CMNT11, Theorem 4.1]). -/
noncomputable def solverEF (η ρ ρ' α n fuel k L T : ℕ) (A : PublicKey β → ℤ → PMF (ZMod 2))
    (x0 : ℤ) (xs : Fin (nSamplesEF β L T) → ℤ) : PMF ℕ :=
  (tryRuns (runEF η ρ ρ' α n fuel k A x0) T (reshapeEF T xs)).map fun o => (o.getD 0).toNat

/-! ### Explicit constants -/

/-- Upper bound on `Pr[p ∣ q_0 ∨ q_0 < M]` (`prob_q0_bad_le`, `p ≥ 2^{η−1}`). -/
noncomputable def badHi (γ η lam M : ℕ) : ℝ :=
  ((2 ^ γ / (2 ^ (η - 1) * 2 ^ (η - 1)) + 1 + M : ℕ) : ℝ) /
    ((2 : ℝ) ^ (γ - η) / (γ - η : ℕ) - 2 ^ lam)

/-- Upper bound on the Markov term of Lemma D.1 (`prob_keyTV_gt_le`, `q_0 < 2^{γ−η+1}`). -/
noncomputable def mkEF (β α γ η lam : ℕ) (t : ℝ) : ℝ :=
  (1 / 2) * √(2 ^ (γ - η + 1) / 2 ^ (α * β ^ 2) + epsQ β α γ lam) / t

/-- Lower bound on `Pr[the pair is good]` for `q_0 ≥ M`. -/
noncomputable def pzEF (ρ M : ℕ) : ℝ := 7 / 18 - (2 * 2 ^ ρ + 4) / (M : ℝ)

/-- **The success bound `s₀` of one run** for a good `(p, q_0)`. -/
noncomputable def sEF (β α γ η lam ρ M n fuel k : ℕ) (ε t : ℝ) : ℝ :=
  (1 - errB n fuel k ε) * pzEF ρ M * (ε / 2 - mkEF β α γ η lam t)

/-! ### Keys and moduli -/

lemma etaPrimes_nonempty {η : ℕ} (hη : 2 ≤ η) : (etaPrimes η).Nonempty := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (η - 1)) (by positivity)
  have h2 : 2 * 2 ^ (η - 1) = 2 ^ η := by rw [← pow_succ']; congr 1; omega
  refine ⟨p, mem_etaPrimes.mpr ⟨⟨hlt.le, ?_⟩, hp⟩⟩
  rw [h2] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have : 2 ∣ p := h ▸ dvd_pow_self 2 (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this
    have : 4 ≤ 2 ^ η := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ η := Nat.pow_le_pow_right (by norm_num) hη
    omega

lemma mem_support_primeDist {η p : ℕ} (hη : 2 ≤ η) (hp : p ∈ (primeDist η).support) :
    (2 ^ (η - 1) ≤ p ∧ p < 2 ^ η) ∧ p.Prime :=
  mem_etaPrimes.mp (mem_support_unifFinset (etaPrimes_nonempty hη) hp)

lemma q0_lt {γ η lam p q0 : ℕ} (hlo : 2 ^ (η - 1) ≤ p) (hq : q0 ∈ q0Set γ lam p) (hηγ : η ≤ γ)
    (hη : 1 ≤ η) : q0 ≤ 2 ^ (γ - η + 1) := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have h1 := ((mem_q0Set hp).mp hq).1
  have he : 2 ^ γ = 2 ^ (γ - η + 1) * 2 ^ (η - 1) := by rw [← pow_add]; congr 1; omega
  have : q0 * 2 ^ (η - 1) < 2 ^ (γ - η + 1) * 2 ^ (η - 1) := by
    rw [← he]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlo) h1
  exact (Nat.lt_of_mul_lt_mul_right this).le

/-! ### One `(p, q_0)` -/

/-- **`T` runs of `B` output `p` with probability `≥ 1 − (1 − s)^T − T·β₀^L`** for a fixed
`(p, q_0)`, if one run succeeds with probability `≥ s`. -/
theorem solverEF_succ_ge {α ρ η ρ' n fuel k L T p : ℕ} (A : PublicKey β → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hhi : p < 2 ^ η) {q0 : ℕ} [NeZero q0] {M : ℕ} (hM : 0 < M) (hMq : M ≤ q0)
    {s : ℝ}
    (hs : s ≤ prob ((blkEF (sampEF p ρ q0) β L).bind (runEF η ρ ρ' α n fuel k A ((q0 : ℤ) * p)))
      {some (p : ℤ)}) :
    1 - (1 - s) ^ T - T * betaEF ρ η M ^ L ≤
      prob ((iid (sampEF p ρ q0) (nSamplesEF β L T)).bind
        (solverEF η ρ ρ' α n fuel k L T A ((q0 : ℤ) * p))) {p} := by
  set D := blkEF (sampEF p ρ q0) β L
  set run := runEF (β := β) η ρ ρ' α n fuel k A ((q0 : ℤ) * p) (L := L)
  have e : (iid (sampEF p ρ q0) (nSamplesEF β L T)).bind
      (solverEF η ρ ρ' α n fuel k L T A ((q0 : ℤ) * p)) =
      ((iid D T).bind (tryRuns run T)).map fun o => (o.getD 0).toNat := by
    have h := iid_map_reshapeEF (β := β) (L := L) (xEF p ρ (n := (q0 : ℤ).toNat)) T
    rw [← sampEF_eq] at h
    rw [← h, PMF.bind_map, PMF.map_bind]; rfl
  rw [e, prob_map]
  have hsub : ({some (p : ℤ)} : Set (Option ℤ)) ⊆ (fun o : Option ℤ => (o.getD 0).toNat) ⁻¹' {p} := by
    intro o ho; simp only [Set.mem_singleton_iff] at ho; subst ho; simp
  refine le_trans ?_ (prob_mono _ hsub)
  have hq : ((q0 : ℤ).toNat : ℝ) = q0 := by simp
  have hβ : betaEF ρ η ((q0 : ℤ).toNat : ℝ) ^ L ≤ betaEF ρ η M ^ L := by
    rw [hq]
    refine pow_le_pow_left₀ (by unfold betaEF; positivity) ?_ _
    unfold betaEF
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (2 ^ (ρ + 2) + 1) / (q0 : ℝ) ≤ (2 ^ (ρ + 2) + 1) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM' (by exact_mod_cast hMq)
    linarith
  have hf := (runEF_wrong_le (α := α) (ρ' := ρ') (n := n) (fuel := fuel) (k := k) (L := L) A hp
    hhi ((q0 : ℤ) * p)).trans hβ
  have hp1 := prob_le_one (D.bind run) {some (p : ℤ)}
  have hm1 : max s 0 ≤ 1 := max_le (hs.trans hp1) zero_le_one
  have herr := tryRuns_err D run (p : ℤ) (s := max s 0) (max_le hs (prob_nonneg _ _)) hf
    (le_max_right _ _) hm1 T
  have hc : ({o | o ≠ some (p : ℤ)} : Set (Option ℤ)) = {some (p : ℤ)}ᶜ := rfl
  rw [hc, prob_compl] at herr
  have hpow : (1 - max s 0) ^ T ≤ (1 - s) ^ T :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left s 0]) _
  linarith

/-- **One run succeeds with probability `≥ s₀`** for a `(p, q_0)` with `p ∤ q_0`, `q_0 ≥ M`, on
which `A` has success `≥ 1/2 + ε/2` over the public keys. -/
theorem sEF_le {α ρ η ρ' n fuel k L p γ lam : ℕ} (A : PublicKey β → ℤ → PMF (ZMod 2))
    (hp : p.Prime) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρ < p)
    (hη : 1 ≤ η) (hηγ : η ≤ γ) (hlam : 2 ≤ lam) (hα : α ≤ lam)
    {q0 : ℕ} [NeZero q0] (hq : q0 ∈ q0Set γ lam p) (hdvd : ¬ p ∣ q0) {M : ℕ} (hMq : M ≤ q0)
    (hM : 0 < M) (hn2 : 2 * γ < n) (hf2 : γ < fuel) {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t)
    (htδ : 2 * t + (cD1 β α ρ : ℝ) / (rCount ρ' : ℝ) ≤ ε / 8)
    (herr : errB n fuel k ε ≤ 1) (hpz : 0 ≤ pzEF ρ M) (hε1 : ε ≤ 1)
    (hgood : 1 / 2 + ε / 2 ≤ ∑' key, ((iid (iid (sampEF p ρ q0) 2) β) key).toReal *
      succOf (encDist (pkEF ((q0 : ℤ) * p) key) α ρ') (A (pkEF ((q0 : ℤ) * p) key))) :
    sEF β α γ η lam ρ M n fuel k ε t ≤
      prob ((blkEF (sampEF p ρ q0) β L).bind (runEF η ρ ρ' α n fuel k A ((q0 : ℤ) * p)))
        {some (p : ℤ)} := by
  have hp0 : 0 < p := hp.pos
  have hpodd : Odd p := hp.odd_of_ne_two (by
    have : 4 * 1 ≤ 4 * 2 ^ ρ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega)
  have hodd : Odd q0 := odd_of_mem_q0Set hp0 hlam hq
  have hq0γ : q0 ≤ 2 ^ γ :=
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right q0 hp0) ((mem_q0Set hp0).mp hq).1).le
  have herr' : 0 ≤ 1 - errB n fuel k ε := by linarith
  have hpzq : pzEF ρ M ≤ 7 / 18 - (2 * 2 ^ ρ + 4) / (q0 : ℝ) := by
    unfold pzEF
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (2 * 2 ^ ρ + 4) / (q0 : ℝ) ≤ (2 * 2 ^ ρ + 4) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM' (by exact_mod_cast hMq)
    linarith
  set KD := iid (iid (sampEF p ρ q0) 2) β
  -- keys on which `A` is good
  have hsucc : ε / 2 ≤ prob KD {key | 1 / 2 + ε / 8 + ε / 8 ≤
      succOf (encDist (pkEF ((q0 : ℤ) * p) key) α ρ') (A (pkEF ((q0 : ℤ) * p) key))} := by
    have := prob_ge_of_avg KD (fun key => succOf (encDist (pkEF ((q0 : ℤ) * p) key) α ρ')
      (A (pkEF ((q0 : ℤ) * p) key))) (fun _ => probTrue_nonneg _) (fun _ => probTrue_le_one _)
      (by positivity) hgood
    have e : (1 : ℝ) / 2 + ε / 8 + ε / 8 = 1 / 2 + ε / 2 / 2 := by ring
    rw [e]; exact this
  -- Markov
  have hunit : IsUnit ((p : ℕ) : ZMod ((q0 : ℤ).toNat)) := by
    show IsUnit ((p : ℕ) : ZMod q0)
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd
  have hε : ∀ off : Input β α → ℤ,
      PairwiseIndep (qhash (q := (q0 : ℤ).toNat) off) (epsQ β α γ lam) := by
    intro off
    exact pairwise_q0 (q := q0) hp0 (by omega) hα hq off
  have hR2 : 2 * 2 ^ ρ < p := by omega
  have hMk := prob_keyTV_gt_le (α := α) (β := β) ((q0 : ℕ) : ℤ) hR2 hunit hε ht
  rw [← iid_key_eq] at hMk
  have hMk' : prob KD {key | t < keyTV (α := α) p (q0 : ℤ) key} ≤ mkEF β α γ η lam t := by
    refine hMk.trans ?_
    unfold mkEF
    have hq2 : ((q0 : ℤ).toNat : ℝ) ≤ 2 ^ (γ - η + 1) := by
      rw [Int.toNat_natCast]; exact_mod_cast q0_lt hlo hq hηγ hη
    gcongr
  have hgk : ε / 2 - mkEF β α γ η lam t ≤
      prob KD {key | goodKey p ρ' α q0 A t (ε / 8) (ε / 8) key} := by
    have hsub : {key | 1 / 2 + ε / 8 + ε / 8 ≤
        succOf (encDist (pkEF ((q0 : ℤ) * p) key) α ρ') (A (pkEF ((q0 : ℤ) * p) key))} \
        {key | t < keyTV (α := α) p (q0 : ℤ) key} ⊆
        {key | goodKey p ρ' α q0 A t (ε / 8) (ε / 8) key} := by
      intro key hk
      simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at hk
      exact ⟨hk.2, hk.1⟩
    have := (prob_diff_ge KD _ _).trans (prob_mono KD hsub)
    linarith
  have hrun := runEF_succ_ge (L := L) (γ := γ) A hpodd hlo hhi h4 hodd hq0γ hn2 hf2 htδ
    (by positivity) (by positivity) (by linarith) herr (hpz.trans hpzq)
    (n := n) (fuel := fuel) (k := k) (ρ' := ρ') (α := α) (t := t) (δ := ε / 8) (ηA := ε / 8)
  refine le_trans ?_ hrun
  unfold sEF
  set X := ε / 2 - mkEF β α γ η lam t
  by_cases hX : X < 0
  · refine le_trans ?_ (mul_nonneg (prob_nonneg _ _) (mul_nonneg (hpz.trans hpzq) herr'))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg herr' hpz) hX.le
  push Not at hX
  have e1 : errB n fuel k ε = (2 * n + 3 * fuel) * (1 - 2 * (ε / 8) ^ 2) ^ k := rfl
  rw [← e1]
  calc (1 - errB n fuel k ε) * pzEF ρ M * X
      ≤ (1 - errB n fuel k ε) * (7 / 18 - (2 * 2 ^ ρ + 4) / (q0 : ℝ)) *
          prob KD {key | goodKey p ρ' α q0 A t (ε / 8) (ε / 8) key} :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpzq herr') hgk hX
          (mul_nonneg herr' (hpz.trans hpzq))
    _ = _ := by ring

/-! ### Theorem 4.1 -/

/-- **[CMNT11, Theorem 4.1]** (with explicit constants): if `A` has advantage `ε` against the
quadratic-key variant, then `B` (`solverEF`) solves the `(ρ, η, γ)`-error-free approximate-GCD
problem (Definition 4.2) with `nSamplesEF β L T` samples with probability at least
`max(0, ε − bad)·(1 − (1 − s₀)^T − T·β₀^L)`. -/
theorem theorem_4_1 {γ ρ η lam α ρ' n fuel k L T M : ℕ} (A : PublicKey β → ℤ → PMF (ZMod 2))
    (hη : 2 ≤ η) (hk3 : 3 ≤ γ - η) (hηγ : η ≤ γ) (h4 : 4 * 2 ^ ρ < 2 ^ (η - 1))
    (hlam : 2 ≤ lam) (hα : α ≤ lam) (hpos : 0 < (2 : ℝ) ^ (γ - η) / (γ - η : ℕ) - 2 ^ lam)
    (hM : 0 < M) (hn2 : 2 * γ < n) (hf2 : γ < fuel) {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t)
    (htδ : 2 * t + (cD1 β α ρ : ℝ) / (rCount ρ' : ℝ) ≤ ε / 8)
    (herr : errB n fuel k ε ≤ 1) (hpz : 0 ≤ pzEF ρ M)
    (hA : ε ≤ attackAdvEF γ ρ η lam α ρ' A) :
    max 0 (ε - badHi γ η lam M) *
        (1 - (1 - sEF β α γ η lam ρ M n fuel k ε t) ^ T - T * betaEF ρ η M ^ L) ≤
      efSearchAdv γ ρ η lam (nSamplesEF β L T) (solverEF η ρ ρ' α n fuel k L T A) := by
  set W := 1 - (1 - sEF β α γ η lam ρ M n fuel k ε t) ^ T - T * betaEF ρ η M ^ L
  by_cases hW : W < 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hW.le).trans (probTrue_nonneg _)
  push Not at hW
  have hε1 : ε ≤ 1 := by
    have := probTrue_le_one (attackExpEF γ ρ η lam α ρ' A); unfold attackAdvEF at hA; linarith
  -- the pairs `(p, q_0)`
  set PQ : PMF (ℕ × ℕ) := (primeDist η).bind fun p => (q0Dist γ lam p).map fun q0 => (p, q0)
  set G : ℕ × ℕ → PMF Bool := fun pq => (iid (iid (sampEF pq.1 ρ pq.2) 2) β).bind fun key =>
    (uniform (ZMod 2)).bind fun m => (encDist (pkEF ((pq.2 : ℤ) * pq.1) key) α ρ' m).bind
      fun c => (A (pkEF ((pq.2 : ℤ) * pq.1) key) c).map fun a => decide (a = m)
  have hAexp : attackExpEF γ ρ η lam α ρ' A = PQ.bind G := by
    simp only [attackExpEF, PQ, G, PMF.bind_bind, PMF.bind_map]; rfl
  set g : ℕ × ℕ → ℝ := fun pq => probTrue (G pq)
  have hAvg : 1 / 2 + ε ≤ ∑' pq, (PQ pq).toReal * g pq := by
    have := probTrue_bind PQ G
    unfold attackAdvEF at hA
    rw [hAexp, this] at hA; linarith
  have hP := prob_ge_of_avg PQ g (fun _ => probTrue_nonneg _) (fun _ => probTrue_le_one _) hε0 hAvg
  -- the bad moduli
  have hbad : prob PQ {pq | pq.1 ∣ pq.2 ∨ pq.2 < M} ≤ badHi γ η lam M := by
    have hb0 : 0 ≤ badHi γ η lam M := by unfold badHi; positivity
    have := prob_bind_le_add (primeDist η) (fun p => (q0Dist γ lam p).map fun q0 => (p, q0))
      {pq | pq.1 ∣ pq.2 ∨ pq.2 < M} (primeDist η).supportᶜ hb0 fun p hp => by
        rw [Set.notMem_compl_iff] at hp
        obtain ⟨⟨hlo, hhi⟩, hpp⟩ := mem_support_primeDist hη hp
        rw [prob_map]
        refine (prob_q0_bad_le hpp.pos hhi hηγ hk3 hpos M).trans ?_
        unfold badHi
        refine div_le_div_of_nonneg_right ?_ hpos.le
        have : 2 ^ γ / (p * p) ≤ 2 ^ γ / (2 ^ (η - 1) * 2 ^ (η - 1)) :=
          Nat.div_le_div_left (Nat.mul_le_mul hlo hlo) (by positivity)
        exact_mod_cast (by omega : 2 ^ γ / (p * p) + 1 + M ≤
          2 ^ γ / (2 ^ (η - 1) * 2 ^ (η - 1)) + 1 + M)
    have hz : prob (primeDist η) (primeDist η).supportᶜ = 0 := by
      unfold prob
      rw [(_root_.PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr disjoint_compl_right]
      rfl
    rw [hz, zero_add] at this
    exact this
  set Good : Set (ℕ × ℕ) := {pq | 1 / 2 + ε / 2 ≤ g pq ∧ ¬ (pq.1 ∣ pq.2 ∨ pq.2 < M)}
  have hG : max 0 (ε - badHi γ η lam M) ≤ prob PQ Good := by
    refine max_le (prob_nonneg _ _) ?_
    have hsub : {pq | 1 / 2 + ε / 2 ≤ g pq} \ {pq | pq.1 ∣ pq.2 ∨ pq.2 < M} ⊆ Good := by
      intro pq h; exact ⟨h.1, h.2⟩
    have := (prob_diff_ge PQ _ _).trans (prob_mono PQ hsub)
    linarith
  -- the solver's experiment
  have hBexp : efSearchExp γ ρ η lam (nSamplesEF β L T) (solverEF η ρ ρ' α n fuel k L T A) =
      PQ.bind fun pq => (iid (sampEF pq.1 ρ pq.2) (nSamplesEF β L T)).bind fun xs =>
        (solverEF η ρ ρ' α n fuel k L T A ((pq.2 : ℤ) * pq.1) xs).map fun p' =>
          decide (p' = pq.1) := by
    simp only [efSearchExp, PQ, PMF.bind_bind, PMF.bind_map]; rfl
  unfold efSearchAdv
  rw [hBexp, probTrue_eq_prob]
  refine (mul_le_mul_of_nonneg_right hG hW).trans ?_
  refine prob_bind_ge_mul _ _ _ _ hW fun pq hpq hsupp => ?_
  obtain ⟨hgpq, hnb⟩ := hpq
  push Not at hnb
  obtain ⟨hdvd, hMq⟩ := hnb
  rw [PMF.mem_support_bind_iff] at hsupp
  obtain ⟨p, hps, hpq'⟩ := hsupp
  rw [PMF.support_map] at hpq'
  obtain ⟨q0, hq0s, rfl⟩ := hpq'
  obtain ⟨⟨hlo, hhi⟩, hpp⟩ := mem_support_primeDist hη hps
  have hcard := card_q0Set_ge (lam := lam) hpp.pos hhi hηγ hk3
  have hne : (q0Set γ lam p).Nonempty := by
    rw [← card_pos]; exact_mod_cast hpos.trans_le hcard
  have hq : q0 ∈ q0Set γ lam p := mem_support_unifFinset hne hq0s
  haveI : NeZero q0 := ⟨(pos_of_mem_q0Set hq).ne'⟩
  have h4p : 4 * 2 ^ ρ < p := lt_of_lt_of_le h4 hlo
  have hpodd : Odd p := hpp.odd_of_ne_two (by
    have : 4 * 1 ≤ 4 * 2 ^ ρ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega)
  simp only at hdvd hMq hgpq
  have hgood : 1 / 2 + ε / 2 ≤ ∑' key, ((iid (iid (sampEF p ρ q0) 2) β) key).toReal *
      succOf (encDist (pkEF ((q0 : ℤ) * p) key) α ρ') (A (pkEF ((q0 : ℤ) * p) key)) := by
    refine hgpq.trans (le_of_eq ?_)
    exact probTrue_bind _ _
  have hs := sEF_le (L := L) (n := n) (fuel := fuel) (k := k) (ρ' := ρ') A hpp hlo hhi h4p
    (by omega) hηγ hlam hα hq hdvd hMq hM hn2 hf2 hε0 ht htδ herr hpz hε1 hgood
  have hB := solverEF_succ_ge (T := T) A hpodd hhi hM hMq hs
  rw [← PMF.map_bind, prob_map]
  refine hB.trans (prob_mono _ fun x hx => ?_)
  simp only [Set.mem_singleton_iff] at hx
  simp [hx]

end FheSchemes.DGHV.CMNT11
