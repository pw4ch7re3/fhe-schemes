/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.L12Solver

/-!
# [CLT13, Lemma 12]: the 1-decisional problem is as hard as the search problem

"**Lemma 12.** The `(ρ, η, γ)`-Error-Free-1-decisional-Approximate-GCD problem is hard if the
`(ρ, η, γ)`-Error-Free-Approximate-GCD problem is hard." ([CLT13, App. C]; the proof there is
"similar to the proof of [DGHV10, Theorem 4.2]".)

We prove it for the variant of the key distribution fixed by Lemma 11 (`pqDistQ`: `p` an
`η`-bit prime, `q_0` a uniform `2^{λ²}`-rough integer in `(0, Q)`, independent of `p`):

* `efSearchExpQ`, `efSearchAdvQ`: the error-free approximate-GCD search experiment with
  `(p, q_0) ← pqDistQ η 1 Q λ` and samples `x_i ← D_{ρ_s}(p, q_0)`;
* `solverL12`: `T` independent runs of `runL12` on blocks of fresh samples;
* `lemma_12`: if `A_1` has advantage `ε`, then for one of the two orientations of its guess,
  `efSearchAdvQ(B) ≥ max(0, ε − M/#R)·(1 − (1 − s₀)^T − T·β₀^L)`.

Differences from the paper's sketch, all forced by the details:

* **noise gap** ([CLT14, §6, fn. 6]): the reduction simulates `A_1`'s oracle with search
  samples of noise `ρ_s` and must hide them in the decisional noise `ρ`; this is hypothesis
  `htδ`, `(N + 1)(t + 4(2^{ρ_s} + 2β·2^{ρ_s})/(2^{ρ+1} − 1)) ≤ ε/4`, i.e.
  `ρ ≳ ρ_s + log(β N/ε)`. The paper uses one `ρ` for both problems, which does not work;
* the orientation of `A_1`'s guess (whether it outputs `1` more often on `b = 1` or on `b = 0`)
  is a bit of advice (`∃ flip`), since Definition 3's advantage is an absolute value;
* the `q_0 < M` are excluded (`M/#R`), and each candidate is checked (`checkB`).
-/

namespace FheSchemes.BatchDGHV.L12

open PMF Finset ApproxGCD FheSchemes.DGHV FheSchemes.DGHV.CMNT11 BinaryGCD OComp

variable {β N : ℕ} {σ : Type*}

/-! ### The search problem and the solver -/

/-- **Definition** (error-free approximate-GCD search, [CMNT11, Def. 4.2], with `(p, q_0)` drawn
as in `pqDistQ η 1 Q λ`). -/
noncomputable def efSearchExpQ (η Q lam ρs k : ℕ) (B : ℤ → (Fin k → ℤ) → PMF ℕ) : PMF Bool :=
  (pqDistQ η 1 Q lam).bind fun x => (iid (sampEF (x.1 0) ρs x.2) k).bind fun xs =>
    (B ((x.2 : ℤ) * x.1 0) xs).map fun p' => decide (p' = x.1 0)

/-- **Definition** (success probability of a solver). -/
noncomputable def efSearchAdvQ (η Q lam ρs k : ℕ) (B : ℤ → (Fin k → ℤ) → PMF ℕ) : ℝ :=
  probTrue (efSearchExpQ η Q lam ρs k B)

/-- **Algorithm** (the solver `B` of Lemma 12): `T` runs on fresh blocks, first accepted
candidate. -/
noncomputable def solverL12 (η ρs ρ n fuel k L T : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool)
    (x0 : ℤ) (xs : Fin (nSamplesEF β L T) → ℤ) : PMF ℕ :=
  (tryRuns (runL12 (β := β) η ρs ρ n fuel k A flip x0 (L := L)) T (reshapeEF T xs)).map
    fun o => (o.getD 0).toNat

/-! ### Explicit constants -/

/-- The Learn-LSB error bound of one run with `η_A = ε/4`. -/
noncomputable def errL12 (n fuel k : ℕ) (ε : ℝ) : ℝ :=
  (2 * n + 3 * fuel) * (1 - 2 * (ε / 4) ^ 2) ^ k

/-- The Markov bound on a bad pool (`prob_badPool_le`, `q_0 < Q`). -/
noncomputable def mkL12 (β Q : ℕ) (t : ℝ) : ℝ := (1 / 2) * √(Q / 2 ^ (β * 2)) / t

/-- **The success bound `s₀` of one run** on a good `(p, q_0)`. -/
noncomputable def sL12 (β Q ρs M n fuel k : ℕ) (ε t : ℝ) : ℝ :=
  (1 - mkL12 β Q t) * (pzEF ρs M * (1 - errL12 n fuel k ε))

/-! ### One `(p, q_0)` -/

lemma odd_of_etaPrimes {η ρs p : ℕ} (hp : p ∈ etaPrimes η) (h4 : 4 * 2 ^ ρs < p) : Odd p :=
  (mem_etaPrimes.mp hp).2.odd_of_ne_two (by
    have : 4 * 1 ≤ 4 * 2 ^ ρs := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega)

/-- **`T` runs of `B` output `p` with probability `≥ 1 − (1 − s)^T − T·β₀^L`** for a fixed
`(p, q_0)`, if one run succeeds with probability `≥ s`. -/
theorem solverL12_succ_ge {η ρs ρ n fuel k L T p : ℕ} (A : EFDecAdversary 1 N σ) (flip : Bool)
    (hp : Odd p) (hhi : p < 2 ^ η) {q0 : ℕ} [NeZero q0] {M : ℕ} (hM : 0 < M) (hMq : M ≤ q0)
    {s : ℝ}
    (hs : s ≤ prob ((blkEF (sampEF p ρs q0) β L).bind
      (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p))) {some (p : ℤ)}) :
    1 - (1 - s) ^ T - T * betaEF ρs η M ^ L ≤
      prob ((iid (sampEF p ρs q0) (nSamplesEF β L T)).bind
        (solverL12 η ρs ρ n fuel k L T A flip ((q0 : ℤ) * p))) {p} := by
  set D := blkEF (sampEF p ρs q0) β L
  set run := runL12 (β := β) η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (L := L)
  have e : (iid (sampEF p ρs q0) (nSamplesEF β L T)).bind
      (solverL12 η ρs ρ n fuel k L T A flip ((q0 : ℤ) * p)) =
      ((iid D T).bind (tryRuns run T)).map fun o => (o.getD 0).toNat := by
    have h := iid_map_reshapeEF (β := β) (L := L) (xEF p ρs (n := (q0 : ℤ).toNat)) T
    rw [← sampEF_eq] at h
    rw [← h, PMF.bind_map, PMF.map_bind]; rfl
  rw [e, prob_map]
  have hsub : ({some (p : ℤ)} : Set (Option ℤ)) ⊆ (fun o : Option ℤ => (o.getD 0).toNat) ⁻¹' {p} := by
    intro o ho; simp only [Set.mem_singleton_iff] at ho; subst ho; simp
  refine le_trans ?_ (prob_mono _ hsub)
  have hq : ((q0 : ℤ).toNat : ℝ) = q0 := by simp
  have hβ : betaEF ρs η ((q0 : ℤ).toNat : ℝ) ^ L ≤ betaEF ρs η M ^ L := by
    rw [hq]
    refine pow_le_pow_left₀ (by unfold betaEF; positivity) ?_ _
    unfold betaEF
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (2 ^ (ρs + 2) + 1) / (q0 : ℝ) ≤ (2 ^ (ρs + 2) + 1) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM' (by exact_mod_cast hMq)
    linarith
  have hf := (runL12_wrong_le (ρ := ρ) (n := n) (fuel := fuel) (k := k) (L := L) (β := β) A flip
    hp hhi (q0 := (q0 : ℤ)) ((q0 : ℤ) * p)).trans hβ
  have hp1 := prob_le_one (D.bind run) {some (p : ℤ)}
  have hm1 : max s 0 ≤ 1 := max_le (hs.trans hp1) zero_le_one
  have herr := tryRuns_err D run (p : ℤ) (s := max s 0) (max_le hs (prob_nonneg _ _)) hf
    (le_max_right _ _) hm1 T
  have hc : ({o | o ≠ some (p : ℤ)} : Set (Option ℤ)) = {some (p : ℤ)}ᶜ := rfl
  rw [hc, prob_compl] at herr
  have hpow : (1 - max s 0) ^ T ≤ (1 - s) ^ T :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left s 0]) _
  linarith

/-- **One run succeeds with probability `≥ s₀`** for an `η`-bit prime `p` and an admissible
`q_0 ≥ M` on which `A_1`'s (oriented) bit guess succeeds with probability `≥ 1/2 + ε/2`. -/
theorem sL12_le {η ρs ρ n fuel k L p γ Q lam M : ℕ} (A : EFDecAdversary 1 N σ) (flip : Bool)
    (hp : p ∈ etaPrimes η) (h4 : 4 * 2 ^ ρs < p) (hη : η ≤ lam ^ 2)
    {q0 : ℕ} (hq : q0 ∈ roughQ Q lam) (hM : 0 < M) (hMq : M ≤ q0) (hQ : Q ≤ 2 ^ γ)
    (hn2 : 2 * γ < n) (hf2 : γ < fuel) {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t)
    (htδ : (N + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ ε / 4)
    (herr : errL12 n fuel k ε ≤ 1) (hpz : 0 ≤ pzEF ρs M)
    (hsucc : 1 / 2 + ε / 2 ≤ succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p))) :
    sL12 β Q ρs M n fuel k ε t ≤
      prob ((blkEF (sampEF p ρs q0) β L).bind (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p)))
        {some (p : ℤ)} := by
  obtain ⟨hqQ, hq0, hrough⟩ := by simpa [roughQ] using hq
  haveI : NeZero q0 := ⟨hq0.ne'⟩
  obtain ⟨⟨hlo, hhi⟩, -⟩ := mem_etaPrimes.mp hp
  have hpodd := odd_of_etaPrimes hp h4
  have hpow : 2 ^ η ≤ 2 ^ (lam ^ 2) := Nat.pow_le_pow_right two_pos hη
  have h1 : 1 ≤ 2 ^ ρs := Nat.one_le_two_pow
  have hodd : Odd q0 := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ q0 := Nat.dvd_of_mod_eq_zero (by omega)
    have := hrough 2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hq0.ne'⟩)
    omega
  have hm : CRTModuli (mods q0 (fun _ : Fin 1 => p)) :=
    crtModuli_of_primeTuples hη ⟨hq0, hrough⟩
      (mem_primeTuples.2 ⟨fun _ => hp, fun a b _ => Subsingleton.elim a b⟩)
  have hq0γ : q0 ≤ 2 ^ γ := by omega
  have herr' : 0 ≤ 1 - errL12 n fuel k ε := by linarith
  have hpzq : pzEF ρs M ≤ 7 / 18 - (2 * 2 ^ ρs + 4) / (q0 : ℝ) := by
    unfold pzEF
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (2 * 2 ^ ρs + 4) / (q0 : ℝ) ≤ (2 * 2 ^ ρs + 4) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM' (by exact_mod_cast hMq)
    linarith
  have hrun := runL12_succ_ge (L := L) (γ := γ) A flip hpodd hlo hhi h4 hodd hm hq0γ hn2 hf2
    htδ (by positivity) (by linarith) (by linarith) herr (hpz.trans hpzq)
    (n := n) (fuel := fuel) (k := k) (ηA := ε / 4) (δ := ε / 4)
  refine le_trans ?_ hrun
  -- Markov over the pool
  set KD := iid (iid (sampEF p ρs q0) 2) β
  have hR2 : 2 * 2 ^ ρs < p := by omega
  have hbad := prob_badPool_le (β := β) hR2 q0 ht
  have hbad' : prob KD {key | ¬ goodPool p q0 t key} ≤ mkL12 β Q t := by
    refine hbad.trans ?_
    unfold mkL12
    have : (q0 : ℝ) ≤ Q := by exact_mod_cast hqQ.le
    gcongr
  have hgood : 1 - mkL12 β Q t ≤ prob KD {key | goodPool p q0 t key} := by
    have hc : {key : Fin β → Fin 2 → ℤ | ¬ goodPool p q0 t key} =
        {key | goodPool p q0 t key}ᶜ := rfl
    rw [hc, prob_compl] at hbad'
    linarith
  unfold sL12
  set X := 1 - mkL12 β Q t
  by_cases hX : X < 0
  · refine le_trans ?_ (mul_nonneg (prob_nonneg _ _) (mul_nonneg (hpz.trans hpzq) herr'))
    exact mul_nonpos_of_nonpos_of_nonneg hX.le (mul_nonneg hpz herr')
  push Not at hX
  exact mul_le_mul hgood (mul_le_mul_of_nonneg_right hpzq herr') (mul_nonneg hpz herr')
    (prob_nonneg _ _)

/-! ### Averaging over `(p, q_0)` -/

/-- The success of `A_1`'s oriented bit guess on `(p, q_0)`. -/
noncomputable def succPQ (ρ : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x : (Fin 1 → ℕ) × ℕ) :
    ℝ :=
  succOf (realView ρ x.2 (x.1 0) A) (guessBit A flip ((x.2 : ℤ) * x.1 0))

/-- `Pr[A_1 → 1]` on `(p, q_0)` with secret bit `b`. -/
noncomputable def ePQ (ρ : ℕ) (A : EFDecAdversary 1 N σ) (b : Bool) (x : (Fin 1 → ℕ) × ℕ) : ℝ :=
  probTrue (expBody ρ A (vSecret 1 b) x)

lemma succPQ_eq (ρ : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x : (Fin 1 → ℕ) × ℕ) :
    succPQ ρ A flip x =
      1 / 2 + (if flip then -1 else 1) * (ePQ ρ A true x - ePQ ρ A false x) := by
  obtain ⟨P1, q0⟩ := x
  have hx : ((P1, q0) : (Fin 1 → ℕ) × ℕ) = ((fun _ => P1 0), q0) := by
    congr 1; funext i; rw [Subsingleton.elim i 0]
  simp only [succPQ, ePQ]
  rw [hx, probTrue_expBody_true, probTrue_expBody_false, succOf_guessBit]
  ring

/-- **The oriented guess has average success `1/2 + |Adv|`** for the right orientation. -/
theorem exists_flip_avg (D : PMF ((Fin 1 → ℕ) × ℕ)) (ρ : ℕ) (A : EFDecAdversary 1 N σ) :
    ∃ flip : Bool, 1 / 2 + efDecAdvD D ρ A ≤ ∑' x, (D x).toReal * succPQ ρ A flip x := by
  have hE : ∀ b, probTrue (efDecExpD D ρ A b) = ∑' x, (D x).toReal * ePQ ρ A b x := fun b => by
    rw [efDecExpD, efDecExpV_eq, probTrue_bind]; rfl
  have hsum : Summable fun x => (D x).toReal :=
    ENNReal.summable_toReal (by rw [D.tsum_coe]; simp)
  have htot : ∑' x, (D x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top D x), D.tsum_coe, ENNReal.toReal_one]
  have hs : ∀ b, Summable fun x => (D x).toReal * ePQ ρ A b x := fun b =>
    hsum.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (probTrue_nonneg _))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (probTrue_le_one _))
  have havg : ∀ flip : Bool, ∑' x, (D x).toReal * succPQ ρ A flip x =
      1 / 2 + (if flip then -1 else 1) *
        (probTrue (efDecExpD D ρ A true) - probTrue (efDecExpD D ρ A false)) := by
    intro flip
    set c : ℝ := if flip then -1 else 1
    have e : (fun x => (D x).toReal * succPQ ρ A flip x) = fun x =>
        (1 / 2 * (D x).toReal + c * ((D x).toReal * ePQ ρ A true x)) -
          c * ((D x).toReal * ePQ ρ A false x) := by
      funext x; rw [succPQ_eq]; ring
    rw [e, ((hsum.mul_left _).add ((hs true).mul_left c)).tsum_sub ((hs false).mul_left c),
      (hsum.mul_left _).tsum_add ((hs true).mul_left c), tsum_mul_left, tsum_mul_left,
      tsum_mul_left, htot, hE, hE]
    ring
  unfold efDecAdvD
  set E0 := probTrue (efDecExpD D ρ A false)
  set E1 := probTrue (efDecExpD D ρ A true)
  by_cases h : E1 < E0
  · refine ⟨true, ?_⟩
    rw [havg]
    simp only [if_true]
    rw [abs_of_pos (by linarith)]; linarith
  · refine ⟨false, ?_⟩
    rw [havg]
    simp only [Bool.false_eq_true, if_false]
    rw [abs_of_nonpos (by linarith)]; linarith

/-! ### Lemma 12 -/

/-- **[CLT13, Lemma 12]** (KLYC13-style `q_0`, with the noise gap of [CLT14, §6] and explicit
constants): if `A_1` has advantage `≥ ε` against the `(ρ, η)`-error-free 1-decisional
approximate-GCD problem with `(p, q_0) ← pqDistQ η 1 Q λ` (Definition 3), then for one
orientation of its guess, `B` (`solverL12`) solves the error-free approximate-GCD search problem
with noise `ρ_s` and the same `(p, q_0)` from `nSamplesEF β L T` samples with probability at least
`max(0, ε − M/#R)·(1 − (1 − s₀)^T − T·β₀^L)`, `R = roughQ Q λ`. -/
theorem lemma_12 {η Q lam ρs ρ γ n fuel k L T M : ℕ} (A : EFDecAdversary 1 N σ)
    (hη : η ≤ lam ^ 2) (h4 : 4 * 2 ^ ρs < 2 ^ (η - 1)) (hQ1 : 1 < Q) (hQ : Q ≤ 2 ^ γ)
    (hn2 : 2 * γ < n) (hf2 : γ < fuel) (hM : 0 < M) {ε t : ℝ} (hε0 : 0 < ε) (ht : 0 < t)
    (htδ : (N + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ ε / 4)
    (herr : errL12 n fuel k ε ≤ 1) (hpz : 0 ≤ pzEF ρs M)
    (hA : ε ≤ efDecAdvD (pqDistQ η 1 Q lam) ρ A) :
    ∃ flip : Bool, max 0 (ε - M / #(roughQ Q lam)) *
        (1 - (1 - sL12 β Q ρs M n fuel k ε t) ^ T - T * betaEF ρs η M ^ L) ≤
      efSearchAdvQ η Q lam ρs (nSamplesEF β L T) (solverL12 η ρs ρ n fuel k L T A flip) := by
  set P := pqDistQ η 1 Q lam
  obtain ⟨flip, havg⟩ := exists_flip_avg P ρ A
  refine ⟨flip, ?_⟩
  set W := 1 - (1 - sL12 β Q ρs M n fuel k ε t) ^ T - T * betaEF ρs η M ^ L
  by_cases hW : W < 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hW.le).trans (probTrue_nonneg _)
  push Not at hW
  have hε1 : ε ≤ 1 := by
    have a0 := probTrue_nonneg (efDecExpD P ρ A false)
    have a1 := probTrue_le_one (efDecExpD P ρ A false)
    have b0 := probTrue_nonneg (efDecExpD P ρ A true)
    have b1 := probTrue_le_one (efDecExpD P ρ A true)
    have : efDecAdvD P ρ A ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hP := prob_ge_of_avg P (succPQ ρ A flip) (fun _ => probTrue_nonneg _)
    (fun _ => probTrue_le_one _) hε0 (by linarith)
  -- the small `q_0`
  have hR1 : 1 ∈ roughQ Q lam := by
    simp only [roughQ, mem_filter, mem_range]
    refine ⟨hQ1, one_pos, fun l hl => ?_⟩
    simp at hl
  have hRne : (roughQ Q lam).Nonempty := ⟨1, hR1⟩
  have hbad : prob P {x | x.2 < M} ≤ M / #(roughQ Q lam) := by
    have hb0 : (0 : ℝ) ≤ M / #(roughQ Q lam) := by positivity
    have := prob_bind_le_add (unifFinset (primeTuples η 1) fun _ => 2)
      (fun p => (unifFinset (roughQ Q lam) 1).map fun q0 => (p, q0)) {x | x.2 < M} ∅ hb0
      fun p _ => by
        rw [prob_map]
        have e : ((fun q0 => (p, q0)) ⁻¹' {x : (Fin 1 → ℕ) × ℕ | x.2 < M}) = {q0 | q0 < M} := rfl
        rw [e, prob_unifFinset _ _ hRne]
        have hc : #((roughQ Q lam).filter (· ∈ {q0 : ℕ | q0 < M})) ≤ M := by
          refine (card_le_card fun q hq => ?_).trans_eq (card_range M)
          simp only [mem_filter, Set.mem_setOf_eq] at hq
          exact mem_range.mpr hq.2
        have hRpos : (0 : ℝ) < #(roughQ Q lam) := by exact_mod_cast hRne.card_pos
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hRpos.le
    have h0 : prob (unifFinset (primeTuples η 1) fun _ => 2) ∅ = 0 := by simp [prob]
    rw [h0, zero_add] at this
    exact this
  set Good : Set ((Fin 1 → ℕ) × ℕ) := {x | 1 / 2 + ε / 2 ≤ succPQ ρ A flip x ∧ ¬ x.2 < M}
  have hG : max 0 (ε - M / #(roughQ Q lam)) ≤ prob P Good := by
    refine max_le (prob_nonneg _ _) ?_
    have hsub : {x | 1 / 2 + ε / 2 ≤ succPQ ρ A flip x} \ {x : (Fin 1 → ℕ) × ℕ | x.2 < M} ⊆
        Good := fun x h => ⟨h.1, h.2⟩
    have := (prob_diff_ge P _ _).trans (prob_mono P hsub)
    linarith
  -- the solver's experiment
  unfold efSearchAdvQ efSearchExpQ
  rw [probTrue_eq_prob]
  refine (mul_le_mul_of_nonneg_right hG hW).trans ?_
  refine prob_bind_ge_mul _ _ _ _ hW fun x hx hsupp => ?_
  obtain ⟨hgx, hMx⟩ := hx
  push Not at hMx
  -- the support of `pqDistQ`
  have hη2 : 2 ≤ η := by
    by_contra h
    have : η - 1 = 0 := by omega
    rw [this] at h4
    have : 1 ≤ 2 ^ ρs := Nat.one_le_two_pow
    omega
  obtain ⟨p0, hp0⟩ := etaPrimes_nonempty hη2
  have hTne : (primeTuples η 1).Nonempty :=
    ⟨fun _ => p0, mem_primeTuples.2 ⟨fun _ => hp0, fun a b _ => Subsingleton.elim a b⟩⟩
  simp only [P] at hsupp
  unfold pqDistQ at hsupp
  rw [PMF.mem_support_bind_iff] at hsupp
  obtain ⟨P1, hP1s, hx'⟩ := hsupp
  rw [PMF.support_map] at hx'
  obtain ⟨q0, hq0s, rfl⟩ := hx'
  have hP1 := mem_support_unifFinset hTne hP1s
  have hq := mem_support_unifFinset hRne hq0s
  have hp : P1 0 ∈ etaPrimes η := (mem_primeTuples.1 hP1).1 0
  obtain ⟨⟨hlo, hhi⟩, -⟩ := mem_etaPrimes.mp hp
  have h4p : 4 * 2 ^ ρs < P1 0 := lt_of_lt_of_le h4 hlo
  have hq0 : 0 < q0 := by
    have := hq; simp only [roughQ, mem_filter] at this; exact this.2.1
  haveI : NeZero q0 := ⟨hq0.ne'⟩
  simp only at hgx hMx
  have hs := sL12_le (L := L) (n := n) (fuel := fuel) (k := k) (ρ := ρ) (β := β) A flip hp h4p hη
    hq hM hMx hQ hn2 hf2 hε0 hε1 ht htδ herr hpz hgx
  have hB := solverL12_succ_ge (T := T) A flip (odd_of_etaPrimes hp h4p) hhi hM hMx hs
  rw [← PMF.map_bind, prob_map]
  refine hB.trans (prob_mono _ fun y hy => ?_)
  simp only [Set.mem_singleton_iff] at hy
  simp [hy]

end FheSchemes.BatchDGHV.L12
