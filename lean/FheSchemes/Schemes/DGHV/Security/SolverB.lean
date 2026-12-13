/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.Solver
import FheSchemes.Schemes.DGHV.Security.KeyLemma44
import FheSchemes.Schemes.DGHV.Security.Verify

/-!
# One run of the solver `B` ([DGHV10, §4.1, Steps 1–4])

A run of `B` on a block of fresh samples:

* `pickKey` (Step 1): "`B` draws `τ + 1` samples ... relabels so that `x_0` is the largest. It
  restarts unless `x_0` is odd": the first of `K` key attempts with odd `x_0`;
* `pairC` (Steps 3–4 on one pair `z*_1, z*_2`): binary GCD, then "the procedure will output an
  element `z̃ = 1·p + r`" — `B` checks this by the size of `z̃` (`sizeOK`), since an odd part
  `g ≥ 3` of the GCD gives `z̃ ≥ 3·2^{η−1} − R` — then reads `q_p(z*_1)` and outputs
  `⌊z*_1/q_p(z*_1)⌉`. `B` also skips pairs with `z*_i > x_0`: Lemma 4.3 only covers quotients
  `≤ q_p(x_0)` (the paper is silent on this);
* `retryC`: "If this does not happen then `B` draws two new integers and tries again";
* `runB`: the run, with Learn-LSB (`k` votes) as the oracle and the candidate checked by
  `verifyOK` on `L` fresh samples (needed to combine repeated runs, `Trials.tryRuns`).

`pairC_spec`, `retryC_correct`: if the first pair has quotients `m_1, m_2 < q_p(x_0)` with no
common odd divisor `> 1` and `2R < m_1`, an oracle erring with probability `≤ e` on the queries
makes the run miss `p` with probability `≤ (2n + 3·fuel)·e`.
-/

namespace FheSchemes.DGHV

open PMF BinaryGCD OComp ApproxGCD
open scoped Classical

/-- **Algorithm** (Step 1 with restarts): the first key attempt whose relabeled `x_0` is odd. -/
noncomputable def pickKey {τ : ℕ} : (K : ℕ) → (Fin K → Fin (τ + 1) → ℤ) → Option (PublicKey τ)
  | 0, _ => none
  | K + 1, ks => if simGood (ks 0) then some (pkOf (ks 0)) else pickKey K (Fin.tail ks)

lemma pickKey_good {τ K p : ℕ} (ks : Fin (K + 1) → Fin (τ + 1) → ℤ) (h : keyGood p (ks 0)) :
    pickKey (K + 1) ks = some (pkOf (ks 0)) := by
  simp [pickKey, simGood, h.1]

/-- The size check of Step 4: `z̃` is within `R` of an `η`-bit integer. -/
def sizeOK (η R : ℕ) (z : ℤ) : Prop := 2 ^ (η - 1) - (R : ℤ) ≤ z ∧ z ≤ 2 ^ η + R

/-- **Algorithm** (Steps 3–4 on one pair `z = (z*_1, z*_2)`). -/
noncomputable def pairC (η R n fuel : ℕ) (x0 : ℤ) (z : ℤ × ℤ) : OComp ℤ (ZMod 2) (Option ℤ) :=
  if z.1 ≤ x0 ∧ z.2 ≤ x0 then
    (bgcdC n z).bind fun t => if sizeOK η R t.1 then
      (readC R fuel (z.1, t.1)).bind fun m => .ret (some (round ((z.1 : ℚ) / (m : ℚ))))
    else .ret none
  else .ret none

/-- **Algorithm** (Step 4 with retries over the pairs). -/
noncomputable def retryC (η R n fuel : ℕ) (x0 : ℤ) :
    (K : ℕ) → (Fin K → ℤ × ℤ) → OComp ℤ (ZMod 2) (Option ℤ)
  | 0, _ => .ret none
  | K + 1, zs => (pairC η R n fuel x0 (zs 0)).bind fun o =>
      o.elim (retryC η R n fuel x0 K (Fin.tail zs)) fun c => .ret (some c)

/-- **Algorithm** (one run of `B`): key attempts `ks`, pairs `zs`, check samples `ys`; the
attacker is `A pk : ℤ → PMF (ZMod 2)`, Learn-LSB uses `k` votes and noise `ρ'`. -/
noncomputable def runB {τ : ℕ} (η ρ ρ' n fuel k : ℕ) (A : PublicKey τ → ℤ → PMF (ZMod 2))
    {K Kz L : ℕ} (blk : (Fin K → Fin (τ + 1) → ℤ) × (Fin Kz → ℤ × ℤ) × (Fin L → ℤ)) :
    PMF (Option ℤ) :=
  match pickKey K blk.1 with
  | none => PMF.pure none
  | some pk =>
    (runR (learnLSB pk ρ' (A pk) k) (retryC η (2 ^ ρ) n fuel pk.x0 Kz blk.2.1)).map fun o =>
      o.bind fun c => if verifyOK η ρ c blk.2.2 then some c else none

section Correct

variable {p R : ℕ}

/-- The good path of one pair: output `p`, queries in `GoodQ p R Q`, at most `2n + 3·fuel`
queries. -/
theorem pairC_spec (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O) {η n fuel Q : ℕ}
    (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) {x0 z₁ z₂ : ℤ} {m₁ m₂ : ℕ}
    (h₁ : Rep p R z₁ m₁) (h₂ : Rep p R z₂ m₂) (hz₁ : z₁ ≤ x0) (hz₂ : z₂ ≤ x0) (hm₁ : m₁ ≤ Q)
    (hm₂ : m₂ ≤ Q) (hQ : 1 ≤ Q) (hcop : ∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1)
    (hRm : 2 * R < m₁) (hn : Nat.size m₁ + Nat.size m₂ < n) (hf : Nat.size m₁ < fuel) :
    runD O (pairC η R n fuel x0 (z₁, z₂)) = some (p : ℤ) ∧
      GoodPath O (GoodQ p R Q) (pairC η R n fuel x0 (z₁, z₂)) ∧
      depth O (pairC η R n fuel x0 (z₁, z₂)) ≤ 2 * n + 3 * fuel := by
  have ht := zIter_one hR hO h₁ h₂ hcop hn
  set t := (zStep O)^[n] (z₁, z₂)
  have hsize : sizeOK η R t.1 := by
    obtain ⟨r, hr, hrR⟩ := ht
    obtain ⟨a, b⟩ := abs_le.mp hrR
    have : (2 : ℤ) ^ (η - 1) ≤ p := by exact_mod_cast hlo
    have : (p : ℤ) < 2 ^ η := by exact_mod_cast hhi
    constructor <;> push_cast at hr <;> linarith
  have hif : z₁ ≤ x0 ∧ z₂ ≤ x0 := ⟨hz₁, hz₂⟩
  have hbg : runD O (bgcdC n (z₁, z₂)) = t := runD_bgcdC O n (z₁, z₂)
  refine ⟨?_, ?_, ?_⟩
  · simp only [pairC, if_pos hif, runD_bind, hbg, if_pos hsize, runD_ret]
    congr 1
    have := recoverP_eq hR hO h₁ ht hf hRm
    rw [recoverP, ← runD_readC] at this
    exact this
  · simp only [pairC, if_pos hif]
    rw [goodPath_bind]
    refine ⟨goodPath_bgcdC hR hO n h₁ h₂ hm₁ hm₂, ?_⟩
    rw [hbg, if_pos hsize, goodPath_bind]
    exact ⟨goodPath_readC hR hO hQ fuel h₁ ht hm₁, trivial⟩
  · simp only [pairC, if_pos hif, depth_bind, hbg, if_pos hsize, depth_ret, add_zero,
      depth_bgcdC]
    have := depth_readC O R fuel (z₁, t.1)
    omega

/-- **One run's binary GCD succeeds on a good first pair** ([DGHV10, §4.1, Steps 3–4]). -/
theorem retryC_correct (hR : 2 * R < p) (O' : ℤ → PMF (ZMod 2)) {e : ℝ} (he : 0 ≤ e) {Q : ℕ}
    (hO' : ∀ z, GoodQ p R Q z → prob (O' z) {b | b ≠ ((qp p z : ℤ) : ZMod 2)} ≤ e)
    {η n fuel K : ℕ} (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) {x0 : ℤ}
    (zs : Fin (K + 1) → ℤ × ℤ) {m₁ m₂ : ℕ}
    (h₁ : Rep p R (zs 0).1 m₁) (h₂ : Rep p R (zs 0).2 m₂) (hz₁ : (zs 0).1 ≤ x0)
    (hz₂ : (zs 0).2 ≤ x0) (hm₁ : m₁ ≤ Q) (hm₂ : m₂ ≤ Q) (hQ : 1 ≤ Q)
    (hcop : ∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1) (hRm : 2 * R < m₁)
    (hn : Nat.size m₁ + Nat.size m₂ < n) (hf : Nat.size m₁ < fuel) :
    prob (runR O' (retryC η R n fuel x0 (K + 1) zs)) {o | o ≠ some (p : ℤ)} ≤
      (2 * n + 3 * fuel) * e := by
  set O : ℤ → ZMod 2 := fun z => ((qp p z : ℤ) : ZMod 2)
  have hO : OracleOK p R O := by
    intro q r hr
    simp only [O]
    rw [qp_mul_add (by omega) (q : ℤ) r (by
      have : 2 * |r| ≤ 2 * (R : ℤ) := by linarith
      have : 2 * (R : ℤ) < p := by exact_mod_cast hR
      linarith)]
    simp
  have hz : zs 0 = ((zs 0).1, (zs 0).2) := rfl
  obtain ⟨hrun, hgood, hdepth⟩ := pairC_spec (x0 := x0) (η := η) (n := n) (fuel := fuel) hR hO
    hlo hhi h₁ h₂ hz₁ hz₂ hm₁ hm₂ hQ hcop hRm hn hf
  rw [← hz] at hrun hgood hdepth
  have hrun' : runD O (retryC η R n fuel x0 (K + 1) zs) = some (p : ℤ) := by
    simp only [retryC, runD_bind, hrun, Option.elim, runD_ret]
  have hgood' : GoodPath O (GoodQ p R Q) (retryC η R n fuel x0 (K + 1) zs) := by
    simp only [retryC]
    rw [goodPath_bind, hrun]
    exact ⟨hgood, trivial⟩
  have hdepth' : depth O (retryC η R n fuel x0 (K + 1) zs) ≤ 2 * n + 3 * fuel := by
    simp only [retryC, depth_bind, hrun, Option.elim, depth_ret, add_zero]
    exact hdepth
  have := runR_err O O' (GoodQ p R Q) he (fun z hz => hO' z hz) _ hgood'
  rw [hrun'] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ he)
  exact_mod_cast hdepth'

end Correct

/-- Lemma 4.3's hypothesis on the subset-sum distance, from real-number bounds. -/
lemma tv_hyp_of_real {τ ρ ρ' : ℕ} {q0 : ℤ} [NeZero q0.toNat] (hq0 : 0 < q0) {q : Fin τ → ℤ}
    {σ δ : ℝ} (hσ : sigTV q0 q ≤ σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ δ) :
    2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
      ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) ≤ ENNReal.ofReal δ := by
  have htv : tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) ≤ ENNReal.ofReal σ := by
    have h1 : tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _)
    rw [← ENNReal.ofReal_toReal h1]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold sigTV at hσ; rwa [dif_pos hq0] at hσ
  have hσ0 : 0 ≤ σ := (sigTV_nonneg q0 q).trans hσ
  have hM : (0 : ℝ) < rCount ρ' := by
    have : 0 < rCount ρ' := by simp [rCount]
    exact_mod_cast this
  have hdiv : ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) =
      ENNReal.ofReal (((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ℝ) / (rCount ρ' : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hdiv]
  calc 2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ENNReal.ofReal (((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ℝ) / (rCount ρ' : ℝ))
      ≤ ENNReal.ofReal (2 * σ) +
        ENNReal.ofReal (((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ℝ) / (rCount ρ' : ℝ)) := by
        gcongr
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        gcongr
    _ = ENNReal.ofReal (2 * σ + ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ℝ) / (rCount ρ' : ℝ)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hσδ

/-- **One run of `B` recovers `p`** ([DGHV10, §4.1 and §4.1.1]) when the first key attempt is a
KeyGen key (`keyGood`) under which `A` guesses with probability `≥ 1/2 + η_A + δ` and Lemma 4.4's
distance is `≤ σ`, and the first pair has quotients `2^{ρ+1} < m_1`, `m_1, m_2 < q_p(x_0)` with
no common odd divisor `> 1`: it misses `p` with probability `≤ (2n + 3·fuel)·(1 − 2η_A²)^k`. -/
theorem runB_correct {τ γ ρ η ρ' n fuel k K Kz L p : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρ < p)
    (blk : (Fin (K + 1) → Fin (τ + 1) → ℤ) × (Fin (Kz + 1) → ℤ × ℤ) × (Fin L → ℤ))
    (hks : blk.1 0 ∈ (iid (ApproxGCD.dist γ ρ p) (τ + 1)).support) (hkg : keyGood p (blk.1 0))
    {σ δ ηA : ℝ} (hσ : pkTV p (pkOf (blk.1 0)) ≤ σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ δ) (hδ0 : 0 ≤ δ)
    (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (hsucc : 1 / 2 + ηA + δ ≤ succ (pkOf (blk.1 0)) ρ' (A (pkOf (blk.1 0))))
    {m₁ m₂ : ℕ} (h₁ : Rep p (2 ^ ρ) (blk.2.1 0).1 m₁) (h₂ : Rep p (2 ^ ρ) (blk.2.1 0).2 m₂)
    (hm₁ : (m₁ : ℤ) < qp p (pkOf (blk.1 0)).x0) (hm₂ : (m₂ : ℤ) < qp p (pkOf (blk.1 0)).x0)
    (hcop : ∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1) (hRm : 2 * 2 ^ ρ < m₁)
    (hn : Nat.size m₁ + Nat.size m₂ < n) (hf : Nat.size m₁ < fuel)
    (hys : blk.2.2 ∈ (iid (ApproxGCD.dist γ ρ p) L).support) :
    prob (runB η ρ ρ' n fuel k A blk) {o | o ≠ some (p : ℤ)} ≤
      (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k := by
  set pk := pkOf (blk.1 0) with hpk
  obtain ⟨q0, h0, q, rr, hx0pos, hx0, hx, hodd, hh0, hq, hr, hq0, -⟩ := pk_structure hp h4 hks hkg
  have hp0 : 0 < p := hp.pos
  have h4' : 4 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h4
  have hqp0 : qp p pk.x0 = q0 := by
    rw [hx0]; exact qp_mul_add hp0 _ _ (by rw [abs_mul]; norm_num; linarith)
  have hqpi : ∀ i, qp p (pk.x i) = q i := fun i => by
    rw [hx i]; exact qp_mul_add hp0 _ _ (by linarith [hr i])
  have hTV : sigTV q0 q ≤ σ := by
    have : pkTV p pk = sigTV q0 q := by
      unfold pkTV; rw [hqp0]; congr 1; funext i; exact hqpi i
    rwa [← this]
  have : NeZero q0.toNat := ⟨by omega⟩
  have hσE := tv_hyp_of_real (ρ := ρ) (ρ' := ρ') hq0 hTV hσδ
  rw [hqp0] at hm₁ hm₂
  have he : (0 : ℝ) ≤ (1 - 2 * ηA ^ 2) ^ k := pow_nonneg (by nlinarith) k
  have hR : 2 * 2 ^ ρ < p := by omega
  have hO' := learnLSB_err pk ρ' (A pk) q0 h0 q rr (R := 2 ^ ρ) hp hR le_rfl hx0pos hx0 hx hodd
    hh0 hq hr hδ0 hσE hηA0 hηA1 hsucc k
  -- the pair lies below `x_0`
  have hbelow : ∀ {z : ℤ} {m : ℕ}, Rep p (2 ^ ρ) z m → (m : ℤ) < q0 → z ≤ pk.x0 := by
    intro z m hz hm
    obtain ⟨r, rfl, hr'⟩ := hz
    have hm' : (m : ℤ) + 1 ≤ q0 := hm
    have h5 := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℤ) p)
    have h6 := abs_le.mp hh0
    have h7 := abs_le.mp hr'
    push_cast at h7
    rw [hx0]; nlinarith
  have hrun := retryC_correct (η := η) (n := n) (fuel := fuel) (K := Kz) (x0 := pk.x0) hR
    (learnLSB pk ρ' (A pk) k) he (Q := q0.toNat) hO' hlo hhi blk.2.1 h₁ h₂ (hbelow h₁ hm₁)
    (hbelow h₂ hm₂) (by omega) (by omega) (by omega) hcop hRm hn hf
  unfold runB
  rw [pickKey_good _ hkg]
  simp only
  rw [prob_map]
  refine (prob_mono _ ?_).trans hrun
  intro o ho
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at ho ⊢
  intro hop
  subst hop
  apply ho
  simp [verifyOK_self hp hlo hhi hR hys]

end FheSchemes.DGHV
