/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.L12Sim
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyTheorem41

/-!
# The solver of [CLT13, Lemma 12]: Learn-LSB with `A_1`, binary GCD, check

"From an algorithm `A_1` solving the 1-decisional-Approximate-GCD problem one can build a
similar 'high-accuracy LSB predictor' for given `z` computing `[z mod p]_2`. Then such
'high-accuracy LSB predictor' is used to obtain a Binary GCD algorithm for integers of the form
`z = q·p + r` for small `r`, which eventually enables to recover `p`." ([CLT13, App. C])

As for [CMNT11, Theorem 4.1] (whose runs and sample layout we reuse): one run takes a block of
`2β` pool samples, a pair `(z_1, z_2)` and `L` check samples; Learn-LSB votes with
`A_1`'s bit guess on the simulated view (`simView`) of `z + m`.

* `learnLSB_errL12`: on a pool with `d(Σ_S q_j mod q_0, U) ≤ t` and an `A_1` whose bit guess
  succeeds with probability `≥ 1/2 + η_A + δ`, Learn-LSB errs with probability `≤ (1 − 2η_A²)^k`
  on every `q·p + r`, `|r| ≤ R`, provided `(N + 1)(t + 4(R + 2β·2^{ρ_s})/(2^{ρ+1} − 1)) ≤ δ`.
-/

namespace FheSchemes.BatchDGHV.L12

open PMF Finset ApproxGCD FheSchemes.DGHV FheSchemes.DGHV.CMNT11 BinaryGCD OComp

variable {β N : ℕ} {σ : Type*}

/-- The `2β` key samples of a run as one pool `x_0, …, x_{2β−1}`. -/
def pool (key : Fin β → Fin 2 → ℤ) (j : Fin (β * 2)) : ℤ :=
  key (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- The Learn-LSB oracle of a run. -/
noncomputable def lsbL12 (ρ k : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x0 : ℤ)
    (key : Fin β → Fin 2 → ℤ) : ℤ → PMF (ZMod 2) :=
  learnLSBOf (simView ρ x0 (pool key) A) (guessBit A flip x0) k

/-- **Learn-LSB with `A_1` is a reliable parity oracle** on a good pool. -/
theorem learnLSB_errL12 {q0 p : ℕ} (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) [NeZero q0]
    (hodd : Odd q0) (hp : Odd p) {ρ ρs R : ℕ} (hR1 : 1 ≤ R) (hR : 2 * R < p)
    {key : Fin β → Fin 2 → ℤ} {q rr : Fin (β * 2) → ℤ}
    (hx : ∀ j, pool key j = q j * p + rr j) (hr : ∀ j, |rr j| ≤ 2 ^ ρs)
    (A : EFDecAdversary 1 N σ) (flip : Bool) {t δ ηA : ℝ}
    (ht : (tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat))).toReal ≤ t)
    (htδ : (N + 1) * (t + 4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ δ)
    (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (hsucc : 1 / 2 + ηA + δ ≤ succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p)))
    (k Q : ℕ) (z : ℤ) (hz : GoodQ p R Q z) :
    prob (lsbL12 ρ k A flip ((q0 * p : ℕ) : ℤ) key z) {b | b ≠ ((qp p z : ℤ) : ZMod 2)} ≤
      (1 - 2 * ηA ^ 2) ^ k := by
  obtain ⟨qn, -, r, rfl, hrR⟩ := hz
  have hpos : 0 < p := hp.pos
  rw [qp_mul_add hpos (qn : ℤ) r (by
    have : 2 * (R : ℤ) < p := by exact_mod_cast hR
    linarith)]
  have hx0 : ((q0 * p : ℕ) : ℤ) = (q0 : ℤ) * p := by push_cast; ring
  unfold lsbL12
  rw [hx0]
  refine learnLSBOf_correct (realView ρ q0 p A) (simView ρ ((q0 : ℤ) * p) (pool key) A)
    (guessBit A flip ((q0 : ℤ) * p)) hp (qn : ℤ) r (fun m => ?_) hηA0 hηA1 hsucc k
  set m' : ZMod 2 := (r : ZMod 2) + m
  have hcast : (((m'.val : ℤ)) : ZMod 2) = ((r + (m.val : ℤ) : ℤ) : ZMod 2) := by
    push_cast; simp [m']
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hcast
  push_cast at hs
  have hmv : m.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m)
  have hmv' : m'.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m')
  have hsR : s.natAbs ≤ R := by
    obtain ⟨a, b⟩ := abs_le.mp hrR
    have : |s| ≤ R := by rw [abs_le]; constructor <;> omega
    have h' : ((s.natAbs : ℕ) : ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  have heq : (qn : ℤ) * p + r + (m.val : ℤ) = (qn : ℤ) * p + ((m'.val : ℤ) + 2 * s) := by
    linarith
  rw [heq]
  have hV := tv_view (τ := β * 2) hm hodd hx hr A (qn : ℤ) s m' (ρ := ρ) (N := N)
  rw [hx0] at hV
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg.trans ht
  refine ENNReal.toReal_le_of_le_ofReal
    (le_trans (mul_nonneg (by positivity) (add_nonneg ht0 (by positivity))) htδ) (hV.trans ?_)
  have hM : (0 : ℝ) < rCount ρ := by
    have : 0 < rCount ρ := by simp [rCount]
    exact_mod_cast this
  have h1 : tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _))]
    exact ENNReal.ofReal_le_ofReal ht
  have h2 : ((4 * (s.natAbs + β * 2 * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ) ≤
      ENNReal.ofReal (4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast]
    refine ENNReal.div_le_div_right ?_ _
    rw [show (4 * ((R : ℝ) + β * 2 * 2 ^ ρs)) = ((4 * (R + β * 2 * 2 ^ ρs) : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right hsR _)
  calc (N + 1 : ENNReal) * (tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) +
        ((4 * (s.natAbs + β * 2 * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ))
      ≤ ENNReal.ofReal (N + 1) * (ENNReal.ofReal t +
          ENNReal.ofReal (4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ))) := by
        rw [show ENNReal.ofReal ((N : ℝ) + 1) = (N + 1 : ENNReal) by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]]
        gcongr
    _ = ENNReal.ofReal ((N + 1) * (t + 4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ))) := by
        rw [← ENNReal.ofReal_add ht0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal htδ

/-! ### One run -/

/-- The quotients of the pool. -/
noncomputable def poolQ (p : ℕ) (key : Fin β → Fin 2 → ℤ) (j : Fin (β * 2)) : ℤ := qp p (pool key j)

/-- The candidate of one run before the check. -/
noncomputable def candL12 (η ρs ρ n fuel k : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x0 : ℤ)
    (key : Fin β → Fin 2 → ℤ) (z : ℤ × ℤ) : PMF (Option ℤ) :=
  runR (lsbL12 ρ k A flip x0 key) (pairC η (2 ^ ρs) n fuel x0 z)

/-- **Algorithm** (one run of the solver of Lemma 12). -/
noncomputable def runL12 (η ρs ρ n fuel k : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x0 : ℤ)
    {L : ℕ} (blk : (Fin β → Fin 2 → ℤ) × (ℤ × ℤ) × (Fin L → ℤ)) : PMF (Option ℤ) :=
  (candL12 η ρs ρ n fuel k A flip x0 blk.1 blk.2.1).map (checkB η ρs blk.2.2)

/-- **One run recovers `p`** on a good pool and a good pair. -/
theorem runL12_correct {η ρs ρ n fuel k L p : ℕ} (A : EFDecAdversary 1 N σ) (flip : Bool)
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρs < p)
    {q0 : ℕ} [NeZero q0] (hodd : Odd q0) (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p)))
    (key : Fin β → Fin 2 → ℤ) (hks : key ∈ (iid (iid (sampEF p ρs q0) 2) β).support)
    {t δ ηA : ℝ}
    (ht : (tv (sigmaDist (q0 : ℤ) (poolQ p key)) (uniform (ZMod (q0 : ℤ).toNat))).toReal ≤ t)
    (htδ : (N + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ δ)
    (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (hsucc : 1 / 2 + ηA + δ ≤ succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p)))
    (z : ℤ × ℤ) (hz : pairGood p (2 ^ ρs) n fuel q0 z) (ys : Fin L → ℤ)
    (hys : ys ∈ (iid (sampEF p ρs q0) L).support) :
    prob (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (key, z, ys)) {o | o ≠ some (p : ℤ)} ≤
      (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k := by
  have hp0 : 0 < p := hp.pos
  have hR : 2 * 2 ^ ρs < p := by omega
  have hdec := key_decomp hR hks
  have hpool : ∀ j, pool key j = poolQ p key j * p + rp p (pool key j) ∧
      |rp p (pool key j)| < 2 ^ ρs := fun j => hdec _ _
  have he : (0 : ℝ) ≤ (1 - 2 * ηA ^ 2) ^ k := pow_nonneg (by nlinarith) k
  have hO' := learnLSB_errL12 hm hodd hp (R := 2 ^ ρs) Nat.one_le_two_pow hR
    (fun j => (hpool j).1) (fun j => (hpool j).2.le) A flip ht (by exact_mod_cast htδ) hηA0 hηA1
    hsucc k
  have hx0 : ((q0 * p : ℕ) : ℤ) = (q0 : ℤ) * p := by push_cast; ring
  rw [hx0] at hO'
  obtain ⟨m₁, m₂, h₁, h₂, hm₁, hm₂, hcop, hRm, hn, hf⟩ := hz
  have hbelow : ∀ {w : ℤ} {m : ℕ}, Rep p (2 ^ ρs) w m → (m : ℤ) < q0 → w ≤ (q0 : ℤ) * p := by
    intro w m hw hm
    obtain ⟨r, rfl, hr'⟩ := hw
    have hm' : (m : ℤ) + 1 ≤ q0 := hm
    have h5 := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℤ) p)
    have h7 := abs_le.mp hr'
    have hR' : 2 * (2 : ℤ) ^ ρs < p := by exact_mod_cast hR
    push_cast at h7
    nlinarith
  set O : ℤ → ZMod 2 := fun w => ((qp p w : ℤ) : ZMod 2)
  have hO : OracleOK p (2 ^ ρs) O := by
    intro q r hr
    simp only [O]
    push_cast at hr
    rw [qp_mul_add hp0 (q : ℤ) r (by
      have : 2 * |r| ≤ 2 * (2 : ℤ) ^ ρs := by linarith
      have : 2 * (2 : ℤ) ^ ρs < p := by exact_mod_cast hR
      linarith)]
    simp
  have hz' : z = (z.1, z.2) := rfl
  have hb1 := hbelow h₁ hm₁
  have hb2 := hbelow h₂ hm₂
  have hq1 : m₁ ≤ q0 := by have : (m₁ : ℤ) < q0 := hm₁; omega
  have hq2 : m₂ ≤ q0 := by have : (m₂ : ℤ) < q0 := hm₂; omega
  have hQ1 : 1 ≤ q0 := NeZero.one_le
  obtain ⟨hrun, hgood, hdepth⟩ := pairC_spec (x0 := (q0 : ℤ) * p) (η := η) (n := n)
    (fuel := fuel) (Q := q0) hR hO hlo hhi h₁ h₂ hb1 hb2 hq1 hq2 hQ1 hcop hRm hn hf
  rw [← hz'] at hrun hgood hdepth
  have := runR_err O _ (GoodQ p (2 ^ ρs) q0) he (fun w hw => hO' q0 w hw) _ hgood
  rw [hrun] at this
  have hc : prob (candL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) key z) {o | o ≠ some (p : ℤ)} ≤
      (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k :=
    this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdepth) he)
  unfold runL12
  rw [prob_map]
  refine (prob_mono _ ?_).trans hc
  intro o ho
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at ho ⊢
  intro hop
  subst hop
  apply ho
  simp [checkB, verifyOK_self_EF hp hlo hhi hR hys]

/-- **One run outputs a wrong accepted candidate with probability at most `β₀^L`.** -/
theorem runL12_wrong_le {η ρs ρ n fuel k L p : ℕ} (A : EFDecAdversary 1 N σ) (flip : Bool)
    (hp : Odd p) (hhi : p < 2 ^ η) {q0 : ℤ} [NeZero q0.toNat] (x0 : ℤ) :
    prob ((blkEF (sampEF p ρs q0) β L).bind (runL12 η ρs ρ n fuel k A flip x0))
        {o | o ≠ some (p : ℤ) ∧ o ≠ none} ≤ betaEF ρs η (q0.toNat : ℝ) ^ L := by
  set b0 := betaEF ρs η (q0.toNat : ℝ)
  have hβ : 0 ≤ b0 ^ L := by unfold b0 betaEF; positivity
  unfold blkEF
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, runL12]
  refine prob_bind_le _ _ _ hβ fun key => prob_bind_le _ _ _ hβ fun z => ?_
  have e : ((iid (sampEF p ρs q0) L).bind fun ys =>
      (candL12 η ρs ρ n fuel k A flip x0 key z).map (checkB η ρs ys)) =
      (candL12 η ρs ρ n fuel k A flip x0 key z).bind fun o =>
        (iid (sampEF p ρs q0) L).map fun ys => checkB η ρs ys o := by
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  rw [e]
  have hempty : ∀ S : Set (Fin L → ℤ), S ⊆ ∅ → prob (iid (sampEF p ρs q0) L) S ≤ b0 ^ L :=
    fun S hS => by rw [Set.subset_empty_iff.mp hS]; simpa [prob] using hβ
  refine prob_bind_le _ _ _ hβ fun o => ?_
  rw [prob_map]
  cases o with
  | none =>
    refine hempty _ fun ys hys => ?_
    simp [checkB] at hys
  | some c =>
    by_cases hc : c = p
    · subst hc
      refine hempty _ fun ys hys => ?_
      simp only [Set.mem_preimage, Set.mem_setOf_eq, checkB, Option.bind_some] at hys
      split_ifs at hys <;> simp at hys
    · refine (prob_mono _ fun ys hys => ?_).trans (prob_verify_wrong_EF L hp hhi hc)
      simp only [Set.mem_preimage, Set.mem_setOf_eq, checkB, Option.bind_some] at hys ⊢
      split_ifs at hys with hv
      · exact hv
      · simp at hys

/-- The good pools of a run: the subset sums of the quotients are `t`-close to uniform. -/
def goodPool (p q0 : ℕ) [NeZero q0] (t : ℝ) (key : Fin β → Fin 2 → ℤ) : Prop :=
  (tv (sigmaDist (q0 : ℤ) (poolQ p key)) (uniform (ZMod (q0 : ℤ).toNat))).toReal ≤ t

/-- **One run outputs `p` with probability `≥ Pr[good pool]·p_z·(1 − err)`** when `A_1`'s bit
guess succeeds with probability `≥ 1/2 + η_A + δ` on `(p, q_0)`. -/
theorem runL12_succ_ge {η ρs ρ n fuel k L p γ : ℕ} (A : EFDecAdversary 1 N σ) (flip : Bool)
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρs < p)
    {q0 : ℕ} [NeZero q0] (hodd : Odd q0) (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p)))
    (hq0γ : q0 ≤ 2 ^ γ) (hn2 : 2 * γ < n) (hf2 : γ < fuel) {t δ ηA : ℝ}
    (htδ : (N + 1) * (t + 4 * (2 ^ ρs + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ δ)
    (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (hsucc : 1 / 2 + ηA + δ ≤ succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p)))
    (herr : (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k ≤ 1)
    (hpz : 0 ≤ 7 / 18 - (2 * 2 ^ ρs + 4) / (q0 : ℝ)) :
    prob (iid (iid (sampEF p ρs q0) 2) β) {key | goodPool p q0 t key} *
        ((7 / 18 - (2 * 2 ^ ρs + 4) / (q0 : ℝ)) * (1 - (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k))
      ≤ prob ((blkEF (sampEF p ρs q0) β L).bind (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p)))
          {some (p : ℤ)} := by
  set er := (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k
  have her : 0 ≤ 1 - er := by linarith
  unfold blkEF
  rw [PMF.bind_bind]
  refine prob_bind_ge_mul _ _ _ _ (mul_nonneg hpz her) fun key hkey hks => ?_
  rw [PMF.bind_bind]
  have hpair : 7 / 18 - (2 * 2 ^ ρs + 4) / (q0 : ℝ) ≤
      prob (pairD (sampEF p ρs q0)) {z | pairGood p (2 ^ ρs) n fuel q0 z} := by
    rw [sampEF_eq_fin, pairD_map_uniform]
    have h := prob_pairGood_ge_coins (p := p) (ρ := ρs) (N := q0) hq0γ hn2 hf2 (NeZero.pos q0)
      le_rfl (q0 := (q0 : ℤ)) le_rfl
    have hq0r : (0 : ℝ) < q0 := by exact_mod_cast NeZero.pos q0
    rw [div_self hq0r.ne', one_pow, one_mul] at h
    exact h
  refine (mul_le_mul_of_nonneg_right hpair her).trans ?_
  refine prob_bind_ge_mul _ _ _ _ her fun z hz _ => ?_
  rw [PMF.bind_map]
  have hall : ∀ ys ∈ (iid (sampEF p ρs q0) L).support,
      1 - er ≤ prob (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (key, z, ys)) {some (p : ℤ)} := by
    intro ys hys
    have := runL12_correct A flip hp hlo hhi h4 hodd hm key hks hkey htδ hηA0 hηA1 hsucc z hz ys
      hys (n := n) (fuel := fuel) (k := k)
    have hc : prob (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (key, z, ys)) {some (p : ℤ)} =
        1 - prob (runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (key, z, ys))
          {o | o ≠ some (p : ℤ)} := by
      rw [← prob_compl]; congr 1; ext o; simp
    rw [hc]; linarith
  have := prob_bind_ge_mul (iid (sampEF p ρs q0) L)
    (fun ys => runL12 η ρs ρ n fuel k A flip ((q0 : ℤ) * p) (key, z, ys)) {some (p : ℤ)} Set.univ
    her (fun ys _ hys => hall ys hys)
  rw [prob_univ, one_mul] at this
  exact this

end FheSchemes.BatchDGHV.L12
