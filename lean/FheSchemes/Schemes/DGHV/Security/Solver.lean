/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.LearnLSB
import FheSchemes.Schemes.DGHV.Security.BinaryGCDOracle
import FheSchemes.Common.Probability.OracleComp

/-!
# The approximate-GCD solver `B` for one public key ([DGHV10, §4.1, Steps 2–4])

The solver of [DGHV10, Theorem 4.2] as an adaptive oracle algorithm (`OComp`):

* `bgcdC`: `n` iterations of binary GCD on `(z*_1, z*_2)`, each asking two parity queries
  (Step 3); `readC`: the second binary-GCD run on `(z*_1, z̃)`, reading one parity bit per
  iteration (Step 4); `solverC`: both runs and `p = ⌊z*_1/q_p(z*_1)⌉`.
* `solverC_correct`: with any oracle `O'` that, on every `z = q·p + r` with `q ≤ Q`, `|r| ≤ R`,
  differs from the true parity `[q_p(z)]_2` with probability `≤ e`, the solver outputs `p`
  except with probability `≤ (2n + 3·fuel)·e` (union bound over its queries, `runR_err`).
* `learnLSB_err`: Learn-LSB is such an oracle with `e = (1 − 2η²)^k`, for a public key of the
  form required by Lemma 4.3, when `A` guesses encrypted bits under this key with probability
  `≥ 1/2 + η + δ` and Lemma 4.3's distance is `≤ δ`.
* `solver_correct_pk`: the combination ("As that subroutine calls `A` for `poly(λ)/ε` times
  and takes majority vote, it will return the right answer with overwhelming probability, and
  `B` will recover the approximate-gcd `p`").

The quotients of all queried integers stay `≤ max(q_p(z*_1), q_p(z*_2))` (`BinaryGCD.T_le`);
Lemma 4.3 needs them `≤ q_p(x_0)`, which is why the statement assumes `q_p(z*_i) ≤ q_p(x_0)`
(the paper only says `x* ∈ [0, 2^γ]`).
-/

namespace FheSchemes.DGHV

open PMF BinaryGCD OComp ApproxGCD

/-- Line 1 of binary GCD. -/
def swapZ (s : ℤ × ℤ) : ℤ × ℤ := if s.1 < s.2 then (s.2, s.1) else s

/-- Lines 3–4 of binary GCD, given the two parity answers. -/
def stepWith (b₁ b₂ : ZMod 2) (w : ℤ × ℤ) : ℤ × ℤ :=
  if b₁ = 1 ∧ b₂ = 1 then (halfz (w.1 - w.2), w.2)
  else (if b₁ = 0 then halfz w.1 else w.1, if b₂ = 0 then halfz w.2 else w.2)

lemma zStep_eq (O : ℤ → ZMod 2) (s : ℤ × ℤ) :
    zStep O s = stepWith (O (swapZ s).1) (O (swapZ s).2) (swapZ s) := rfl

/-- **Algorithm** (Step 3 as an oracle algorithm): `n` iterations of binary GCD. -/
def bgcdC : ℕ → ℤ × ℤ → OComp ℤ (ZMod 2) (ℤ × ℤ)
  | 0, s => .ret s
  | n + 1, s => .query (swapZ s).1 fun b₁ => .query (swapZ s).2 fun b₂ =>
      bgcdC n (stepWith b₁ b₂ (swapZ s))

/-- **Algorithm** (Step 4 as an oracle algorithm): read the bits of `q_p(z_1)`. -/
def readC (R : ℕ) : ℕ → ℤ × ℤ → OComp ℤ (ZMod 2) ℕ
  | 0, _ => .ret 0
  | k + 1, s => if |s.1| ≤ R then .ret 0 else
      .query s.1 fun b => .query (swapZ s).1 fun b₁ => .query (swapZ s).2 fun b₂ =>
        (readC R k (stepWith b₁ b₂ (swapZ s))).bind fun m => .ret (b.val + 2 * m)

/-- **Algorithm** (the solver `B` given `z*_1, z*_2`, Steps 3–4). -/
noncomputable def solverC (R n fuel : ℕ) (z₁ z₂ : ℤ) : OComp ℤ (ZMod 2) ℤ :=
  (bgcdC n (z₁, z₂)).bind fun t =>
    (readC R fuel (z₁, t.1)).bind fun m => .ret (round ((z₁ : ℚ) / (m : ℚ)))

lemma runD_bgcdC (O : ℤ → ZMod 2) (n : ℕ) (s : ℤ × ℤ) :
    runD O (bgcdC n s) = (zStep O)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [bgcdC, runD_query]; rw [ih, Function.iterate_succ_apply, zStep_eq]

lemma depth_bgcdC (O : ℤ → ZMod 2) (n : ℕ) (s : ℤ × ℤ) : depth O (bgcdC n s) = 2 * n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [bgcdC, depth_query]; rw [ih]; ring

lemma runD_readC (O : ℤ → ZMod 2) (R k : ℕ) (s : ℤ × ℤ) :
    runD O (readC R k s) = readQ O R k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold readC readQ
    split_ifs
    · rfl
    · simp only [runD_query, runD_bind, runD_ret]; rw [ih, ← zStep_eq]

lemma depth_readC (O : ℤ → ZMod 2) (R k : ℕ) (s : ℤ × ℤ) : depth O (readC R k s) ≤ 3 * k := by
  induction k generalizing s with
  | zero => simp [readC]
  | succ k ih =>
    unfold readC
    split_ifs
    · simp
    · simp only [depth_query, depth_bind, depth_ret, add_zero]
      have := ih (stepWith (O s.1) (O (swapZ s).2) (swapZ s))
      have := ih (stepWith (O (swapZ s).1) (O (swapZ s).2) (swapZ s))
      omega

lemma runD_solverC (O : ℤ → ZMod 2) (R n fuel : ℕ) (z₁ z₂ : ℤ) :
    runD O (solverC R n fuel z₁ z₂) = recoverP O R fuel z₁ ((zStep O)^[n] (z₁, z₂)).1 := by
  simp only [solverC, runD_bind, runD_ret, runD_bgcdC, runD_readC, recoverP]

lemma depth_solverC (O : ℤ → ZMod 2) (R n fuel : ℕ) (z₁ z₂ : ℤ) :
    depth O (solverC R n fuel z₁ z₂) ≤ 2 * n + 3 * fuel := by
  simp only [solverC, depth_bind, depth_ret, add_zero, depth_bgcdC]
  have := depth_readC O R fuel (z₁, (runD O (bgcdC n (z₁, z₂))).1)
  omega

/-- The queries the solver may make: `q·p + r` with `q ≤ Q` and `|r| ≤ R`. -/
def GoodQ (p R Q : ℕ) (z : ℤ) : Prop := ∃ q ≤ Q, Rep p R z q

lemma goodPath_bgcdC {p R Q : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    (n : ℕ) : ∀ {s : ℤ × ℤ} {q₁ q₂ : ℕ}, Rep p R s.1 q₁ → Rep p R s.2 q₂ → q₁ ≤ Q → q₂ ≤ Q →
      GoodPath O (GoodQ p R Q) (bgcdC n s) := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro s q₁ q₂ h₁ h₂ hq₁ hq₂
    obtain ⟨g₁, g₂⟩ := rep_swap hR h₁ h₂
    obtain ⟨o₁, o₂⟩ := order_le (q₁, q₂)
    obtain ⟨t₁, t₂⟩ := T_le (q₁, q₂)
    obtain ⟨z₁, z₂⟩ := s
    obtain ⟨k₁, k₂⟩ := zStep_sim hR hO h₁ h₂
    simp only at o₁ o₂ t₁ t₂
    refine ⟨⟨_, by omega, g₁⟩, ⟨_, by omega, g₂⟩, ?_⟩
    beta_reduce; rw [← zStep_eq]
    exact ih k₁ k₂ (by omega) (by omega)

lemma goodPath_readC {p R Q : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    (hQ : 1 ≤ Q) (k : ℕ) : ∀ {s : ℤ × ℤ} {m : ℕ}, Rep p R s.1 m → Rep p R s.2 1 → m ≤ Q →
      GoodPath O (GoodQ p R Q) (readC R k s) := by
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro s m h₁ h₂ hm
    unfold readC
    split_ifs with hs
    · trivial
    · have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; obtain ⟨r, hr, hr'⟩ := h₁; exact absurd (by rw [hr]; simpa using hr') hs
        · exact h
      obtain ⟨g₁, g₂⟩ := rep_swap hR h₁ h₂
      obtain ⟨o₁, o₂⟩ := order_le (m, 1)
      obtain ⟨z₁, z₂⟩ := s
      obtain ⟨k₁, k₂⟩ := zStep_sim hR hO h₁ h₂
      rw [T_one hm1] at k₁ k₂
      simp only at o₁ o₂
      refine ⟨⟨m, hm, h₁⟩, ⟨_, by omega, g₁⟩, ⟨_, by omega, g₂⟩, ?_⟩
      rw [goodPath_bind]
      refine ⟨?_, trivial⟩
      rw [← zStep_eq]
      exact ih k₁ k₂ (by omega)

/-- **The solver is correct with a noisy oracle** ([DGHV10, §4.1, Steps 3–4]). Inputs
`z*_i = m_i·p + r_i` with `|r_i| ≤ R < p/2`, `1 ≤ m_i ≤ Q`, no common odd divisor of `m_1, m_2`
other than `1`, `2R < m_1`, enough iterations; an oracle `O'` that errs with probability
`≤ e` on every `q·p + r` with `q ≤ Q`, `|r| ≤ R`. Then `B` outputs `p` except with probability
`≤ (2n + 3·fuel)·e`. -/
theorem solverC_correct {p R Q : ℕ} (hR : 2 * R < p) (O' : ℤ → PMF (ZMod 2)) {e : ℝ}
    (he : 0 ≤ e)
    (hO' : ∀ z, GoodQ p R Q z → prob (O' z) {b | b ≠ ((qp p z : ℤ) : ZMod 2)} ≤ e)
    {z₁ z₂ : ℤ} {m₁ m₂ : ℕ} (h₁ : Rep p R z₁ m₁) (h₂ : Rep p R z₂ m₂) (hm₁ : m₁ ≤ Q)
    (hm₂ : m₂ ≤ Q) (hQ : 1 ≤ Q) (hcop : ∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1)
    (hRm : 2 * R < m₁) {n fuel : ℕ} (hn : Nat.size m₁ + Nat.size m₂ < n)
    (hf : Nat.size m₁ < fuel) :
    prob (runR O' (solverC R n fuel z₁ z₂)) {x | x ≠ (p : ℤ)} ≤ (2 * n + 3 * fuel) * e := by
  set O : ℤ → ZMod 2 := fun z => ((qp p z : ℤ) : ZMod 2)
  have hO : OracleOK p R O := by
    intro q r hr
    simp only [O]
    rw [qp_mul_add (by omega) (q : ℤ) r (by
      have : 2 * |r| ≤ 2 * (R : ℤ) := by linarith
      have : 2 * (R : ℤ) < p := by exact_mod_cast hR
      linarith)]
    simp
  have hrun : runD O (solverC R n fuel z₁ z₂) = p := by
    rw [runD_solverC]
    exact recoverP_eq hR hO h₁ (zIter_one hR hO h₁ h₂ hcop hn) hf hRm
  have hgood : GoodPath O (GoodQ p R Q) (solverC R n fuel z₁ z₂) := by
    unfold solverC
    rw [goodPath_bind]
    refine ⟨goodPath_bgcdC hR hO n h₁ h₂ hm₁ hm₂, ?_⟩
    rw [goodPath_bind]
    refine ⟨?_, trivial⟩
    rw [runD_bgcdC]
    exact goodPath_readC hR hO hQ fuel h₁ (zIter_one hR hO h₁ h₂ hcop hn) hm₁
  have := runR_err O O' (GoodQ p R Q) he (fun z hz => hO' z hz) _ hgood
  rw [hrun] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ he)
  exact_mod_cast depth_solverC O R n fuel z₁ z₂

section PK

variable {τ : ℕ} (pk : PublicKey τ) (ρ' : ℕ) (A : ℤ → PMF (ZMod 2))
  {p : ℕ} (q0 h0 : ℤ) (q rr : Fin τ → ℤ)

/-- **Learn-LSB is a good noisy oracle** ([DGHV10, §4.1 and Lemma 4.3]): for a public key of the
form of Lemma 4.3 and an attacker guessing encrypted bits under it with probability
`≥ 1/2 + η + δ` (`δ` bounding Lemma 4.3's distance), Learn-LSB with `k` votes errs with
probability `≤ (1 − 2η²)^k` on every `q·p + r` with `0 ≤ q ≤ q_p(x_0)` and `|r| ≤ R ≤ 2^ρ`. -/
theorem learnLSB_err [NeZero q0.toNat] {ρ R : ℕ} (hp : Odd p) (hR : 2 * R < p)
    (hRρ : R ≤ 2 ^ ρ) (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 = q0 * p + 2 * h0) (hx : ∀ i, pk.x i = q i * p + rr i) (hodd : Odd q0)
    (hh0 : |h0| ≤ 2 ^ ρ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) (hr : ∀ i, |rr i| ≤ 2 ^ ρ)
    {δ η : ℝ} (hδ0 : 0 ≤ δ)
    (hσ : 2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) ≤ ENNReal.ofReal δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hsucc : 1 / 2 + η + δ ≤ succ pk ρ' A) (k : ℕ) (z : ℤ)
    (hz : GoodQ p R q0.toNat z) :
    prob (learnLSB pk ρ' A k z) {b | b ≠ ((qp p z : ℤ) : ZMod 2)} ≤ (1 - 2 * η ^ 2) ^ k := by
  obtain ⟨qn, hqn, r, rfl, hrR⟩ := hz
  have hpos : 0 < p := hp.pos
  rw [qp_mul_add hpos (qn : ℤ) r (by
    have : 2 * (R : ℤ) < p := by exact_mod_cast hR
    linarith)]
  refine learnLSB_correct pk ρ' A hp (qn : ℤ) r (fun m => ?_) hη0 hη1 hsucc k
  set m' : ZMod 2 := (r : ZMod 2) + m
  have hcast : (((m'.val : ℤ)) : ZMod 2) = ((r + (m.val : ℤ) : ℤ) : ZMod 2) := by
    push_cast; simp [m']
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hcast
  push_cast at ht
  have hmv : m.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m)
  have hmv' : m'.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m')
  have hs : |t| ≤ 2 ^ ρ := by
    obtain ⟨a, b⟩ := abs_le.mp hrR
    have hRρ' : (R : ℤ) ≤ 2 ^ ρ := by exact_mod_cast hRρ
    rw [abs_le]; constructor <;> omega
  have heq : (qn : ℤ) * p + r + (m.val : ℤ) = (qn : ℤ) * p + ((m'.val : ℤ) + 2 * t) := by
    linarith
  have hqn' : 0 ≤ (qn : ℤ) ∧ (qn : ℤ) ≤ q0 := ⟨Nat.cast_nonneg _, by
    have := NeZero.ne q0.toNat; omega⟩
  have h43 := lemma_4_3 (ρ' := ρ') pk q0 h0 q rr hx0pos hx0 hx hodd hh0 hq hr m' (qn : ℤ) t hqn' hs
  rw [← heq] at h43
  exact ENNReal.toReal_le_of_le_ofReal hδ0 (h43.trans hσ)

/-- **`B` recovers `p` for one public key** ([DGHV10, §4.1, Steps 2–4]): combining
`solverC_correct` and `learnLSB_err`, with Learn-LSB (`k` votes) as the oracle, the solver run on
`z*_1, z*_2` (quotients `1 ≤ m_i ≤ q_p(x_0)` with no common odd divisor `> 1`, noise `≤ R`)
outputs `p` except with probability `≤ (2n + 3·fuel)·(1 − 2η²)^k`. -/
theorem solver_correct_pk [NeZero q0.toNat] {ρ R : ℕ} (hp : Odd p) (hR : 2 * R < p)
    (hRρ : R ≤ 2 ^ ρ) (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 = q0 * p + 2 * h0) (hx : ∀ i, pk.x i = q i * p + rr i) (hodd : Odd q0)
    (hh0 : |h0| ≤ 2 ^ ρ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) (hr : ∀ i, |rr i| ≤ 2 ^ ρ)
    {δ η : ℝ} (hδ0 : 0 ≤ δ)
    (hσ : 2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) ≤ ENNReal.ofReal δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hsucc : 1 / 2 + η + δ ≤ succ pk ρ' A) (k : ℕ)
    {z₁ z₂ : ℤ} {m₁ m₂ : ℕ} (h₁ : Rep p R z₁ m₁) (h₂ : Rep p R z₂ m₂) (hm₁ : m₁ ≤ q0.toNat)
    (hm₂ : m₂ ≤ q0.toNat) (hcop : ∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1)
    (hRm : 2 * R < m₁) {n fuel : ℕ} (hn : Nat.size m₁ + Nat.size m₂ < n)
    (hf : Nat.size m₁ < fuel) :
    prob (runR (learnLSB pk ρ' A k) (solverC R n fuel z₁ z₂)) {x | x ≠ (p : ℤ)} ≤
      (2 * n + 3 * fuel) * (1 - 2 * η ^ 2) ^ k := by
  have he : (0 : ℝ) ≤ (1 - 2 * η ^ 2) ^ k := pow_nonneg (by nlinarith) k
  have hQ : 1 ≤ q0.toNat := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  exact solverC_correct hR _ he
    (learnLSB_err pk ρ' A q0 h0 q rr hp hR hRρ hx0pos hx0 hx hodd hh0 hq hr hδ0 hσ hη0 hη1
      hsucc k) h₁ h₂ hm₁ hm₂ hQ hcop hRm hn hf

end PK

end FheSchemes.DGHV
