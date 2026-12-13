/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.SHE
import FheSchemes.Common.Crypto.GentryBootstrap

/-!
# SHE is `L`-homomorphic ([CS15, Definition 5, Theorem 4])

"**Definition 5.** A scheme HE is `L`-homomorphic if for any depth `L` binary circuit `C` and
any set of inputs `m_1, …, m_ℓ ∈ {0,1}`, it holds that
`HE.Dec_sk(HE.Eval_evk(C, (c_1, …, c_ℓ))) = C(m_1, …, m_ℓ)` with probability `≥ 1 − λ^{−ω(1)}`,
where `(pk, evk, sk) ← HE.KeyGen(λ)` and `c_i ← HE.Enc_pk(m_i)`."

A depth-`L` binary circuit is a layered circuit (`Bootstrap.Layers`, layers `0, …, L − 1` of
add/mul gates mod 2); SHE.Eval applies AHE.Add and SHE.Mult gate by gate (`evalSHE`).

"**Theorem 4.** The scheme SHE is `L`-homomorphic if
`η − ρ ≥ L(1 + log(γ − η + 6)) + 3 + log(2τ + γ²/(γ − η + 6))`."

"For each `i ∈ [0, L]` … let `R_i` be a bound on the noise. `R_0 = (2τ + 1/2)(2^ρ − 1) + 1/2` by
Lemma 4. By Lemmas 5 and 9, `R_{i+1} := 2(γ − η + 6)R_i + γ²·2^{ρ+1}` is a valid level `(i+1)`
bound."

* `theorem_4_general`: correctness of every depth-`≤ L` circuit for every key (deterministic),
  with the recurrence `R_{i+1} = 2(γ − η + 6)R_i + C` whose constant
  `C = γ²(2^ρ − 1/2) + (γ − η + 6) + K(2^ρ − 1)` comes from the general Lemma 9
  (`mult_noise`); `K = γ²Y/x_0 + 1/2` bounds the reduction multiple when `|y_{i,j}| ≤ Y`.
* `theorem_4`: the paper's condition suffices when `|y_{i,j}| ≤ x_0` and `p ≥ 2^η`. Both
  hypotheses are needed by the paper's own proof: the first for its Lemma 9 (see the
  counterexample in `lemma_9`, which also refutes Theorem 4 without it), the second because the
  closed form `R_L ≤ (2τ + γ²/(γ−η+6))·2^{ρ+1}·2^L(γ−η+6)^L` is only shown `≤ 2^{η−2}`, which is
  below `p/4 − 1/2` only for `p ≥ 2^η`.
-/

namespace FheSchemes.CS15

open Bootstrap

/-- **Algorithm** (SHE.Eval on a layered circuit): the ciphertexts after `k` layers. -/
def evalSHE {γ w : ℕ} (x0 : ℤ) (y : Fin γ → Fin γ → ℤ) (L : Layers w) (cts : Fin w → ℤ) :
    ℕ → Fin w → ℤ
  | 0 => cts
  | k + 1 => fun o =>
    match L k o with
    | .add i j => add x0 (evalSHE x0 y L cts k i) (evalSHE x0 y L cts k j)
    | .mul i j => mult x0 y (evalSHE x0 y L cts k i) (evalSHE x0 y L cts k j)

/-- The noise bounds `R_0 = R`, `R_{i+1} = 2A·R_i + C`. -/
def noiseBound (R A C : ℚ) : ℕ → ℚ
  | 0 => R
  | i + 1 => 2 * A * noiseBound R A C i + C

lemma noiseBound_mono {R A C : ℚ} (hR : 0 ≤ R) (hA : 1 ≤ A) (hC : 0 ≤ C) :
    ∀ i, noiseBound R A C i ≤ noiseBound R A C (i + 1) ∧ 0 ≤ noiseBound R A C i
  | 0 => by simp only [noiseBound]; constructor <;> nlinarith
  | i + 1 => by
    obtain ⟨h1, h2⟩ := noiseBound_mono hR hA hC i
    simp only [noiseBound] at h1 ⊢
    constructor <;> nlinarith

lemma noiseBound_le_of_le {R A C : ℚ} (hR : 0 ≤ R) (hA : 1 ≤ A) (hC : 0 ≤ C) {i j : ℕ}
    (hij : i ≤ j) : noiseBound R A C i ≤ noiseBound R A C j := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (noiseBound_mono hR hA hC _).1

set_option maxHeartbeats 1600000 in
/-- **Theorem 4, general form** ([CS15, §4.2]). For every key pair (`KeyInv`, `x_0 < 2^{γ+1}`),
every multiplication key with `|r*_{i,j}| < 2^ρ` and `|y_{i,j}| ≤ Y`, and every `K` bounding the
reduction multiples allowed by Lemma 9 (`2|k|x_0 ≤ x_0 + 2γ²Y ⟹ |k| ≤ K`, e.g.
`K = γ²Y/x_0 + 1/2`), if `R_L < p/4 − 1/2` for the recurrence
`R_0 = (2τ + 1/2)(2^ρ − 1) + 1/2`, `R_{i+1} = 2(γ − η + 6)R_i + C` with
`C = γ²(2^ρ − 1/2) + (γ − η + 6) + K(2^ρ − 1)`, then SHE evaluates every layered circuit of depth
`≤ L` correctly on fresh encryptions. -/
theorem theorem_4_general {τ : ℕ} [NeZero τ] {ρ η γ p : ℕ} {pk : PublicKey τ}
    (hk : KeyInv ρ p pk) (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ1 : 1 ≤ γ) (hp : 2 ^ (η - 1) ≤ p)
    (hpB : (2 * τ + 1) * 2 ^ ρ ≤ p) (hx0γ : pk.x0 < 2 ^ (γ + 1))
    {qs rs : Fin γ → Fin γ → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ) {Y : ℚ}
    (hY : ∀ i j, |(multKey p qs rs i j : ℚ)| ≤ Y) {K : ℚ} (hK0 : 0 ≤ K)
    (hK : ∀ k : ℤ, 2 * |(k : ℚ)| * pk.x0 ≤ pk.x0 + 2 * γ ^ 2 * Y → |(k : ℚ)| ≤ K) {Lc : ℕ}
    (hR : noiseBound ((2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2) ((γ : ℚ) - η + 6)
      (γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) + K * (2 ^ ρ - 1)) Lc < p / 4 - 1 / 2)
    {w : ℕ} (L : Layers w) (m : Fin w → ZMod 2) (S : Fin w → Finset (Fin τ)) :
    ∀ k ≤ Lc, ∀ o, dec p (evalSHE pk.x0 (multKey p qs rs) L (fun o => enc pk (m o) (S o)) k o) =
      evalPlain L m k o := by
  set A : ℚ := (γ : ℚ) - η + 6
  set B : ℚ := 2 ^ ρ
  set R0 : ℚ := (2 * τ + 1 / 2) * (B - 1) + 1 / 2
  set x0 := pk.x0
  obtain ⟨q0, r0, h0, hr0⟩ := hk.near0
  have hx0 : 0 < x0 := by
    obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
    have := hk.le_x0 0
    have ht0 : 0 ≤ t := by omega
    have hpB' : (2 * τ + 1) * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast hpB
    rw [h1, ht] at this; rw [abs_lt] at hr1
    nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p), pow_pos (two_pos (α := ℤ)) ρ]
  have hx0q : (0 : ℚ) < x0 := by exact_mod_cast hx0
  have hB : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hA : (4 : ℚ) ≤ A := by
    have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
    show (4 : ℚ) ≤ (γ : ℚ) - η + 6; linarith
  have hA1 : 1 ≤ A := by linarith
  set C : ℚ := γ ^ 2 * (B - 1 / 2) + A + K * (B - 1)
  have hCdef : C = γ ^ 2 * (B - 1 / 2) + A + K * (B - 1) := rfl
  have hC0 : 0 ≤ C := by
    have : (0 : ℚ) ≤ γ ^ 2 * (B - 1 / 2) := mul_nonneg (by positivity) (by linarith)
    have : (0 : ℚ) ≤ K * (B - 1) := mul_nonneg hK0 (by linarith)
    show 0 ≤ γ ^ 2 * (B - 1 / 2) + A + K * (B - 1)
    linarith
  have hR' : noiseBound R0 A C Lc < p / 4 - 1 / 2 := hR
  clear hR
  have hR0 : 0 ≤ R0 := by
    have : (0 : ℚ) ≤ (2 * τ + 1 / 2) * (B - 1) := mul_nonneg (by positivity) (by linarith)
    show 0 ≤ (2 * τ + 1 / 2) * (B - 1) + 1 / 2; linarith
  have hp0 : (0 : ℚ) < p := by
    have := (noiseBound_mono hR0 hA1 hC0 Lc).2
    linarith
  -- the invariant at level `k`
  have inv : ∀ k ≤ Lc, ∀ o, ∃ r : ℤ,
      IsEncOf p (evalSHE x0 (multKey p qs rs) L (fun o => enc pk (m o) (S o)) k o) r
        (evalPlain L m k o) ∧ (|r| : ℚ) ≤ noiseBound R0 A C k ∧
      -x0 < 2 * evalSHE x0 (multKey p qs rs) L (fun o => enc pk (m o) (S o)) k o ∧
      2 * evalSHE x0 (multKey p qs rs) L (fun o => enc pk (m o) (S o)) k o ≤ x0 := by
    intro k
    induction k with
    | zero =>
      intro _ o
      obtain ⟨r, hr, hrb⟩ := enc_noise hk hpB (m o) (S o)
      obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0
        ((∑ j ∈ S o, pk.x j) + round ((pk.x1 : ℚ) / 2) * ((m o).val : ℤ))
      exact ⟨r, hr, hrb, h1, h2⟩
    | succ k ih =>
      intro hk' o
      have ih' := ih (by omega)
      have hRk : noiseBound R0 A C k < p / 4 - 1 / 2 :=
        lt_of_le_of_lt (noiseBound_le_of_le hR0 hA1 hC0 (by omega)) hR'
      have hRk0 := (noiseBound_mono hR0 hA1 hC0 k).2
      simp only [evalSHE, evalPlain]
      cases hL : L k o with
      | add i j =>
        simp only [Gate.evalPlain]
        obtain ⟨r₁, hr₁, hr₁b, hc₁⟩ := ih' i
        obtain ⟨r₂, hr₂, hr₂b, hc₂⟩ := ih' j
        obtain ⟨r, hr, hrb⟩ := add_noise hx0 h0 hr0 hr₁ hr₂ hc₁ hc₂
        obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0 (evalSHE x0 (multKey p qs rs) L
          (fun o => enc pk (m o) (S o)) k i + evalSHE x0 (multKey p qs rs) L
          (fun o => enc pk (m o) (S o)) k j)
        refine ⟨r, hr, ?_, h1, h2⟩
        have hrb' : (|r| : ℚ) ≤ |(r₁ : ℚ)| + |(r₂ : ℚ)| + B := by
          have : (|r| : ℚ) ≤ ((|r₁ + r₂| + 2 ^ ρ : ℤ) : ℚ) := by exact_mod_cast hrb
          push_cast at this
          linarith [abs_add_le (r₁ : ℚ) r₂]
        simp only [noiseBound]
        have hBC : B ≤ C := by
          have h3 : (γ : ℚ) ^ 2 ≥ 1 := by
            have : (1 : ℚ) ≤ γ := by
              have : 1 ≤ γ := by omega
              exact_mod_cast this
            nlinarith
          have : B ≤ γ ^ 2 * (B - 1 / 2) + A := by nlinarith
          have : (0 : ℚ) ≤ K * (B - 1) := mul_nonneg hK0 (by linarith)
          linarith
        have : 2 * A * noiseBound R0 A C k ≥ 2 * noiseBound R0 A C k := by nlinarith
        linarith
      | mul i j =>
        simp only [Gate.evalPlain]
        obtain ⟨r₁, ⟨Q₁, hQ₁⟩, hr₁b, hc₁⟩ := ih' i
        obtain ⟨r₂, ⟨Q₂, hQ₂⟩, hr₂b, hc₂⟩ := ih' j
        have hsmall : ∀ r : ℤ, (|r| : ℚ) ≤ noiseBound R0 A C k → 2 * |r| + 1 < p := fun r h => by
          have : ((2 * |r| + 1 : ℤ) : ℚ) < p := by push_cast; linarith
          exact_mod_cast this
        have hγc : ∀ c : ℤ, -x0 < 2 * c ∧ 2 * c ≤ x0 → |c| < 2 ^ γ := fun c hc => by
          rw [abs_lt]; constructor <;> nlinarith [pow_succ (2 : ℤ) γ]
        obtain ⟨r, kk, hr, hkk, hrb⟩ := mult_noise hη hηγ hp hx0 h0 hr0 hrs hY hQ₁ hQ₂
          (hγc _ hc₁) (hγc _ hc₂) (hsmall _ hr₁b) (hsmall _ hr₂b)
        obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0 (∑ a, ∑ b, bd γ (evalSHE x0 (multKey p qs rs) L
          (fun o => enc pk (m o) (S o)) k i) a * bd γ (evalSHE x0 (multKey p qs rs) L
          (fun o => enc pk (m o) (S o)) k j) b * multKey p qs rs a b)
        refine ⟨r, hr, ?_, h1, h2⟩
        have hkK : |(kk : ℚ)| ≤ K := hK kk hkk
        have : |(kk : ℚ)| * (B - 1) ≤ K * (B - 1) := mul_le_mul_of_nonneg_right hkK (by linarith)
        simp only [noiseBound]
        have hA0 : 0 ≤ A := by linarith
        have : A * (|(r₁ : ℚ)| + |(r₂ : ℚ)|) ≤ A * (2 * noiseBound R0 A C k) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0
        linarith [hCdef]
  intro k hk o
  obtain ⟨r, hr, hrb, -⟩ := inv k hk o
  exact dec_correct (by exact_mod_cast hp0) hr
    (lt_of_le_of_lt hrb (lt_of_le_of_lt (noiseBound_le_of_le hR0 hA1 hC0 hk) hR'))

/-- The closed form of the recurrence: `R_i = (R_0 + D)(2A)^i − D` with `D = C/(2A − 1)`. -/
lemma noiseBound_eq {R A C : ℚ} (hA : 1 < 2 * A) (i : ℕ) :
    noiseBound R A C i = (R + C / (2 * A - 1)) * (2 * A) ^ i - C / (2 * A - 1) := by
  have h : 2 * A - 1 ≠ 0 := by linarith
  induction i with
  | zero => simp [noiseBound]
  | succ i ih =>
    simp only [noiseBound, ih, pow_succ]
    field_simp
    ring

/-- **Theorem 4** ([CS15, §4.2]) under the two hypotheses its proof uses (`|y_{i,j}| ≤ x_0`, see
`lemma_9`; `p ≥ 2^η`, see the module docstring): if
`η − ρ ≥ L(1 + log(γ − η + 6)) + 3 + log(2τ + γ²/(γ − η + 6))`, written
`2^ρ·8·(2(γ − η + 6))^L·(2τ + γ²/(γ − η + 6)) ≤ 2^η`, then SHE evaluates every layered circuit of
depth `≤ L` correctly. -/
theorem theorem_4 {τ : ℕ} [NeZero τ] {ρ η γ p : ℕ} {pk : PublicKey τ}
    (hk : KeyInv ρ p pk) (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ : 3 ≤ γ) (hp : (2 : ℚ) ^ η ≤ p)
    (hx0γ : pk.x0 < 2 ^ (γ + 1))
    {qs rs : Fin γ → Fin γ → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ)
    (hY : ∀ i j, |multKey p qs rs i j| ≤ pk.x0) {Lc : ℕ}
    (hcond : (2 : ℚ) ^ ρ * 8 * (2 * ((γ : ℚ) - η + 6)) ^ Lc * (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6))
      ≤ 2 ^ η)
    {w : ℕ} (L : Layers w) (m : Fin w → ZMod 2) (S : Fin w → Finset (Fin τ)) :
    ∀ k ≤ Lc, ∀ o, dec p (evalSHE pk.x0 (multKey p qs rs) L (fun o => enc pk (m o) (S o)) k o) =
      evalPlain L m k o := by
  set A : ℚ := (γ : ℚ) - η + 6 with hAdef
  set B : ℚ := 2 ^ ρ with hBdef
  have hB : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hγq : (3 : ℚ) ≤ γ := by exact_mod_cast hγ
  have hηq : (2 : ℚ) ≤ η := by exact_mod_cast hη
  have hA : (4 : ℚ) ≤ A := by
    have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
    simp only [hAdef]; linarith
  have hAγ : A ≤ 3 / 2 * γ ^ 2 := by simp only [hAdef]; nlinarith
  have hpow : (1 : ℚ) ≤ (2 * A) ^ Lc := one_le_pow₀ (by linarith)
  have hp1 : (2 : ℚ) ^ (η - 1) ≤ p := by
    calc (2 : ℚ) ^ (η - 1) ≤ 2 ^ η := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ p := hp
  have hcondB : B * 8 * (2 * τ + γ ^ 2 / A) ≤ 2 ^ η := by
    refine le_trans ?_ hcond
    have h0 : (0 : ℚ) ≤ B * 8 * (2 * τ + γ ^ 2 / A) := by positivity
    calc B * 8 * (2 * τ + γ ^ 2 / A) = B * 8 * 1 * (2 * τ + γ ^ 2 / A) := by ring
      _ ≤ B * 8 * (2 * A) ^ Lc * (2 * τ + γ ^ 2 / A) := by gcongr
  have hpB : (2 * τ + 1) * 2 ^ ρ ≤ p := by
    have h1 : B * 8 * (2 * τ) ≤ B * 8 * (2 * τ + γ ^ 2 / A) := by
      have : (0 : ℚ) ≤ γ ^ 2 / A := by positivity
      gcongr; linarith
    have : ((2 * τ + 1) * 2 ^ ρ : ℚ) ≤ p := by nlinarith
    exact_mod_cast this
  have hx0 : (0 : ℚ) < pk.x0 := by
    obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
    have := hk.le_x0 0
    have ht0 : 0 ≤ t := by omega
    have hpB' : (2 * τ + 1) * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast hpB
    rw [h1, ht] at this; rw [abs_lt] at hr1
    have : (0 : ℤ) < pk.x0 := by
      nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p), pow_pos (two_pos (α := ℤ)) ρ]
    exact_mod_cast this
  refine theorem_4_general (Y := pk.x0) (K := γ ^ 2) hk hη hηγ (by omega)
    (by exact_mod_cast hp1) hpB hx0γ hrs (fun i j => by exact_mod_cast hY i j) (by positivity)
    ?_ ?_ L m S
  · intro k hk'
    have h1 : 2 * |(k : ℚ)| ≤ 1 + 2 * γ ^ 2 := by
      have : 2 * |(k : ℚ)| * pk.x0 ≤ (1 + 2 * γ ^ 2) * pk.x0 := by linarith
      exact le_of_mul_le_mul_right this hx0
    have : 2 * |k| ≤ 1 + 2 * (γ : ℤ) ^ 2 := by exact_mod_cast h1
    have : |k| ≤ (γ : ℤ) ^ 2 := by omega
    exact_mod_cast this
  · -- the closed form and the condition
    set C : ℚ := γ ^ 2 * (B - 1 / 2) + A + γ ^ 2 * (B - 1) with hCdef
    set R0 : ℚ := (2 * τ + 1 / 2) * (B - 1) + 1 / 2 with hR0def
    show noiseBound R0 A C Lc < p / 4 - 1 / 2
    rw [noiseBound_eq (by linarith)]
    have hC0 : 0 < C := by
      simp only [hCdef]
      have : (0 : ℚ) ≤ γ ^ 2 * (B - 1) := mul_nonneg (by positivity) (by linarith)
      have : (0 : ℚ) ≤ γ ^ 2 * (B - 1 / 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hC : C ≤ 2 * γ ^ 2 * B := by simp only [hCdef]; nlinarith
    have hD : C / (2 * A - 1) ≤ 2 * γ ^ 2 * B / A := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ 2 * γ ^ 2 * B := by positivity
      nlinarith
    have hD0 : 0 < C / (2 * A - 1) := div_pos hC0 (by linarith)
    have hR0 : R0 ≤ (2 * τ + 1 / 2) * B := by
      simp only [hR0def]; nlinarith
    -- `p/4 ≥ 2B(2A)^L(2τ + γ²/A)`
    have hp4 : 2 * B * (2 * A) ^ Lc * (2 * τ + γ ^ 2 / A) ≤ p / 4 := by
      have := hcond.trans hp
      linarith
    have hsum : R0 + C / (2 * A - 1) ≤ (2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A := by linarith
    have hfin : ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ Lc + 1 / 2
        ≤ 2 * B * (2 * A) ^ Lc * (2 * τ + γ ^ 2 / A) := by
      have e : 2 * B * (2 * A) ^ Lc * (2 * τ + γ ^ 2 / A)
          = ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ Lc
            + (2 * τ - 1 / 2) * B * (2 * A) ^ Lc := by ring
      rw [e]
      have : (3 / 2 : ℚ) ≤ (2 * τ - 1 / 2) * B * (2 * A) ^ Lc := by
        have h1 : (3 / 2 : ℚ) ≤ 2 * τ - 1 / 2 := by linarith
        calc (3 / 2 : ℚ) = 3 / 2 * 1 * 1 := by ring
          _ ≤ (2 * τ - 1 / 2) * B * (2 * A) ^ Lc := by gcongr
      linarith
    have hmono : (R0 + C / (2 * A - 1)) * (2 * A) ^ Lc
        ≤ ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ Lc :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    linarith

end FheSchemes.CS15
