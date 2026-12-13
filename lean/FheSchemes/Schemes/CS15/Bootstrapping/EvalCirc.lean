/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Theorem4
import FheSchemes.Common.BoolCircuit

/-!
# SHE.Eval on binary circuits ([CS15, Definition 5, Theorem 4])

Theorem 4 is stated for "any depth `L` binary circuit". `Theorem4.lean` proves it for layered
circuits; here the same noise recurrence is carried through an arbitrary circuit given as an
expression tree (`BCirc`), which is how the decryption circuit of §4.3 is built:
an input wire is a fresh ciphertext (noise `≤ R_0`, Lemma 4), the constant `0` is the
ciphertext `0` (noise `0`), and an add/mul gate whose inputs have noise `≤ R_i` has noise
`≤ R_{i+1} = 2(γ − η + 6)R_i + C` (Lemmas 5, 9). So the output noise is `≤ R_{depth C}`.

* `evalC`: SHE.Eval on a `BCirc` (`AHE.Add` and `SHE.Mult` gate by gate);
* `evalC_noise`: the invariant (encryption of `C(m)`, noise `≤ R_{depth C}`, centered);
* `theorem_4_circ`: Theorem 4 (general recurrence form) for every circuit of depth `≤ L`.
-/

namespace FheSchemes.CS15

open Bootstrap

/-- **Algorithm** (SHE.Eval on a binary circuit). -/
def evalC {γ s : ℕ} (x0 : ℤ) (y : Fin γ → Fin γ → ℤ) (C : BCirc s) (cts : Fin s → ℤ) : ℤ :=
  C.eval 0 (add x0) (mult x0 y) cts

set_option maxHeartbeats 1600000 in
/-- **The noise invariant of SHE.Eval** ([CS15, proof of Theorem 4]) for a circuit `C` whose
depth `d` satisfies `R_d < p/4 − 1/2`: the output encrypts `C(m)` with noise `≤ R_d` and lies
in `(−x_0/2, x_0/2]`. -/
theorem evalC_noise {τ : ℕ} [NeZero τ] {ρ η γ p : ℕ} {pk : PublicKey τ}
    (hk : KeyInv ρ p pk) (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ1 : 1 ≤ γ) (hp : 2 ^ (η - 1) ≤ p)
    (hpB : (2 * τ + 1) * 2 ^ ρ ≤ p) (hx0γ : pk.x0 < 2 ^ (γ + 1))
    {qs rs : Fin γ → Fin γ → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ) {Y : ℚ}
    (hY : ∀ i j, |(multKey p qs rs i j : ℚ)| ≤ Y) {K : ℚ} (hK0 : 0 ≤ K)
    (hK : ∀ k : ℤ, 2 * |(k : ℚ)| * pk.x0 ≤ pk.x0 + 2 * γ ^ 2 * Y → |(k : ℚ)| ≤ K)
    {s : ℕ} (m : Fin s → ZMod 2) (S : Fin s → Finset (Fin τ)) (C : BCirc s)
    (hR : noiseBound ((2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2) ((γ : ℚ) - η + 6)
      (γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) + K * (2 ^ ρ - 1)) C.depth < p / 4 - 1 / 2) :
    ∃ r : ℤ, IsEncOf p (evalC pk.x0 (multKey p qs rs) C fun o => enc pk (m o) (S o)) r (C.run m) ∧
      (|r| : ℚ) ≤ noiseBound ((2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2) ((γ : ℚ) - η + 6)
        (γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) + K * (2 ^ ρ - 1)) C.depth ∧
      -pk.x0 < 2 * evalC pk.x0 (multKey p qs rs) C (fun o => enc pk (m o) (S o)) ∧
      2 * evalC pk.x0 (multKey p qs rs) C (fun o => enc pk (m o) (S o)) ≤ pk.x0 := by
  set A : ℚ := (γ : ℚ) - η + 6
  set B : ℚ := 2 ^ ρ
  set R0 : ℚ := (2 * τ + 1 / 2) * (B - 1) + 1 / 2
  set x0 := pk.x0
  set cts : Fin s → ℤ := fun o => enc pk (m o) (S o)
  obtain ⟨q0, r0, h0, hr0⟩ := hk.near0
  have hx0 : 0 < x0 := by
    obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
    have := hk.le_x0 0
    have ht0 : 0 ≤ t := by omega
    have hpB' : (2 * τ + 1) * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast hpB
    rw [h1, ht] at this; rw [abs_lt] at hr1
    nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p), pow_pos (two_pos (α := ℤ)) ρ]
  have hB : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hA : (4 : ℚ) ≤ A := by
    have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
    show (4 : ℚ) ≤ (γ : ℚ) - η + 6; linarith
  have hA1 : 1 ≤ A := by linarith
  set Cc : ℚ := γ ^ 2 * (B - 1 / 2) + A + K * (B - 1)
  have hCdef : Cc = γ ^ 2 * (B - 1 / 2) + A + K * (B - 1) := rfl
  have hC0 : 0 ≤ Cc := by
    have : (0 : ℚ) ≤ γ ^ 2 * (B - 1 / 2) := mul_nonneg (by positivity) (by linarith)
    have : (0 : ℚ) ≤ K * (B - 1) := mul_nonneg hK0 (by linarith)
    show 0 ≤ γ ^ 2 * (B - 1 / 2) + A + K * (B - 1)
    linarith
  have hR0 : 0 ≤ R0 := by
    have : (0 : ℚ) ≤ (2 * τ + 1 / 2) * (B - 1) := mul_nonneg (by positivity) (by linarith)
    show 0 ≤ (2 * τ + 1 / 2) * (B - 1) + 1 / 2; linarith
  have hBC : B ≤ Cc := by
    have h3 : (γ : ℚ) ^ 2 ≥ 1 := by
      have : (1 : ℚ) ≤ γ := by exact_mod_cast hγ1
      nlinarith
    have : B ≤ γ ^ 2 * (B - 1 / 2) + A := by nlinarith
    have : (0 : ℚ) ≤ K * (B - 1) := mul_nonneg hK0 (by linarith)
    linarith
  -- the induction
  change noiseBound R0 A Cc C.depth < p / 4 - 1 / 2 at hR
  change ∃ r : ℤ, IsEncOf p (evalC x0 (multKey p qs rs) C cts) r (C.run m) ∧
      (|r| : ℚ) ≤ noiseBound R0 A Cc C.depth ∧ -x0 < 2 * evalC x0 (multKey p qs rs) C cts ∧
      2 * evalC x0 (multKey p qs rs) C cts ≤ x0
  induction C with
  | inp i =>
    obtain ⟨r, hr, hrb⟩ := enc_noise hk hpB (m i) (S i)
    obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0
      ((∑ j ∈ S i, pk.x j) + round ((pk.x1 : ℚ) / 2) * ((m i).val : ℤ))
    exact ⟨r, hr, hrb, h1, h2⟩
  | zero =>
    refine ⟨0, ⟨0, by simp [evalC, BCirc.eval]⟩, by simpa [noiseBound] using hR0, ?_, ?_⟩ <;>
      simp [evalC, BCirc.eval] <;> omega
  | add a b iha ihb =>
    have hd : ∀ e : BCirc s, e.depth ≤ max a.depth b.depth →
        noiseBound R0 A Cc e.depth ≤ noiseBound R0 A Cc (max a.depth b.depth) :=
      fun e he => noiseBound_le_of_le hR0 hA1 hC0 he
    have hmax : noiseBound R0 A Cc (max a.depth b.depth) < p / 4 - 1 / 2 := by
      refine lt_of_le_of_lt (noiseBound_le_of_le hR0 hA1 hC0 (Nat.le_succ _)) hR
    obtain ⟨r₁, hr₁, hr₁b, hc₁⟩ := iha (lt_of_le_of_lt (hd a (le_max_left _ _)) hmax)
    obtain ⟨r₂, hr₂, hr₂b, hc₂⟩ := ihb (lt_of_le_of_lt (hd b (le_max_right _ _)) hmax)
    have hr₁b' := hr₁b.trans (hd a (le_max_left _ _))
    have hr₂b' := hr₂b.trans (hd b (le_max_right _ _))
    obtain ⟨r, hr, hrb⟩ := add_noise hx0 h0 hr0 hr₁ hr₂ hc₁ hc₂
    obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0 (evalC x0 (multKey p qs rs) a cts +
      evalC x0 (multKey p qs rs) b cts)
    refine ⟨r, hr, ?_, h1, h2⟩
    have hrb' : (|r| : ℚ) ≤ |(r₁ : ℚ)| + |(r₂ : ℚ)| + B := by
      have : (|r| : ℚ) ≤ ((|r₁ + r₂| + 2 ^ ρ : ℤ) : ℚ) := by exact_mod_cast hrb
      push_cast at this
      linarith [abs_add_le (r₁ : ℚ) r₂]
    have hRk0 := (noiseBound_mono hR0 hA1 hC0 (max a.depth b.depth)).2
    simp only [BCirc.depth_add, noiseBound]
    have : 2 * A * noiseBound R0 A Cc (max a.depth b.depth) ≥
      2 * noiseBound R0 A Cc (max a.depth b.depth) := by nlinarith
    push_cast at hr₁b' hr₂b' ⊢
    linarith
  | mul a b iha ihb =>
    have hd : ∀ e : BCirc s, e.depth ≤ max a.depth b.depth →
        noiseBound R0 A Cc e.depth ≤ noiseBound R0 A Cc (max a.depth b.depth) :=
      fun e he => noiseBound_le_of_le hR0 hA1 hC0 he
    have hmax : noiseBound R0 A Cc (max a.depth b.depth) < p / 4 - 1 / 2 := by
      refine lt_of_le_of_lt (noiseBound_le_of_le hR0 hA1 hC0 (Nat.le_succ _)) hR
    obtain ⟨r₁, ⟨Q₁, hQ₁⟩, hr₁b, hc₁⟩ := iha (lt_of_le_of_lt (hd a (le_max_left _ _)) hmax)
    obtain ⟨r₂, ⟨Q₂, hQ₂⟩, hr₂b, hc₂⟩ := ihb (lt_of_le_of_lt (hd b (le_max_right _ _)) hmax)
    have hr₁b' := hr₁b.trans (hd a (le_max_left _ _))
    have hr₂b' := hr₂b.trans (hd b (le_max_right _ _))
    have hsmall : ∀ r : ℤ, (|r| : ℚ) ≤ noiseBound R0 A Cc (max a.depth b.depth) →
        2 * |r| + 1 < p := fun r h => by
      have : ((2 * |r| + 1 : ℤ) : ℚ) < p := by push_cast; linarith
      exact_mod_cast this
    have hγc : ∀ c : ℤ, -x0 < 2 * c ∧ 2 * c ≤ x0 → |c| < 2 ^ γ := fun c hc => by
      rw [abs_lt]; constructor <;> nlinarith [pow_succ (2 : ℤ) γ]
    obtain ⟨r, kk, hr, hkk, hrb⟩ := mult_noise hη hηγ hp hx0 h0 hr0 hrs hY hQ₁ hQ₂
      (hγc _ hc₁) (hγc _ hc₂) (hsmall _ hr₁b') (hsmall _ hr₂b')
    obtain ⟨_, _, h1, h2⟩ := centered_x0 hx0 (∑ i, ∑ j,
      bd γ (evalC x0 (multKey p qs rs) a cts) i * bd γ (evalC x0 (multKey p qs rs) b cts) j *
        multKey p qs rs i j)
    refine ⟨r, hr, ?_, h1, h2⟩
    have hkK : |(kk : ℚ)| ≤ K := hK kk hkk
    have : |(kk : ℚ)| * (B - 1) ≤ K * (B - 1) := mul_le_mul_of_nonneg_right hkK (by linarith)
    simp only [BCirc.depth_mul, noiseBound]
    have hA0 : 0 ≤ A := by linarith
    have : A * (|(r₁ : ℚ)| + |(r₂ : ℚ)|) ≤ A * (2 * noiseBound R0 A Cc (max a.depth b.depth)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    linarith [hCdef]

end FheSchemes.CS15
