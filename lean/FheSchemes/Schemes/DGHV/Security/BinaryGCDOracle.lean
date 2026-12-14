/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.Reduction
import FheSchemes.Common.BinaryGCD

/-!
# Binary GCD on noisy multiples of `p` and recovery of `p` ([DGHV10, §4.1, Steps 3–4])

The solver runs binary GCD on integers `z = q·p + r` with small `r`, asking a parity oracle
`O` for `[q_p(z)]_2`. Given an oracle that is right on every `z` with noise `|r| ≤ R`, and
`2R < p`:

* `zStep_sim`: one iteration on the `z`'s acts on the quotients exactly as one iteration of
  `BinaryGCD.T`, and the noise stays `≤ R` ("the `r_p(z_i)`'s never grow beyond the largest of
  the initial two, so we always have `p ≫ r_p(z_i)`. This implies that the operations above
  correspond to the usual operations of the binary GCD algorithm, applied to the `q_p(z_i)`'s").
  The swap in line 1 compares the `z`'s; it agrees with comparing the quotients when `2R < p`.
* `zIter_one`: if `q_p(z*_1), q_p(z*_2)` have no common odd divisor `> 1`, the procedure
  outputs `z̃ = 1·p + r` with `|r| ≤ R` ([DGHV10, §4.1, Step 4]).
* `readQ`, `readQ_eq`: the solver "repeats the binary-GCD procedure ... using `z_1 = z*_1` and
  `z_2 = z̃`, and the sequence of parity bits of the `q_p(z_1)`'s in all the iterations spell
  out the binary representation of `q_p(z*_1)`". The paper does not say when to stop; we stop
  at the first `z_1` with `|z_1| ≤ R`, which happens exactly when the quotient reaches `0`.
* `recoverP`, `recoverP_eq`: "`B` recovers `p = ⌊z*_1/q_p(z*_1)⌉`".
-/

namespace FheSchemes.DGHV

open BinaryGCD

/-- `z ↦ (z − parity(z))/2` (Binary GCD, line 4). -/
def halfz (z : ℤ) : ℤ := (z - z % 2) / 2

/-- **Algorithm** (Binary GCD, lines 1–4, [DGHV10, §4.1, Step 3]) with a parity oracle `O`. -/
def zStep (O : ℤ → ZMod 2) (s : ℤ × ℤ) : ℤ × ℤ :=
  let s := if s.1 < s.2 then (s.2, s.1) else s
  if O s.1 = 1 ∧ O s.2 = 1 then (halfz (s.1 - s.2), s.2)
  else (if O s.1 = 0 then halfz s.1 else s.1, if O s.2 = 0 then halfz s.2 else s.2)

/-- `z = q·p + r` with `|r| ≤ R`. -/
def Rep (p R : ℕ) (z : ℤ) (q : ℕ) : Prop := ∃ r : ℤ, z = q * p + r ∧ |r| ≤ R

/-- The oracle returns `[q]_2` on every `q·p + r` with `|r| ≤ R`. -/
def OracleOK (p R : ℕ) (O : ℤ → ZMod 2) : Prop :=
  ∀ (q : ℕ) (r : ℤ), |r| ≤ R → O (q * p + r) = (q : ZMod 2)

lemma natCast_zmod2_eq_one {n : ℕ} : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

lemma natCast_zmod2_eq_zero {n : ℕ} : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
  rw [← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

lemma oracle_rep {p R : ℕ} {O : ℤ → ZMod 2} (hO : OracleOK p R O) {z : ℤ} {q : ℕ}
    (h : Rep p R z q) : O z = (q : ZMod 2) := by
  obtain ⟨r, rfl, hr⟩ := h; exact hO q r hr

lemma rep_halfz {p R : ℕ} {z : ℤ} {q : ℕ} (h : Rep p R z q) (hq : q % 2 = 0) :
    Rep p R (halfz z) (q / 2) := by
  obtain ⟨r, rfl, hr⟩ := h
  have hq2 : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) := by omega
  obtain ⟨h1, h2⟩ := halve (p := p) ((q / 2 : ℕ) : ℤ) r
  refine ⟨(r - r % 2) / 2, ?_, h2.trans hr⟩
  unfold halfz; rw [hq2]; exact h1

lemma rep_halfz_sub {p R : ℕ} {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁) (h₂ : Rep p R z₂ q₂)
    (hle : q₂ ≤ q₁) (hq₁ : q₁ % 2 = 1) (hq₂ : q₂ % 2 = 1) :
    Rep p R (halfz (z₁ - z₂)) ((q₁ - q₂) / 2) := by
  obtain ⟨r₁, rfl, hr₁⟩ := h₁
  obtain ⟨r₂, rfl, hr₂⟩ := h₂
  obtain ⟨h1, h2⟩ := halve_sub (p := p) (q₁ : ℤ) q₂ r₁ r₂ ⟨((q₁ : ℤ) - q₂) / 2, by omega⟩
  refine ⟨(r₁ - r₂ - (r₁ - r₂) % 2) / 2, ?_, h2.trans (max_le hr₁ hr₂)⟩
  unfold halfz
  rw [h1, show (((q₁ - q₂) / 2 : ℕ) : ℤ) = ((q₁ : ℤ) - q₂) / 2 by omega]

/-- With `2R < p`, comparing the `z`'s compares the quotients. -/
lemma rep_lt {p R : ℕ} (hR : 2 * R < p) {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁)
    (h₂ : Rep p R z₂ q₂) (hq : q₁ < q₂) : z₁ < z₂ := by
  obtain ⟨r₁, rfl, hr₁⟩ := h₁
  obtain ⟨r₂, rfl, hr₂⟩ := h₂
  have hq' : (q₁ : ℤ) + 1 ≤ q₂ := by exact_mod_cast hq
  have := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℤ) p)
  have hR' : 2 * (R : ℤ) < p := by exact_mod_cast hR
  have := abs_le.mp hr₁; have := abs_le.mp hr₂
  nlinarith

/-- The swap of line 1 on the `z`'s is `order` on the quotients. -/
lemma rep_swap {p R : ℕ} (hR : 2 * R < p) {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁)
    (h₂ : Rep p R z₂ q₂) :
    Rep p R (if z₁ < z₂ then (z₂, z₁) else (z₁, z₂)).1 (order (q₁, q₂)).1 ∧
      Rep p R (if z₁ < z₂ then (z₂, z₁) else (z₁, z₂)).2 (order (q₁, q₂)).2 := by
  unfold order
  simp only
  by_cases hz : z₁ < z₂
  · rw [if_pos hz]
    by_cases hq : q₁ < q₂
    · rw [if_pos hq]; exact ⟨h₂, h₁⟩
    · rw [if_neg hq]
      have : q₁ = q₂ := by
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hq) with h | h
        · exact absurd (rep_lt hR h₂ h₁ h) (not_lt.mpr hz.le)
        · exact h.symm
      subst this; exact ⟨h₂, h₁⟩
  · rw [if_neg hz]
    have hq : ¬ q₁ < q₂ := fun hq => hz (rep_lt hR h₁ h₂ hq)
    rw [if_neg hq]; exact ⟨h₁, h₂⟩

/-- **Simulation** ([DGHV10, §4.1, Step 3]): one iteration on the `z`'s is one iteration of
binary GCD on the quotients, and the noise stays `≤ R`. -/
theorem zStep_sim {p R : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁) (h₂ : Rep p R z₂ q₂) :
    Rep p R (zStep O (z₁, z₂)).1 (T (q₁, q₂)).1 ∧ Rep p R (zStep O (z₁, z₂)).2 (T (q₁, q₂)).2 := by
  obtain ⟨g₁, g₂⟩ := rep_swap hR h₁ h₂
  have hle := order_snd_le (q₁, q₂)
  unfold zStep T
  simp only
  set w := if z₁ < z₂ then (z₂, z₁) else (z₁, z₂)
  set u := order (q₁, q₂)
  rw [oracle_rep hO g₁, oracle_rep hO g₂]
  simp only [natCast_zmod2_eq_one, natCast_zmod2_eq_zero]
  unfold bstep
  by_cases hb : u.1 % 2 = 1 ∧ u.2 % 2 = 1
  · rw [if_pos hb, if_pos hb]
    exact ⟨rep_halfz_sub g₁ g₂ hle hb.1 hb.2, g₂⟩
  · rw [if_neg hb, if_neg hb]
    simp only
    constructor
    · split_ifs with h
      · exact rep_halfz g₁ h
      · exact g₁
    · split_ifs with h
      · exact rep_halfz g₂ h
      · exact g₂

theorem zIter_sim {p R : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁) (h₂ : Rep p R z₂ q₂) (n : ℕ) :
    Rep p R ((zStep O)^[n] (z₁, z₂)).1 (T^[n] (q₁, q₂)).1 ∧
      Rep p R ((zStep O)^[n] (z₁, z₂)).2 (T^[n] (q₁, q₂)).2 := by
  induction n with
  | zero => exact ⟨h₁, h₂⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := ih
    have := zStep_sim hR hO a b
    simpa using this

/-- **Step 4, first part** ([DGHV10, §4.1]): if `q_p(z*_1), q_p(z*_2)` have no common odd
divisor other than `1`, binary GCD outputs `z̃ = 1·p + r` with `|r| ≤ R`. -/
theorem zIter_one {p R : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    {z₁ z₂ : ℤ} {q₁ q₂ : ℕ} (h₁ : Rep p R z₁ q₁) (h₂ : Rep p R z₂ q₂)
    (hcop : ∀ d, Odd d → d ∣ q₁ → d ∣ q₂ → d = 1) {n : ℕ} (hn : Nat.size q₁ + Nat.size q₂ < n) :
    Rep p R ((zStep O)^[n] (z₁, z₂)).1 1 := by
  have := (zIter_sim hR hO h₁ h₂ n).1
  rwa [bgcd_eq_one q₁ q₂ hn hcop] at this

/-- **Algorithm** (Step 4, reading the bits): starting from `(z*_1, z̃)`, record the parity
of `q_p(z_1)` in each iteration until `|z_1| ≤ R`; `fuel` bounds the number of iterations. -/
def readQ (O : ℤ → ZMod 2) (R : ℕ) : ℕ → ℤ × ℤ → ℕ
  | 0, _ => 0
  | k + 1, s => if |s.1| ≤ R then 0 else (O s.1).val + 2 * readQ O R k (zStep O s)

lemma not_small_of_rep {p R : ℕ} (hR : 2 * R < p) {z : ℤ} {q : ℕ} (h : Rep p R z q)
    (hq : 1 ≤ q) : ¬ |z| ≤ R := by
  obtain ⟨r, rfl, hr⟩ := h
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℤ) p)
  have hR' : 2 * (R : ℤ) < p := by exact_mod_cast hR
  have := abs_le.mp hr
  intro h; have := abs_le.mp h
  nlinarith

/-- **The bits spell `q_p(z*_1)`** ([DGHV10, §4.1, Step 4]). -/
theorem readQ_eq {p R : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    {fuel : ℕ} : ∀ {z₁ z₂ : ℤ} {m : ℕ}, Rep p R z₁ m → Rep p R z₂ 1 → Nat.size m < fuel →
      readQ O R fuel (z₁, z₂) = m := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro z₁ z₂ m h₁ h₂ hf
    unfold readQ
    simp only
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      obtain ⟨r, rfl, hr⟩ := h₁
      rw [if_pos (by simpa using hr)]
    · rw [if_neg (not_small_of_rep hR h₁ hm), oracle_rep hO h₁, ZMod.val_natCast]
      obtain ⟨g₁, g₂⟩ := zStep_sim hR hO h₁ h₂
      rw [T_one hm] at g₁ g₂
      have hs : Nat.size (m / 2) < k := by
        have := size_lt_of_le_half (m := m / 2) (n := m) hm le_rfl; omega
      have e : zStep O (z₁, z₂) = ((zStep O (z₁, z₂)).1, (zStep O (z₁, z₂)).2) := rfl
      rw [e, ih g₁ g₂ hs]
      omega

/-- **Algorithm** (Step 4): `p = ⌊z*_1 / q_p(z*_1)⌉`. -/
noncomputable def recoverP (O : ℤ → ZMod 2) (R fuel : ℕ) (z₁ z₂ : ℤ) : ℤ :=
  round ((z₁ : ℚ) / (readQ O R fuel (z₁, z₂) : ℚ))

/-- **Step 4 recovers `p`** ([DGHV10, §4.1]): given `z*_1 = m·p + r` with `2|r| < m` and
`z̃ = 1·p + r̃`, both with noise `≤ R < p/2`, and a correct oracle, `recoverP` returns `p`. -/
theorem recoverP_eq {p R : ℕ} (hR : 2 * R < p) {O : ℤ → ZMod 2} (hO : OracleOK p R O)
    {z₁ z₂ : ℤ} {m : ℕ} (h₁ : Rep p R z₁ m) (h₂ : Rep p R z₂ 1) {fuel : ℕ}
    (hf : Nat.size m < fuel) (hm : 2 * R < m) : recoverP O R fuel z₁ z₂ = p := by
  unfold recoverP
  rw [readQ_eq hR hO h₁ h₂ hf]
  obtain ⟨r, rfl, hr⟩ := h₁
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  have hrm : 2 * |r| < (m : ℤ) := by
    have : 2 * (R : ℤ) < m := by exact_mod_cast hm
    linarith
  have := recover_p (p := p) hm0 hrm
  push_cast at this ⊢
  exact this

end FheSchemes.DGHV
