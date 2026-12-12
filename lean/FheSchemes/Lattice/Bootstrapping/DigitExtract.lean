/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LiftingPolynomial
import FheSchemes.Common.DigitRetain
import FheSchemes.Lattice.Bootstrapping.RoundDown

/-!
# Halevi/Shoup digit extraction ([GV23, §6, §6.1, Algorithm 1])

[GV23, §6]: "given a number `w ∈ ℤ_{p^e}`, we remove its `v = e − r` least significant
digits", balanced digits `w_i ∈ {−(p−1)/2, …, (p−1)/2}`, output `Σ_{i ≥ v} w_i p^{i−v}`.

Algorithm 1 ([GV23, §6.1]):
```
for i ← 0 to e−1:  w_{i,0} ← w
for i ← 0 to v−1:
  for j ← 0 to e−i−2:
    w_{i,j+1} ← F_{j+1}(w_{i,j})
    w_{i+j+1,0} ← (w_{i+j+1,0} − w_{i,j+1})/p
return w_{e−1,0}
```
We run it on integers: `w_{i,j}` is `liftChain F (w_{i,0}) j`, and `stateAfter F p e w i k` is
`w_{k,0}` after `i` outer iterations. The divisions are exact (`digitExtract_spec` shows the
numerator is divisible by `p`), as the paper's "exact division by `p`" requires.

* `digitExtract_spec`: if `w = T₀`, `T_i = d_i + p·T_{i+1}` with balanced `d_i` (`i < v`), then
  the output is `T_v` modulo `p^{e−v}` (the invariant "`w_{i,j} = w_i (mod p^{j+1})`").
* `digitExtract_roundDivInt`: for odd `p` the output is `⌊w/p^v⌉ (mod p^{e−v})`, the last
  step `roundDivInt` of simplified decryption.

The lifting polynomials are any family with `IsLifting` (Lemma 3 with `e' = e`);
`isLifting_liftingPoly` gives one from `exists_liftingPoly`.

## Chen/Han digit extraction ([GV23, §6.2, Algorithm 2])

```
z ← w;  for i ← 0 to v−1: w_{i,0} ← w
for i ← 0 to v−1:
  z ← (z − G_{e−i}(w_{i,0}))/p
  for j ← 0 to v−i−2:
    w_{i,j+1} ← F_{j+1}(w_{i,j})
    w_{i+j+1,0} ← (w_{i+j+1,0} − w_{i,j+1})/p
return z
```
The `w_{k,0}` are those of Algorithm 1 with `e` replaced by `v` (the inner loop stops at
`k = v − 1`), so we reuse `stateAfter F p v w`. `digitExtractCH_spec` and
`digitExtractCH_roundDivInt` are the analogues of the Algorithm 1 statements, with the lowest
digit retain polynomials `G_e` of [GV23, Lemma 4] (`IsDigitRetain`, `digitRetainPoly`).
-/

namespace FheSchemes

open Polynomial

/-- `F_e(w₀ + p^e w₁) ≡ w₀ (mod p^{e+1})` for balanced `w₀` and `e ≥ 1` ([GV23, Lemma 3]). -/
def IsLifting (p : ℕ) (F : ℕ → ℤ[X]) : Prop :=
  ∀ e, 1 ≤ e → ∀ w₀ w₁ : ℤ, IsBalancedDigit p w₀ →
    (p : ℤ) ^ (e + 1) ∣ (F e).eval (w₀ + p ^ e * w₁) - w₀

/-- **Definition** (the lifting polynomials `F_e` of [GV23, Lemma 3]). -/
noncomputable def liftingPoly (p : ℕ) [Fact p.Prime] (e : ℕ) : ℤ[X] :=
  (exists_liftingPoly p e).choose

lemma natDegree_liftingPoly_le (p : ℕ) [Fact p.Prime] (e : ℕ) : (liftingPoly p e).natDegree ≤ p :=
  (exists_liftingPoly p e).choose_spec.1

lemma isLifting_liftingPoly (p : ℕ) [Fact p.Prime] : IsLifting p (liftingPoly p) :=
  fun e he w₀ w₁ hw => (exists_liftingPoly p e).choose_spec.2 e he le_rfl w₀ w₁ hw

/-- **Algorithm** (`w_{i,j}` from `w_{i,0} = x`: `w_{i,j+1} = F_{j+1}(w_{i,j})`). -/
noncomputable def liftChain (F : ℕ → ℤ[X]) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | j + 1 => (F (j + 1)).eval (liftChain F x j)

/-- **Algorithm** (outer iteration `i` of [GV23, Algorithm 1]: for `i < k < e`,
`w_{k,0} ← (w_{k,0} − w_{i,k−i})/p`). -/
noncomputable def digitStep (F : ℕ → ℤ[X]) (p e i : ℕ) (W : ℕ → ℤ) : ℕ → ℤ := fun k =>
  if i < k ∧ k < e then (W k - liftChain F (W i) (k - i)) / p else W k

/-- **Algorithm** (`w_{k,0}` after `i` outer iterations). -/
noncomputable def stateAfter (F : ℕ → ℤ[X]) (p e : ℕ) (w : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => w
  | i + 1 => digitStep F p e i (stateAfter F p e w i)

/-- **Algorithm** (Halevi/Shoup digit extraction, [GV23, §6.1, Algorithm 1]). -/
noncomputable def digitExtract (F : ℕ → ℤ[X]) (p e v : ℕ) (w : ℤ) : ℤ :=
  stateAfter F p e w v (e - 1)

lemma liftChain_dvd {p : ℕ} {F : ℕ → ℤ[X]} (hF : IsLifting p F) {x d : ℤ}
    (hd : IsBalancedDigit p d) (hx : (p : ℤ) ∣ x - d) :
    ∀ j, (p : ℤ) ^ (j + 1) ∣ liftChain F x j - d
  | 0 => by simpa [liftChain] using hx
  | j + 1 => by
    obtain ⟨y, hy⟩ := liftChain_dvd hF hd hx j
    have := hF (j + 1) (by omega) d y hd
    rw [liftChain, show liftChain F x j = d + p ^ (j + 1) * y by linear_combination hy]
    exact this

/-- The invariant of [GV23, Algorithm 1]: `w_{k,0} ≡ T_i (mod p^{k+1-i})` for `i ≤ k < e`
after `i` outer iterations ("`w_{i,j} = w_i (mod p^{j+1})`"). -/
theorem stateAfter_dvd {p : ℕ} (hp : 0 < p) {F : ℕ → ℤ[X]} (hF : IsLifting p F)
    {e v : ℕ} (T d : ℕ → ℤ) (hd : ∀ i < v, IsBalancedDigit p (d i))
    (hT : ∀ i < v, T i = d i + p * T (i + 1)) (w : ℤ) (hw : w = T 0) :
    ∀ i ≤ v, ∀ k, i ≤ k → k < e → (p : ℤ) ^ (k + 1 - i) ∣ stateAfter F p e w i k - T i := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  intro i
  induction i with
  | zero => intro _ k _ _; simp [stateAfter, hw]
  | succ i ih =>
    intro hi k hik hk
    have hiv : i < v := by omega
    have hW := ih (by omega) k (by omega) hk
    have hWi := ih (by omega) i le_rfl (by omega)
    rw [show i + 1 - i = 1 by omega, pow_one, hT i hiv] at hWi
    have hWi' : (p : ℤ) ∣ stateAfter F p e w i i - d i := by
      obtain ⟨c, hc⟩ := hWi; exact ⟨c + T (i + 1), by linear_combination hc⟩
    have hL := liftChain_dvd hF (hd i hiv) hWi' (k - i)
    rw [show k - i + 1 = k + 1 - i by omega] at hL
    obtain ⟨a, ha⟩ := hW
    obtain ⟨b, hb⟩ := hL
    obtain ⟨m, hm⟩ : ∃ m, k + 1 - i = m + 1 := ⟨k - i, by omega⟩
    rw [hm] at ha hb
    have hnum : stateAfter F p e w i k - liftChain F (stateAfter F p e w i i) (k - i)
        = p * (T (i + 1) + p ^ m * (a - b)) := by
      rw [hT i hiv] at ha; linear_combination ha - hb
    simp only [stateAfter, digitStep, show i < k ∧ k < e from ⟨by omega, hk⟩, and_self,
      ite_true, hnum, Int.mul_ediv_cancel_left _ hp0]
    rw [show k + 1 - (i + 1) = m by omega]
    exact ⟨a - b, by ring⟩

/-- **Theorem** (correctness of [GV23, Algorithm 1]). -/
theorem digitExtract_spec {p : ℕ} (hp : 0 < p) {F : ℕ → ℤ[X]} (hF : IsLifting p F)
    {e v : ℕ} (hve : v < e) (T d : ℕ → ℤ) (hd : ∀ i < v, IsBalancedDigit p (d i))
    (hT : ∀ i < v, T i = d i + p * T (i + 1)) (w : ℤ) (hw : w = T 0) :
    (p : ℤ) ^ (e - v) ∣ digitExtract F p e v w - T v := by
  have := stateAfter_dvd hp hF (e := e) T d hd hT w hw v le_rfl (e - 1) (by omega) (by omega)
  rwa [show e - 1 + 1 - v = e - v by omega] at this

/-- Balanced digit expansion: for odd `p` and `2|x - p^v z| < p^v`, `x` has `v` balanced digits
above which sits `z`. -/
theorem exists_balanced_expansion {p : ℕ} (hp : Odd p) :
    ∀ (v : ℕ) (x z : ℤ), 2 * |x - (p : ℤ) ^ v * z| < (p : ℤ) ^ v →
      ∃ T d : ℕ → ℤ, T 0 = x ∧ T v = z ∧ (∀ i < v, IsBalancedDigit p (d i)) ∧
        ∀ i < v, T i = d i + p * T (i + 1)
  | 0, x, z, h => by
    refine ⟨fun _ => x, fun _ => 0, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [pow_zero, one_mul] at h
    have : |x - z| < 1 := by linarith [abs_nonneg (x - z)]
    rw [abs_lt] at this; simp only; omega
  | v + 1, x, z, h => by
    have hp1 : 1 ≤ p := hp.pos
    have : NeZero p := ⟨by omega⟩
    set d₀ := centered ((x : ZMod p)) with hd₀
    have hd₀b : IsBalancedDigit p d₀ := by
      have := centered_mul_two_mem_Ioc ((x : ZMod p)); unfold IsBalancedDigit
      simp only [Set.mem_Ioc] at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hd₀b' : 2 * |d₀| < p := by
      unfold IsBalancedDigit at hd₀b
      obtain ⟨k, hk⟩ := hp
      rcases abs_cases d₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> push_cast [hk] at hd₀b ⊢ <;> omega
    have hdiv : (p : ℤ) ∣ x - d₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hd₀, centered_cast, sub_self]
    obtain ⟨x', hx'⟩ := hdiv
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    have hodd : Odd ((p : ℤ) ^ v) := by exact_mod_cast hp.pow
    have h' : 2 * |x' - (p : ℤ) ^ v * z| < (p : ℤ) ^ v := by
      have e1 : (p : ℤ) * (x' - p ^ v * z) = (x - p ^ (v + 1) * z) - d₀ := by
        rw [pow_succ]; linear_combination -hx'
      have e2 : (p : ℤ) * (2 * |x' - p ^ v * z|) < p * (p ^ v + 1) := by
        rw [← abs_of_pos hp0, mul_left_comm, ← abs_mul, abs_of_pos hp0, e1]
        have := abs_sub (x - p ^ (v + 1) * z) d₀
        rw [pow_succ] at h this ⊢
        nlinarith
      have e3 : 2 * |x' - (p : ℤ) ^ v * z| ≤ p ^ v := by
        have := lt_of_mul_lt_mul_left e2 hp0.le; omega
      rcases e3.lt_or_eq with h3 | h3
      · exact h3
      · exfalso; rw [← h3] at hodd; exact (Int.not_odd_iff_even.2 ⟨_, two_mul _⟩) hodd
    obtain ⟨T, d, hT0, hTv, hd, hT⟩ := exists_balanced_expansion hp v x' z h'
    refine ⟨fun i => Nat.casesOn i x T, fun i => Nat.casesOn i d₀ d, rfl, hTv, ?_, ?_⟩
    · intro i hi; cases i with
      | zero => exact hd₀b
      | succ i => exact hd i (by omega)
    · intro i hi; cases i with
      | zero => simp only; rw [hT0]; linear_combination hx'
      | succ i => exact hT i (by omega)

/-- For odd `p`, `2|w − p^v·⌊w/p^v⌉| < p^v` (no ties since `p^v` is odd). -/
lemma two_mul_abs_sub_roundDivInt {p : ℕ} (hp : Odd p) (v : ℕ) (w : ℤ) :
    2 * |w - (p : ℤ) ^ v * roundDivInt (p ^ v) w| < (p : ℤ) ^ v := by
  have hp0 : 0 < p := hp.pos
  have hpv : (0 : ℚ) < (p : ℚ) ^ v := by positivity
  set z := roundDivInt (p ^ v) w with hz
  have h1 := abs_sub_round ((w : ℚ) / ((p ^ v : ℕ) : ℚ))
  have h2 : 2 * |((w - (p : ℤ) ^ v * z : ℤ) : ℚ)| ≤ (p : ℚ) ^ v := by
    have : ((w - (p : ℤ) ^ v * z : ℤ) : ℚ) = (p : ℚ) ^ v * ((w : ℚ) / ((p ^ v : ℕ) : ℚ) - z) := by
      push_cast; field_simp
    rw [this, abs_mul, abs_of_pos hpv, hz, roundDivInt]
    nlinarith
  have h3 : 2 * |w - (p : ℤ) ^ v * z| ≤ (p : ℤ) ^ v := by exact_mod_cast h2
  have hodd : Odd ((p : ℤ) ^ v) := by exact_mod_cast hp.pow
  rcases h3.lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h] at hodd; exact (Int.not_odd_iff_even.2 ⟨_, two_mul _⟩) hodd

/-- **Theorem** ([GV23, §6]: digit extraction computes `⌊w/p^v⌉ (mod p^{e−v})` for odd `p`). -/
theorem digitExtract_roundDivInt {p : ℕ} (hp : Odd p) {F : ℕ → ℤ[X]} (hF : IsLifting p F)
    {e v : ℕ} (hve : v < e) (w : ℤ) :
    (p : ℤ) ^ (e - v) ∣ digitExtract F p e v w - roundDivInt (p ^ v) w := by
  obtain ⟨T, d, hT0, hTv, hd, hT⟩ :=
    exists_balanced_expansion hp v w _ (two_mul_abs_sub_roundDivInt hp v w)
  have := digitExtract_spec hp.pos hF hve T d hd hT w hT0.symm
  rwa [hTv] at this

/-- `G_e(w₀ + p·w₁) ≡ w₀ (mod p^e)` for balanced `w₀` ([GV23, Lemma 4]). -/
def IsDigitRetain (p : ℕ) (G : ℕ → ℤ[X]) : Prop :=
  ∀ e, ∀ w₀ w₁ : ℤ, IsBalancedDigit p w₀ → (p : ℤ) ^ e ∣ (G e).eval (w₀ + p * w₁) - w₀

/-- **Definition** (the lowest digit retain polynomials `G_e` of [GV23, Lemma 4]). -/
noncomputable def digitRetainPoly (p : ℕ) [Fact p.Prime] (e : ℕ) : ℤ[X] :=
  (exists_digitRetainPoly p e).choose

lemma natDegree_digitRetainPoly_le (p : ℕ) [Fact p.Prime] (e : ℕ) :
    (digitRetainPoly p e).natDegree ≤ (e - 1) * (p - 1) + 1 :=
  (exists_digitRetainPoly p e).choose_spec.1

lemma isDigitRetain_digitRetainPoly (p : ℕ) [Fact p.Prime] :
    IsDigitRetain p (digitRetainPoly p) :=
  fun e => (exists_digitRetainPoly p e).choose_spec.2

/-- **Algorithm** (the variable `z` of [GV23, Algorithm 2] after `i` iterations). -/
noncomputable def chenHanZ (F G : ℕ → ℤ[X]) (p e v : ℕ) (w : ℤ) : ℕ → ℤ
  | 0 => w
  | i + 1 => (chenHanZ F G p e v w i - (G (e - i)).eval (stateAfter F p v w i i)) / p

/-- **Algorithm** (Chen/Han digit extraction, [GV23, §6.2, Algorithm 2]). -/
noncomputable def digitExtractCH (F G : ℕ → ℤ[X]) (p e v : ℕ) (w : ℤ) : ℤ :=
  chenHanZ F G p e v w v

/-- **Theorem** (correctness of [GV23, Algorithm 2]). -/
theorem digitExtractCH_spec {p : ℕ} (hp : 0 < p) {F G : ℕ → ℤ[X]} (hF : IsLifting p F)
    (hG : IsDigitRetain p G) {e v : ℕ} (hve : v ≤ e) (T d : ℕ → ℤ)
    (hd : ∀ i < v, IsBalancedDigit p (d i)) (hT : ∀ i < v, T i = d i + p * T (i + 1)) (w : ℤ)
    (hw : w = T 0) :
    (p : ℤ) ^ (e - v) ∣ digitExtractCH F G p e v w - T v := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have inv : ∀ i ≤ v, (p : ℤ) ^ (e - i) ∣ chenHanZ F G p e v w i - T i := by
    intro i
    induction i with
    | zero => intro _; simp [chenHanZ, hw]
    | succ i ih =>
      intro hi
      have hiv : i < v := by omega
      -- `w_{i,0} ≡ d_i (mod p)`
      have hWi := stateAfter_dvd hp hF (e := v) T d hd hT w hw i (by omega) i le_rfl hiv
      rw [show i + 1 - i = 1 by omega, pow_one, hT i hiv] at hWi
      obtain ⟨c, hc⟩ := hWi
      have hGi := hG (e - i) (d i) (c + T (i + 1)) (hd i hiv)
      rw [show d i + p * (c + T (i + 1)) = stateAfter F p v w i i by linear_combination -hc]
        at hGi
      obtain ⟨a, ha⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := hGi
      obtain ⟨m, hm⟩ : ∃ m, e - i = m + 1 := ⟨e - i - 1, by omega⟩
      rw [hm] at ha hb
      have hnum : chenHanZ F G p e v w i - (G (e - i)).eval (stateAfter F p v w i i)
          = p * (T (i + 1) + p ^ m * (a - b)) := by
        rw [hT i hiv] at ha; rw [hm]; linear_combination ha - hb
      simp only [chenHanZ, hnum, Int.mul_ediv_cancel_left _ hp0]
      rw [show e - (i + 1) = m by omega]
      exact ⟨a - b, by ring⟩
  exact inv v le_rfl

/-- **Theorem** ([GV23, §6.2]: Algorithm 2 computes `⌊w/p^v⌉ (mod p^{e−v})` for odd `p`). -/
theorem digitExtractCH_roundDivInt {p : ℕ} (hp : Odd p) {F G : ℕ → ℤ[X]} (hF : IsLifting p F)
    (hG : IsDigitRetain p G) {e v : ℕ} (hve : v ≤ e) (w : ℤ) :
    (p : ℤ) ^ (e - v) ∣ digitExtractCH F G p e v w - roundDivInt (p ^ v) w := by
  obtain ⟨T, d, hT0, hTv, hd, hT⟩ :=
    exists_balanced_expansion hp v w _ (two_mul_abs_sub_roundDivInt hp v w)
  have := digitExtractCH_spec hp.pos hF hG hve T d hd hT w hT0.symm
  rwa [hTv] at this

end FheSchemes
