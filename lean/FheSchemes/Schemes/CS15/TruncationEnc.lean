/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Truncation

/-!
# Encryption with a truncated public key ([CS15, §5, item 1])

"In the encryption stage, given `ĉ := [Σ_{i∈S} x̂_i + ⌊x̂_1/2⌉m]_{x̂_0}` ... we have, for some
integer `k`: `Nĉ = Σ_{i∈S} x_i + (x_1/2)m − kx_0 + N Σ_{i∈S}(x̂_i − x_i/N) + Nm(⌊x̂_1/2⌉ −
x_1/(2N)) − kN(x̂_0 − x_0/N)`, which is equivalent to `r + ⌊p/2⌉m` modulo `p` for
`|r| ≤ (2^{ρ+1} + N)(τ + 1)`."

`trunc_enc_noise` proves this for every `N ≥ 1`. When `p ≤ 2(2^{ρ+1} + N)(τ + 1)` the bound
holds for the centered remainder. Otherwise, as in Lemma 4, the reduction multiple `k` is in
`[0, |S| + 1]`; `k = |S| + 1` forces `m = 1`, `x̂_i = x̂_0` (`i ∈ S`) and `x̂_1 = x̂_0`, and then
`Nĉ = N(1 − x̂_0)/2` has noise `(N − r_1 − (Nx̂_1 − x_1) − (p mod 2))/2`.
-/

namespace FheSchemes.CS15

set_option maxHeartbeats 3200000 in
/-- **[CS15, §5, item 1]** (encryption with the truncated key): `Nĉ = r + ⌊p/2⌉m mod p` with
`|r| ≤ (2^{ρ+1} + N)(τ + 1)`, for every `N ≥ 1` and every key pair. -/
theorem trunc_enc_noise {τ : ℕ} [NeZero τ] {ρ p N : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hp : 0 < p) (hN : 0 < N) (m : ZMod 2) (S : Finset (Fin τ)) :
    ∃ r, IsEncOf p (N * enc (truncPk N pk) m S) r m ∧
      |r| ≤ (2 ^ (ρ + 1) + N) * (τ + 1) := by
  obtain ⟨q0, r0, h0, hr0⟩ := hk.near0
  obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
  choose q r hx hq hr using hk.near
  have hτ : (1 : ℤ) ≤ τ := by exact_mod_cast NeZero.one_le
  set B : ℤ := 2 ^ ρ with hBdef
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB2 : (2 : ℤ) ^ (ρ + 1) = 2 * B := by rw [pow_succ]; ring
  rw [hB2]
  have hr0' : |r0| ≤ B - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
  have hr1' : |r1| ≤ B - 1 := by linarith [Int.lt_iff_add_one_le.mp hr1]
  have hr' : ∀ i, |r i| ≤ B - 1 := fun i => by linarith [Int.lt_iff_add_one_le.mp (hr i)]
  have hNz : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hb := two_mul_halfP p
  have hb0 : 0 ≤ (p : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
  have hb1 : (p : ℤ) % 2 ≤ 1 := by
    have := Int.emod_lt_of_pos (p : ℤ) (by norm_num : (0 : ℤ) < 2); omega
  set b := (p : ℤ) % 2
  set mv : ℤ := (m.val : ℤ) with hmv
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by simp only [mv]; exact_mod_cast val_le_one m
  -- the trivial case: `p` is at most twice the bound
  by_cases hpb : (p : ℤ) ≤ 2 * ((2 * B + N) * (τ + 1))
  · obtain ⟨Q, r', hQ, hr'⟩ := exists_centered_rem (Nat.cast_pos.mp hp0)
      (N * enc (truncPk N pk) m S - halfP p * mv)
    exact ⟨r', ⟨Q, by linarith⟩, by linarith⟩
  push Not at hpb
  -- notation for the truncated key
  set X0 := trunc N pk.x0
  set X : Fin τ → ℤ := fun i => trunc N (pk.x i)
  set d0 := (N : ℤ) * X0 - pk.x0
  have hd0 : 2 * |d0| ≤ N := trunc_err hN _
  have hd : ∀ i, 2 * |(N : ℤ) * X i - pk.x i| ≤ N := fun i => trunc_err hN _
  have hXle : ∀ i, X i ≤ X0 := fun i => trunc_mono hN (hk.le_x0 i)
  -- `x_1 ≥ p − (B − 1)`, so `N x̂_0` is large
  have hx1 : (p : ℤ) - (B - 1) ≤ pk.x 0 := by
    have ht0 : 0 ≤ t := by omega
    rw [h1, ht]; rw [abs_le] at hr1'; nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p)]
  have hx0big : (p : ℤ) - (B - 1) ≤ pk.x0 := le_trans hx1 (hk.le_x0 0)
  have hNX0 : 2 * ((N : ℤ) * X0) ≥ 2 * ((p : ℤ) - (B - 1)) - N := by
    have := neg_abs_le d0; simp only [d0] at this; linarith
  have hX0pos : 0 < X0 := by
    by_contra hneg; push Not at hneg
    have : (N : ℤ) * X0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    nlinarith
  -- lower bound on `x̂_i`: `2N x̂_i ≥ −2(B − 1) − N`
  have hXlo : ∀ i, 2 * ((N : ℤ) * X i) ≥ -2 * (B - 1) - N := fun i => by
    have h1 := hd i
    have h2 := neg_abs_le ((N : ℤ) * X i - pk.x i)
    have h3 := (abs_le.mp (hr' i)).1
    have h4 := mul_nonneg (hq i) (Nat.cast_nonneg (α := ℤ) p)
    have h5 := hx i
    linarith
  -- the encryption
  set h1v : ℤ := round ((X 0 : ℚ) / 2) with hh1v
  have hh1v' : h1v = (X 0 + 1) / 2 := round_intCast_div_two _
  set v : ℤ := (∑ i ∈ S, X i) + h1v * mv with hv
  obtain ⟨k, hk', hc1, hc2⟩ := centered_x0 hX0pos v
  have henc : enc (truncPk N pk) m S = centered ((v : ℤ) : ZMod X0.toNat) := rfl
  rw [henc]
  set s : ℤ := (S.card : ℤ) with hs
  have hsτ : s ≤ τ := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; rw [hs]; exact_mod_cast this
  have hs0 : 0 ≤ s := by positivity
  set A : ℤ := ∑ i ∈ S, (X i - X0) with hA
  have hA0 : A ≤ 0 := Finset.sum_nonpos fun i _ => by linarith [hXle i]
  have hAlo : 2 * ((N : ℤ) * A) ≥ -(s * (2 * ((N : ℤ) * X0) + 2 * (B - 1) + N)) := by
    have : ∀ i ∈ S, -(2 * ((N : ℤ) * X0) + 2 * (B - 1) + N) ≤ 2 * ((N : ℤ) * (X i - X0)) :=
      fun i _ => by have := hXlo i; nlinarith
    have := Finset.card_nsmul_le_sum S _ _ this
    simp only [nsmul_eq_mul] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum] at this
    rw [hA, hs]; linarith
  have hvA : v = A + s * X0 + h1v * mv := by
    rw [hv, hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs]; ring
  have hh : 2 * h1v ≤ X 0 + 1 ∧ X 0 ≤ 2 * h1v := by
    rw [hh1v']; constructor <;> omega
  have hh1v1 : 2 * h1v ≤ X 0 + 1 := hh.1
  have hh1vlo : X 0 ≤ 2 * h1v := hh.2
  have hh1vx : 2 * h1v ≤ X0 + 1 := by linarith [hXle 0]
  have hX0' : 0 ≤ X 0 := by
    have hx10 : (0 : ℤ) ≤ pk.x 0 := by nlinarith
    have h := trunc_mono hN hx10
    have h0' : trunc N 0 = 0 := by simp [trunc]
    rw [h0'] at h; exact h
  have hh0 : 0 ≤ h1v := by omega
  have hhm1 : 2 * (h1v * mv) ≤ X0 + 1 := by
    rcases zmod2_cases m with rfl | rfl
    · simp only [mv, ZMod.val_zero, Nat.cast_zero, mul_zero]; omega
    · simp only [mv, ZMod.val_one, Nat.cast_one, mul_one]; exact hh1vx
  set j := k + s with hj
  have hc : centered ((v : ℤ) : ZMod X0.toNat) = A + h1v * mv + j * X0 := by
    rw [hk', hvA, hj]; ring
  rw [hc] at hc1 hc2
  rw [hc]
  have hjlo : -1 ≤ j := by
    by_contra hlt; push Not at hlt
    have := mul_le_mul_of_nonneg_right (show j ≤ -2 by omega) hX0pos.le
    linarith only [this, hc1, hhm1, hA0, hX0pos]
  have hjhi : j ≤ s := by
    by_contra hlt; push Not at hlt
    have h1' := mul_le_mul_of_nonneg_right (show s + 1 ≤ j by omega) hX0pos.le
    have hhm0 : 0 ≤ h1v * mv := by
      rcases zmod2_cases m with rfl | rfl
      · simp only [mv, ZMod.val_zero, Nat.cast_zero, mul_zero]; rfl
      · simp only [mv, ZMod.val_one, Nat.cast_one, mul_one]; exact hh0
    -- `N(2ĉ) ≥ 2N x̂_0 − s(2(B − 1) + N) > N x̂_0`
    have e1 : (N : ℤ) * (2 * (A + h1v * mv + j * X0)) ≤ N * X0 :=
      by nlinarith
    have e2 : (N : ℤ) * (j * X0) ≥ (N : ℤ) * ((s + 1) * X0) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have e3 : (N : ℤ) * (h1v * mv) ≥ 0 := mul_nonneg (by positivity) hhm0
    have e4 : s * (2 * (B - 1) + N) ≤ τ * (2 * (B - 1) + N) :=
      mul_le_mul_of_nonneg_right hsτ (by linarith)
    have e5 : (N : ℤ) * (2 * (A + h1v * mv + j * X0)) =
        2 * (N * A) + 2 * (N * (h1v * mv)) + 2 * (N * (j * X0)) := by ring
    have e6 : (N : ℤ) * ((s + 1) * X0) = s * (N * X0) + N * X0 := by ring
    nlinarith
  -- the noise
  have hdS : ∀ i ∈ S, (N : ℤ) * X i = q i * p + r i + ((N : ℤ) * X i - pk.x i) := fun i _ => by
    rw [← hx i]; ring
  set dS : ℤ := ∑ i ∈ S, ((N : ℤ) * X i - pk.x i) with hdSdef
  have hdSb : 2 * |dS| ≤ s * N := by
    calc 2 * |dS| ≤ 2 * ∑ i ∈ S, |(N : ℤ) * X i - pk.x i| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, 2 * |(N : ℤ) * X i - pk.x i| := by rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, (N : ℤ) := Finset.sum_le_sum fun i _ => hd i
      _ = s * N := by rw [Finset.sum_const, nsmul_eq_mul, hs]
  have hrS : |∑ i ∈ S, r i| ≤ s * (B - 1) := by
    calc _ ≤ ∑ i ∈ S, |r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (B - 1) := Finset.sum_le_sum fun i _ => hr' i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hs]
  have hNS : (N : ℤ) * ∑ i ∈ S, X i = (∑ i ∈ S, q i) * p + ∑ i ∈ S, r i + dS := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hdS, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_mul]
  set d1 := (N : ℤ) * X 0 - pk.x 0
  have hd1 : 2 * |d1| ≤ N := hd 0
  have hx1' : (N : ℤ) * X 0 = (2 * t + 1) * p + r1 + d1 := by
    simp only [d1]; rw [h1, ht]; ring
  rcases eq_or_lt_of_le hjlo with hj1 | hj0
  · -- `j = −1`: `A = 0`, `m = 1`, `x̂_1 = x̂_0`
    have hA' : A = 0 := by
      have : -X0 < 2 * A + 2 * (h1v * mv) - 2 * X0 := by rw [← hj1] at hc1; linarith
      have : -1 < 2 * A := by linarith
      omega
    have hm1 : mv = 1 := by
      by_contra hne
      have : mv = 0 := by omega
      rw [this, mul_zero] at hc1; rw [← hj1, hA'] at hc1; linarith
    rw [hm1, ← hj1, hA'] at hc1
    have hX1 : X 0 = X0 := by have := hXle 0; omega
    have h2h : 2 * h1v = X0 + 1 := by omega
    refine ⟨N * (A + h1v * mv + j * X0) - (-t - 1) * p - halfP p * mv, ⟨-t - 1, by ring⟩, ?_⟩
    have hx1'' : (N : ℤ) * X0 = (2 * t + 1) * p + r1 + d1 := by rw [← hX1]; exact hx1'
    have e : 2 * ((N : ℤ) * (A + h1v * mv + j * X0) - (-t - 1) * p - halfP p * mv) =
        N - r1 - d1 - b := by
      rw [hA', hm1, ← hj1]
      have : 2 * ((N : ℤ) * (0 + h1v * 1 + -1 * X0) - (-t - 1) * p - halfP p * 1) =
          N * (2 * h1v) - 2 * (N * X0) + 2 * (t + 1) * p - 2 * halfP p := by ring
      rw [this, h2h, hb, mul_add, mul_one, hx1'']; ring
    have hd1' := abs_le.mp (show |d1| ≤ N by linarith [abs_nonneg d1])
    have hd1'' : -(N : ℤ) ≤ 2 * d1 ∧ 2 * d1 ≤ N := by
      have := neg_abs_le d1; have := le_abs_self d1; constructor <;> linarith
    have hr1'' := abs_le.mp hr1'
    rw [abs_le]
    have hτB : (0 : ℤ) ≤ (2 * B + N) * τ := by positivity
    constructor <;> nlinarith
  · -- `0 ≤ j ≤ s`, so `|k| ≤ τ`
    have hk2 : |k| ≤ s := by rw [abs_le]; omega
    -- `N ĥ = t p + ⌊p/2⌉ + e` with `2e = r_1 + d_1 + N g − b`, `g ∈ {0, 1}`
    set g := 2 * h1v - X 0
    have hg0 : 0 ≤ g := by omega
    have hg1 : g ≤ 1 := by omega
    set e := (N : ℤ) * h1v - t * p - halfP p
    have he : 2 * e = r1 + d1 + N * g - b := by
      have : 2 * ((N : ℤ) * h1v) = N * X 0 + N * g := by simp only [g]; ring
      simp only [e]; rw [mul_sub, mul_sub, this, hx1']; linear_combination (-1 : ℤ) * hb
    have heb : 2 * |e| ≤ B - 1 + N / 2 + N + 1 := by
      have hd1' : |d1| ≤ (N : ℤ) / 2 := by omega
      have hNg : (0 : ℤ) ≤ N * g := mul_nonneg (by positivity) hg0
      have hNg1 : (N : ℤ) * g ≤ N := by nlinarith
      have h2e : 2 * |e| = |r1 + d1 + N * g - b| := by
        rw [← he, abs_mul]; norm_num
      rw [h2e]
      calc |r1 + d1 + N * g - b| ≤ |r1| + |d1| + |(N : ℤ) * g| + |b| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ B - 1 + N / 2 + N + 1 := by
            rw [abs_of_nonneg hNg, abs_of_nonneg hb0]; linarith
    refine ⟨∑ i ∈ S, r i + dS + e * mv + k * (r0 + d0),
      ⟨∑ i ∈ S, q i + t * mv + k * q0, ?_⟩, ?_⟩
    · have hNj : (N : ℤ) * (A + h1v * mv + j * X0) = N * (∑ i ∈ S, X i) + (N * h1v) * mv +
          k * (N * X0) := by
        rw [hj, hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hs]; ring
      rw [hNj, hNS, show (N : ℤ) * h1v = t * p + halfP p + e by simp only [e]; ring,
        show (N : ℤ) * X0 = pk.x0 + d0 by simp only [d0]; ring, h0]
      ring
    · have hkr : 2 * |k * (r0 + d0)| ≤ s * (2 * (B - 1) + N) := by
        rw [abs_mul]
        have h2 : 2 * |r0 + d0| ≤ 2 * (B - 1) + N := by
          have := abs_add_le r0 d0; linarith
        have : |k| * (2 * |r0 + d0|) ≤ s * (2 * (B - 1) + N) :=
          mul_le_mul hk2 h2 (by positivity) hs0
        linarith
      have hem : |e * mv| ≤ |e| := by
        rw [abs_mul, abs_of_nonneg hmv0]; exact mul_le_of_le_one_right (abs_nonneg e) hmv1
      have htri : |∑ i ∈ S, r i + dS + e * mv + k * (r0 + d0)|
          ≤ |∑ i ∈ S, r i| + |dS| + |e * mv| + |k * (r0 + d0)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
      have hτs2 : s * (B - 1) ≤ τ * (B - 1) := mul_le_mul_of_nonneg_right hsτ (by linarith)
      have hτs3 : s * N ≤ τ * N := mul_le_mul_of_nonneg_right hsτ (by positivity)
      have hτs4 : s * (2 * (B - 1) + N) ≤ τ * (2 * (B - 1) + N) :=
        mul_le_mul_of_nonneg_right hsτ (by linarith)
      have hN2 : (N : ℤ) / 2 * 2 ≤ N := Int.ediv_mul_le _ (by norm_num)
      have : 2 * |∑ i ∈ S, r i + dS + e * mv + k * (r0 + d0)| ≤ 2 * ((2 * B + N) * (τ + 1)) := by
        nlinarith
      linarith

end FheSchemes.CS15
