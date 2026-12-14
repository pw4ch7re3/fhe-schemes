/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.KeyGenProb
import FheSchemes.Schemes.DGHV.Security.Reduction
import FheSchemes.Common.NearMultiples
import FheSchemes.Common.Probability.Trials

/-!
# Checking a candidate `p` (filling a gap in [DGHV10, §4.1.1])

[DGHV10, §4.1.1] repeats `B` "for `(8/ε)·ω(log λ)` times" but does not say which of the outputs
to return; a run on a bad public key may output anything. We let `B` check a candidate `p'`
against fresh samples:

* `verifyOK η ρ p' ys`: `p'` is an odd `η`-bit integer and every `y_j` is within `2^ρ` of a
  multiple of `p'` (`|r_{p'}(y_j)| < 2^ρ`);
* `verifyOK_self`: the secret `p` always passes;
* `prob_near_le`: for an odd `η`-bit `p' ≠ p`, one sample of `D_{γ,ρ}(p)` passes with
  probability at most `1/3 + 2^{ρ+2}/p' + (2^{ρ+2} + 1)/N` (`NearMultiples.card_near_le`; the
  `1/3` is `1/m` for `m = p'/gcd(p, p') ≥ 3`, since `p'` is odd and does not divide `p`);
* `prob_verify_wrong_le`: `L` samples, at most `β^L` with
  `β = 1/3 + 2^{ρ+2}/2^{η−1} + (2^{ρ+2} + 1)/N`.
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset
open scoped Classical

/-- **Algorithm** (checking a candidate): `p'` is an odd `η`-bit integer and every check sample
is within `2^ρ` of a multiple of `p'`. -/
def verifyOK (η ρ : ℕ) (p' : ℤ) {L : ℕ} (ys : Fin L → ℤ) : Prop :=
  Odd p' ∧ 2 ^ (η - 1) ≤ p' ∧ p' < 2 ^ η ∧ ∀ j, |rp p'.toNat (ys j)| < 2 ^ ρ

/-- The secret `p` passes the check on every sample vector of `D_{γ,ρ}(p)`. -/
theorem verifyOK_self {γ ρ η p L : ℕ} (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η)
    (h2 : 2 * 2 ^ ρ < p) {ys : Fin L → ℤ} (hys : ys ∈ (iid (ApproxGCD.dist γ ρ p) L).support) :
    verifyOK η ρ (p : ℤ) ys := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  refine ⟨by exact_mod_cast hp, by exact_mod_cast hlo, by exact_mod_cast hhi, fun j => ?_⟩
  obtain ⟨q, r, hqr, -, hr⟩ := mem_support_dist hp.pos (mem_support_iid _ L hys j)
  rw [Int.toNat_natCast, hqr, rp_mul_add _ _ (by
    have : 2 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h2
    linarith)]
  exact hr

/-- `m = p'/gcd(p, p') ≥ 3` for distinct odd `η`-bit `p, p'`. -/
lemma three_le_div_gcd {η p p' : ℕ} (hp : Odd p) (hp' : Odd p') (hne : p ≠ p')
    (hhi : p < 2 ^ η) (hlo' : 2 ^ (η - 1) ≤ p') : 3 ≤ p' / Nat.gcd p p' := by
  set g := Nat.gcd p p'
  set m := p' / g
  have hpm : p' = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p p')).symm
  have hmo : Odd m := by
    rw [hpm] at hp'; exact (Nat.odd_mul.mp hp').2
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hpm
    obtain ⟨c, hc⟩ : p' ∣ p := hpm ▸ Nat.gcd_dvd_left p p'
    have hco : Odd c := by rw [hc] at hp; exact (Nat.odd_mul.mp hp).2
    rcases hco with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at hc; exact hne hc
    · have h2η : 2 ^ η ≤ 2 * 2 ^ (η - 1) := by
        rcases Nat.eq_zero_or_pos η with h | h
        · subst h; simp
        · rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : p ≥ 3 * p' := by rw [hc]; nlinarith
      omega
  obtain ⟨k, hk⟩ := hmo
  omega

/-- **A wrong candidate passes one check sample with probability at most
`1/3 + 2^{ρ+2}/p' + (2^{ρ+2} + 1)/N`**, for a sample `q·p + r` with uniform coins
`q ∈ [0, N)`, `r ∈ (−2^ρ, 2^ρ)`. -/
theorem prob_near_le_coins {ρ η p p' N : ℕ} [Nonempty (Fin N × Fin (rCount ρ))] (hp : Odd p)
    (hp' : Odd p') (hne : p ≠ p') (hhi : p < 2 ^ η) (hlo' : 2 ^ (η - 1) ≤ p') (hN : 0 < N) :
    prob ((uniform (Fin N × Fin (rCount ρ))).map fun a => ((a.1 : ℕ) : ℤ) * p + noiseOf ρ a.2)
        {y | |rp p' y| < 2 ^ ρ} ≤
      1 / 3 + 2 ^ (ρ + 2) / (p' : ℝ) + (2 ^ (ρ + 2) + 1) / (N : ℝ) := by
  set M := rCount ρ
  set xF : Fin N × Fin M → ℤ := fun a => ((a.1 : ℕ) : ℤ) * p + noiseOf ρ a.2
  set g := Nat.gcd p p'
  set m := p' / g
  have hp0 := hp.pos
  have hp'0 := hp'.pos
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hp0
  have hpm : p' = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p p')).symm
  have hm3 : 3 ≤ m := three_le_div_gcd hp hp' hne hhi hlo'
  have hM : 0 < M := by simp [M, rCount]
  rw [prob_map, prob_uniform]
  -- the coins that pass have a near quotient
  have hsub : (univ.filter fun a : Fin N × Fin M => a ∈ xF ⁻¹' {y | |rp p' y| < 2 ^ ρ}) ⊆
      (univ.filter fun q : Fin N => ∃ t : ℤ, |(q : ℤ) * p - t * p'| < ((2 ^ (ρ + 1) : ℕ) : ℤ))
        ×ˢ univ := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_setOf_eq] at ha
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
    refine ⟨qp p' (xF a), ?_⟩
    have hr := rp_eq_sub hp' (xF a)
    have hn := abs_noiseOf_lt ρ a.2
    have e : ((a.1 : ℕ) : ℤ) * p - qp p' (xF a) * p' =
        rp p' (xF a) - noiseOf ρ a.2 := by
      rw [hr]; simp only [xF]; ring
    rw [e]
    push_cast
    calc |rp p' (xF a) - noiseOf ρ a.2|
        ≤ |rp p' (xF a)| + |noiseOf ρ a.2| := abs_sub _ _
      _ < 2 ^ ρ + 2 ^ ρ := add_lt_add ha hn
      _ = 2 ^ (ρ + 1) := by ring
  have hcard := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_fin] at hcard
  have hnear := NearMultiples.card_near_le (N := N) (2 ^ (ρ + 1)) hp0 hp'0
  have hc : ((univ.filter fun a : Fin N × Fin M =>
      a ∈ xF ⁻¹' {y | |rp p' y| < 2 ^ ρ}).card : ℝ) ≤
      ((2 * (2 ^ (ρ + 1) / g) + 1) * ((N - 1) / m + 1) * M : ℕ) := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_right _ hnear)
  have hcardC : (Fintype.card (Fin N × Fin M) : ℝ) = N * M := by
    simp [Fintype.card_prod, M]
  rw [hcardC]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hpmr : (p' : ℝ) = g * m := by exact_mod_cast hpm
  -- real bounds on the two floors
  have hK : (((2 ^ (ρ + 1) / g : ℕ)) : ℝ) ≤ 2 ^ (ρ + 1) / g := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 ^ (ρ + 1)) (n := g); simpa using this
  have hQ : ((((N - 1) / m : ℕ)) : ℝ) ≤ N / m := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    gcongr; exact_mod_cast Nat.sub_le N 1
  rw [div_le_iff₀ (by positivity)]
  refine hc.trans ?_
  push_cast
  set K : ℝ := (((2 ^ (ρ + 1) / g : ℕ)) : ℝ)
  set Q : ℝ := ((((N - 1) / m : ℕ)) : ℝ)
  have hK0 : 0 ≤ K := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  -- (2K + 1)(Q + 1) ≤ (2·2^{ρ+1}/g + 1)(N/m + 1)
  have h1 : (2 * K + 1) * (Q + 1) ≤ (2 * 2 ^ (ρ + 1) / g + 1) * (N / m + 1) := by
    have : 2 * K + 1 ≤ 2 * 2 ^ (ρ + 1) / g + 1 := by
      have : 2 * K ≤ 2 * (2 ^ (ρ + 1) / g) := by linarith
      rw [mul_div_assoc]; linarith
    gcongr
  have h2 : (2 * 2 ^ (ρ + 1) / g + 1) * (N / m + 1) ≤
      (1 / 3 + 2 ^ (ρ + 2) / (p' : ℝ) + (2 ^ (ρ + 2) + 1) / N) * N := by
    rw [hpmr]
    have hgm : (0 : ℝ) < g * m := by positivity
    have e1 : ((2 : ℝ) * 2 ^ (ρ + 1) / g + 1) * (N / m + 1) =
        2 ^ (ρ + 2) / (g * m) * N + N / m + 2 ^ (ρ + 2) / g + 1 := by
      field_simp; ring
    have e2 : ((1 : ℝ) / 3 + 2 ^ (ρ + 2) / (g * m : ℝ) + (2 ^ (ρ + 2) + 1) / N) * N =
        N / 3 + 2 ^ (ρ + 2) / (g * m) * N + (2 ^ (ρ + 2) + 1) := by
      field_simp
    rw [e1, e2]
    have : (N : ℝ) / m ≤ N / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hmr
    have : (2 : ℝ) ^ (ρ + 2) / g ≤ 2 ^ (ρ + 2) := div_le_self (by positivity) hgr
    linarith
  calc (2 * K + 1) * (Q + 1) * M ≤ (2 * 2 ^ (ρ + 1) / g + 1) * (N / m + 1) * M :=
        mul_le_mul_of_nonneg_right h1 hMr.le
    _ ≤ (1 / 3 + 2 ^ (ρ + 2) / (p' : ℝ) + (2 ^ (ρ + 2) + 1) / N) * N * M :=
        mul_le_mul_of_nonneg_right h2 hMr.le
    _ = _ := by ring

/-- **A wrong candidate passes one check sample with probability at most
`1/3 + 2^{ρ+2}/p' + (2^{ρ+2} + 1)/N`.** -/
theorem prob_near_le {γ ρ η p p' : ℕ} (hp : Odd p) (hp' : Odd p') (hne : p ≠ p')
    (hhi : p < 2 ^ η) (hlo' : 2 ^ (η - 1) ≤ p') (hN : 0 < qCount γ p) :
    prob (ApproxGCD.dist γ ρ p) {y | |rp p' y| < 2 ^ ρ} ≤
      1 / 3 + 2 ^ (ρ + 2) / (p' : ℝ) + (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ) := by
  haveI : Nonempty (Coin γ ρ p) := ⟨(⟨0, hN⟩, ⟨0, by simp [rCount]⟩)⟩
  rw [dist_eq_map]
  exact prob_near_le_coins hp hp' hne hhi hlo' hN

/-- **A wrong candidate passes `L` check samples with probability at most `β^L`**,
`β = 1/3 + 2^{ρ+2}/2^{η−1} + (2^{ρ+2} + 1)/N`. -/
theorem prob_verify_wrong_le {γ ρ η p : ℕ} (L : ℕ) (hp : Odd p) (hhi : p < 2 ^ η)
    (hN : 0 < qCount γ p) {p' : ℤ} (hne : p' ≠ p) :
    prob (iid (ApproxGCD.dist γ ρ p) L) {ys | verifyOK η ρ p' ys} ≤
      (1 / 3 + 2 ^ (ρ + 2) / 2 ^ (η - 1) + (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ)) ^ L := by
  by_cases h : Odd p' ∧ 2 ^ (η - 1) ≤ p' ∧ p' < 2 ^ η
  · obtain ⟨hodd, hlo, -⟩ := h
    have hpos : 0 ≤ p' := le_trans (by positivity) hlo
    set p'' := p'.toNat
    have hp'' : (p'' : ℤ) = p' := Int.toNat_of_nonneg hpos
    have hodd'' : Odd p'' := by rw [← hp''] at hodd; exact_mod_cast hodd
    have hlo'' : 2 ^ (η - 1) ≤ p'' := by
      have : ((2 ^ (η - 1) : ℕ) : ℤ) ≤ (p'' : ℤ) := by rw [hp'']; exact_mod_cast hlo
      exact_mod_cast this
    have hne'' : p ≠ p'' := by intro e; apply hne; rw [← hp'', e]
    have hsub : {ys : Fin L → ℤ | verifyOK η ρ p' ys} ⊆
        {ys | ∀ j, ys j ∈ {y | |rp p'' y| < 2 ^ ρ}} := fun ys hys => hys.2.2.2
    refine (prob_mono _ hsub).trans ((prob_iid_forall_le _ _ L).trans ?_)
    refine pow_le_pow_left₀ (prob_nonneg _ _) ((prob_near_le hp hodd'' hne'' hhi hlo'' hN).trans
      ?_) L
    have : (2 : ℝ) ^ (η - 1) ≤ p'' := by exact_mod_cast hlo''
    gcongr
  · have : {ys : Fin L → ℤ | verifyOK η ρ p' ys} = ∅ := by
      ext ys
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hv => h ⟨hv.1, hv.2.1, hv.2.2.1⟩
    rw [this]
    have : prob (iid (ApproxGCD.dist γ ρ p) L) (∅ : Set (Fin L → ℤ)) = 0 := by simp [prob]
    rw [this]
    positivity

end FheSchemes.DGHV
