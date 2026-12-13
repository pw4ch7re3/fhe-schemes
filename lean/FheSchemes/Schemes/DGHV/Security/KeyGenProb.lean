/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.KeyStructure
import FheSchemes.Common.Probability.MaxDecomp
import FheSchemes.Common.Probability.FiniteCoins
import FheSchemes.Common.PowerSum

/-!
# KeyGen succeeds with constant probability ([DGHV10, §4.1, Step 1])

[DGHV10, §4.1, Step 1] says that the solver's key equals a KeyGen key "if `r_p(x_0)` happens to
be even", and §4.1.1 calls this a "probability-½ 'good event' `G`". Neither probability is
computed in the paper: `x_0` is the largest of `τ + 1` samples, so its quotient and remainder are
not uniform. We prove an explicit lower bound.

* `Coin`, `xOf`, `dist_eq_map`, `prob_iid_dist`: a sample of `D_{γ,ρ}(p)` is `q·p + r(j)` for
  uniform coins `(q, j)`, so probabilities over `τ + 1` samples are counts of coin vectors.
* `am`, `le_am`: the index of the largest sample is also an index of a largest quotient
  (when `2·2^ρ ≤ p`).
* `prob_keyGood_ge`: `Pr[x_0 odd ∧ r_p(x_0) even] ≥ ¼·(1 − 2^{−ρ})·(1 − 2(τ+1)/N)` with
  `N = qCount γ p` the number of quotients. The proof counts the coin vectors whose largest
  quotient is unique, odd, and whose remainder is even (`MaxDecomp.split_le_sum`).
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset MaxDecomp PowerSum
open scoped Classical

variable (γ ρ p : ℕ)

/-- The coins of one sample of `D_{γ,ρ}(p)`: a quotient and a noise index. -/
abbrev Coin := Fin (qCount γ p) × Fin (rCount ρ)

/-- The sample `q·p + r` drawn with coins `(q, j)`. -/
def xOf (a : Coin γ ρ p) : ℤ := ((a.1 : ℕ) : ℤ) * p + noiseOf ρ a.2

theorem dist_eq_map : ApproxGCD.dist γ ρ p = (uniform (Coin γ ρ p)).map (xOf γ ρ p) := by
  rw [uniform_prod, PMF.map_bind]
  unfold ApproxGCD.dist noise
  congr 1; funext q
  rw [PMF.map_comp, PMF.map_comp]; rfl

theorem prob_iid_dist (n : ℕ) (E : Set (Fin n → ℤ)) :
    prob (iid (ApproxGCD.dist γ ρ p) n) E =
      ((univ.filter fun c : Fin n → Coin γ ρ p => (fun i => xOf γ ρ p (c i)) ∈ E).card : ℝ) /
        ((qCount γ p * rCount ρ : ℕ) : ℝ) ^ n := by
  rw [dist_eq_map, iid_map, prob_map, iid_uniform, prob_uniform]
  congr 1
  simp [Fintype.card_fun, Fintype.card_prod]

variable {γ ρ p}

lemma quot_le_of_le (h2 : 2 * 2 ^ ρ ≤ p) {a b : Coin γ ρ p} (h : xOf γ ρ p a ≤ xOf γ ρ p b) :
    (a.1 : ℕ) ≤ b.1 := by
  by_contra hlt
  push Not at hlt
  have h1 : ((b.1 : ℕ) : ℤ) + 1 ≤ (a.1 : ℕ) := by exact_mod_cast hlt
  have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℤ) p)
  have ha := abs_lt.mp (abs_noiseOf_lt ρ a.2)
  have hb := abs_lt.mp (abs_noiseOf_lt ρ b.2)
  have h2' : 2 * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast h2
  unfold xOf at h
  nlinarith

variable (γ ρ p) in
/-- The index of the largest sample (KeyGen's "relabel so that `x_0` is the largest"). -/
noncomputable def am {n : ℕ} (c : Fin (n + 1) → Coin γ ρ p) : Fin (n + 1) :=
  argmax fun i => xOf γ ρ p (c i)

lemma le_am (h2 : 2 * 2 ^ ρ ≤ p) {n : ℕ} (c : Fin (n + 1) → Coin γ ρ p) (i : Fin (n + 1)) :
    ((c i).1 : ℕ) ≤ (c (am γ ρ p c)).1 :=
  quot_le_of_le h2 (le_argmax (fun i => xOf γ ρ p (c i)) i)

lemma relabel_xOf {n : ℕ} (c : Fin (n + 1) → Coin γ ρ p) :
    relabel (fun i => xOf γ ρ p (c i)) = fun i => xOf γ ρ p ((c ∘ Equiv.swap 0 (am γ ρ p c)) i) :=
  rfl

variable (γ ρ p) in
/-- A coin giving an odd sample with even remainder. -/
def goodC (a : Coin γ ρ p) : Prop := Odd (xOf γ ρ p a) ∧ Even (rp p (xOf γ ρ p a))

lemma keyGood_iff {n : ℕ} (c : Fin (n + 1) → Coin γ ρ p) :
    keyGood p (fun i => xOf γ ρ p (c i)) ↔ goodC γ ρ p (c (am γ ρ p c)) := by
  unfold keyGood goodC
  rw [relabel_xOf]
  simp [am]

lemma goodC_iff (hp : Odd p) (h2 : 2 * 2 ^ ρ < p) (a : Coin γ ρ p) :
    goodC γ ρ p a ↔ Odd ((a.1 : ℕ)) ∧ Even (noiseOf ρ a.2) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  unfold goodC xOf
  rw [rp_mul_add _ _ (by
    have := abs_noiseOf_lt ρ a.2
    have : 2 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h2
    linarith)]
  have hpo : Odd (p : ℤ) := by exact_mod_cast hp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hq
    rw [Nat.not_odd_iff_even] at hq
    have hq' : Even ((a.1 : ℕ) : ℤ) := by exact_mod_cast hq
    exact (Int.not_even_iff_odd.mpr h1) ((hq'.mul_right _).add h2)
  · rintro ⟨h1, h2⟩
    have hq' : Odd ((a.1 : ℕ) : ℤ) := by exact_mod_cast h1
    exact ⟨(hq'.mul hpo).add_even h2, h2⟩

lemma card_fin_lt {N v : ℕ} (hv : v ≤ N) :
    (univ.filter fun i : Fin N => (i : ℕ) < v).card = v := by
  have : (univ.filter fun i : Fin N => (i : ℕ) < v).map Fin.valEmbedding = range v := by
    ext x; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

lemma card_coin_lt {v : ℕ} (hv : v ≤ qCount γ p) :
    (univ.filter fun a : Coin γ ρ p => (a.1 : ℕ) < v).card = v * rCount ρ := by
  have : (univ.filter fun a : Coin γ ρ p => (a.1 : ℕ) < v) =
      (univ.filter fun i : Fin (qCount γ p) => (i : ℕ) < v) ×ˢ univ := by
    ext a; simp
  rw [this, card_product, card_fin_lt hv, card_univ, Fintype.card_fin]

lemma card_even_noise (hρ : 1 ≤ ρ) :
    (univ.filter fun j : Fin (rCount ρ) => Even (noiseOf ρ j)).card = 2 ^ ρ - 1 := by
  have hodd : Odd ((2 ^ ρ - 1 : ℕ) : ℤ) := by
    have : Odd (2 ^ ρ - 1 : ℕ) := by
      obtain ⟨k, hk⟩ : ∃ k, ρ = k + 1 := ⟨ρ - 1, by omega⟩
      subst hk
      refine ⟨2 ^ k - 1, ?_⟩
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]; omega
    exact_mod_cast this
  have e : (univ.filter fun j : Fin (rCount ρ) => Even (noiseOf ρ j)).map Fin.valEmbedding =
      (range (rCount ρ)).filter fun j => Odd j := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    have h2 : ((2 ^ ρ - 1 : ℕ) : ℤ) = (2 : ℤ) ^ ρ - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j.isLt, ?_⟩
      unfold noiseOf at hj
      rw [← h2] at hj
      have : Odd ((j : ℕ) : ℤ) := by
        have := hj.add_odd hodd
        simpa using this
      exact_mod_cast this
    · rintro ⟨hx, hxo⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      unfold noiseOf
      rw [← h2]
      have : Odd (x : ℤ) := by exact_mod_cast hxo
      exact this.sub_odd hodd
  rw [← card_map, e, card_odd_range]

/-- **`Pr[G]` is bounded below** ([DGHV10, §4.1, Step 1 and §4.1.1], with an explicit
constant): over `τ + 1` samples of `D_{γ,ρ}(p)`, the relabeled `x_0` is odd with even
remainder with probability at least `¼·(1 − 2^{−ρ})·(1 − 2(τ+1)/N)`, `N = qCount γ p`. -/
theorem prob_keyGood_ge (τ : ℕ) (hp : Odd p) (h2 : 2 * 2 ^ ρ < p) (hρ : 1 ≤ ρ) :
    (1 / 4) * (1 - 1 / 2 ^ ρ) * (1 - 2 * (τ + 1) / (qCount γ p : ℝ)) ≤
      prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} := by
  set N := qCount γ p
  set M := rCount ρ
  rw [prob_iid_dist]
  simp only [Set.mem_setOf_eq]
  -- the count of good coin vectors
  have hsplit := split_le_sum (n := τ) (fun a : Coin γ ρ p => (a.1 : ℕ)) (am γ ρ p)
    (le_am h2.le) (fun c => if goodC γ ρ p (c 0) then (1 : ℝ) else 0)
    (fun c => by split_ifs <;> norm_num)
  have hrhs : ∑ c : Fin (τ + 1) → Coin γ ρ p,
      (if goodC γ ρ p ((c ∘ Equiv.swap 0 (am γ ρ p c)) 0) then (1 : ℝ) else 0) =
      ((univ.filter fun c : Fin (τ + 1) → Coin γ ρ p =>
        keyGood p (fun i => xOf γ ρ p (c i))).card : ℝ) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [keyGood_iff]; simp
  rw [hrhs] at hsplit
  have hinner : ∀ a : Coin γ ρ p, ∑ r : Fin τ → Coin γ ρ p,
      (if (∀ i, ((r i).1 : ℕ) < a.1) then
        (if goodC γ ρ p ((Fin.cons a r : Fin (τ + 1) → Coin γ ρ p) 0) then (1 : ℝ) else 0)
        else 0) =
      (if goodC γ ρ p a then 1 else 0) * (((a.1 : ℕ) * M : ℕ) : ℝ) ^ τ := by
    intro a
    simp only [Fin.cons_zero]
    rw [← card_coin_lt (ρ := ρ) (le_of_lt (a.1.isLt)), ← Nat.cast_pow,
      ← card_pi_filter (n := τ)]
    rw [natCast_card_filter, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  simp_rw [hinner] at hsplit
  -- evaluate the sum over good coins
  have hgood : ∑ a : Coin γ ρ p, (if goodC γ ρ p a then (1 : ℝ) else 0) *
      (((a.1 : ℕ) * M : ℕ) : ℝ) ^ τ =
      (2 ^ ρ - 1 : ℕ) * (M : ℝ) ^ τ *
        ∑ v ∈ (range N).filter (fun v => Odd v), (v : ℝ) ^ τ := by
    rw [Fintype.sum_prod_type]
    trans ∑ q : Fin N, (if Odd (q : ℕ) then ((q : ℕ) : ℝ) ^ τ else 0) *
        ((2 ^ ρ - 1 : ℕ) * (M : ℝ) ^ τ)
    · refine sum_congr rfl fun q _ => ?_
      simp only [goodC_iff hp h2]
      by_cases hq : Odd (q : ℕ)
      · simp only [hq, true_and, if_true]
        rw [← sum_mul, ← natCast_card_filter, card_even_noise hρ]
        push_cast; ring
      · simp [hq]
    · rw [← sum_mul, mul_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun v => if Odd v then (v : ℝ) ^ τ else 0), sum_filter]
  rw [hgood] at hsplit
  -- numeric bounds
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hM : (M : ℝ) = 2 * 2 ^ ρ - 1 := by
    show ((2 * (2 ^ ρ - 1) + 1 : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub Nat.one_le_two_pow]; ring
  have hE : ((2 ^ ρ - 1 : ℕ) : ℝ) = 2 ^ ρ - 1 := by
    push_cast [Nat.cast_sub Nat.one_le_two_pow]; ring
  have hall := sum_pow_ge' τ N hN1
  have hodd := sum_pow_odd_ge τ N
  set S := ∑ v ∈ (range N).filter (fun v => Odd v), (v : ℝ) ^ τ
  set T := ∑ v ∈ range N, (v : ℝ) ^ τ
  have h2r : (2 : ℝ) ≤ 2 ^ ρ := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hρ; simpa using this
  have hMpos : (0 : ℝ) < M := by rw [hM]; linarith
  have hbern : 1 - (τ + 1 : ℝ) / N ≤ ((N - 1) / N : ℝ) ^ (τ + 1) := by
    have e : 1 + -(1 / (N : ℝ)) = (N - 1) / N := by field_simp; ring
    calc 1 - (τ + 1 : ℝ) / N = 1 + ((τ + 1 : ℕ) : ℝ) * -(1 / (N : ℝ)) := by push_cast; ring
      _ ≤ (1 + -(1 / (N : ℝ))) ^ (τ + 1) := one_add_mul_le_pow (by
          have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hNr
          linarith) (τ + 1)
      _ = _ := by rw [e]
  have hpowN : ((N - 1) / N : ℝ) ^ (τ + 1) = ((N : ℝ) - 1) ^ (τ + 1) / (N : ℝ) ^ (τ + 1) := by
    rw [div_pow]
  have hNpos : (0 : ℝ) < (N : ℝ) ^ (τ + 1) := by positivity
  -- prob ≥ (τ+1)·E·M^τ·S / (N M)^(τ+1)
  have key : ((τ : ℝ) + 1) * ((2 ^ ρ - 1 : ℕ) * (M : ℝ) ^ τ * S) /
      ((N * M : ℕ) : ℝ) ^ (τ + 1) ≤
      ((univ.filter fun c : Fin (τ + 1) → Coin γ ρ p =>
        keyGood p (fun i => xOf γ ρ p (c i))).card : ℝ) /
        ((N * M : ℕ) : ℝ) ^ (τ + 1) := by
    gcongr
  refine le_trans ?_ key
  rw [hE, Nat.cast_mul, mul_pow, pow_succ (M : ℝ) τ]
  have hS : ((τ : ℝ) + 1) * S ≥ ((N - 1 : ℝ) ^ (τ + 1) - (τ + 1) * (N : ℝ) ^ τ) / 2 := by
    nlinarith
  have hNτ : (N : ℝ) ^ τ * (τ + 1) / (N : ℝ) ^ (τ + 1) = (τ + 1) / N := by
    rw [pow_succ]; field_simp
  have hEM : (1 / 2 : ℝ) * (1 - 1 / 2 ^ ρ) ≤ (2 ^ ρ - 1) / M := by
    rw [hM]
    have : (1 / 2 : ℝ) * (1 - 1 / 2 ^ ρ) = (2 ^ ρ - 1) / (2 * 2 ^ ρ) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hEM0 : (0 : ℝ) ≤ (2 ^ ρ - 1) / M := div_nonneg (by linarith) hMpos.le
  have hfrac : ((τ : ℝ) + 1) * ((2 ^ ρ - 1) * (M : ℝ) ^ τ * S) /
      ((N : ℝ) ^ (τ + 1) * ((M : ℝ) ^ τ * M)) =
      ((2 ^ ρ - 1) / M) * (((τ : ℝ) + 1) * S / (N : ℝ) ^ (τ + 1)) := by
    field_simp
  rw [hfrac]
  have hinner2 : (1 / 2 : ℝ) * (1 - 2 * (τ + 1) / N) ≤ ((τ : ℝ) + 1) * S / (N : ℝ) ^ (τ + 1) := by
    rw [le_div_iff₀ hNpos]
    have : ((N - 1 : ℝ) ^ (τ + 1) - (τ + 1) * (N : ℝ) ^ τ) / 2 =
        (1 / 2) * (((N - 1) / N : ℝ) ^ (τ + 1) - (τ + 1) / N) * (N : ℝ) ^ (τ + 1) := by
      rw [hpowN, ← hNτ]; field_simp
    have h3 : (1 / 2 : ℝ) * (1 - 2 * (τ + 1) / N) * (N : ℝ) ^ (τ + 1) ≤
        (1 / 2) * (((N - 1) / N : ℝ) ^ (τ + 1) - (τ + 1) / N) * (N : ℝ) ^ (τ + 1) := by
      apply mul_le_mul_of_nonneg_right _ hNpos.le
      have : 1 - 2 * (τ + 1 : ℝ) / N = (1 - (τ + 1) / N) - (τ + 1) / N := by ring
      rw [this]; linarith
    linarith
  rcases le_or_gt 0 (1 - 2 * (τ + 1) / (N : ℝ)) with hpos | hneg
  · calc (1 / 4 : ℝ) * (1 - 1 / 2 ^ ρ) * (1 - 2 * (τ + 1) / N)
        = ((1 / 2) * (1 - 1 / 2 ^ ρ)) * ((1 / 2) * (1 - 2 * (τ + 1) / N)) := by ring
      _ ≤ ((2 ^ ρ - 1) / M) * (((τ : ℝ) + 1) * S / (N : ℝ) ^ (τ + 1)) := by
          apply mul_le_mul hEM hinner2 (by positivity) hEM0
  · have h0 : (0 : ℝ) ≤ ((2 ^ ρ - 1) / M) * (((τ : ℝ) + 1) * S / (N : ℝ) ^ (τ + 1)) := by
      apply mul_nonneg hEM0
      apply div_nonneg _ hNpos.le
      apply mul_nonneg (by positivity)
      exact sum_nonneg fun v _ => by positivity
    have : (1 / 4 : ℝ) * (1 - 1 / 2 ^ ρ) * (1 - 2 * (τ + 1) / N) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos _ hneg.le
      have : 1 / (2 : ℝ) ^ ρ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    linarith

end FheSchemes.DGHV
