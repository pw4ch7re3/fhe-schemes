/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.KeyGenProb
import FheSchemes.Schemes.DGHV.Security.Lemma43
import FheSchemes.Common.Probability.SubsetSumUniform

/-!
# Lemma 4.4 for the quotients of a KeyGen key ([DGHV10, Lemma 4.3 proof and Lemma 4.4])

Lemma 4.3 needs `Σ_{i∈S} q_i mod q_0` to be close to uniform, where `q_0 = q_p(x_0)` and
`q_i = q_p(x_i)` come from KeyGen. The paper applies Lemma 4.4 as if the `q_i` were uniform mod
`q_0` and independent of it; they are not (`x_0` is the largest sample). We bound the average
distance directly:

* `sigTV v u`: the statistical distance between `Σ_{i∈S} u_i mod v` (random `S`) and uniform;
* `sum_sigTV_le`: averaged over `u ∈ [0, v)^τ` it is at most `½·√(v/2^τ)` (Lemma 4.4);
* `sum_keyTV_le`: summed over all coin vectors of KeyGen with a good `x_0`, the distance for the
  relabeled key is at most `(τ+1)·|Coin|^{τ+1}·(½√(N/2^τ) + τ/N)`
  (`MaxDecomp.sum_le_split`: given `x_0`, the other quotients are `≤ q_0`; those `< q_0` are
  exactly uniform mod `q_0`, and some `= q_0` only with probability `≤ τ/N`).
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset MaxDecomp
open scoped Classical

/-- The distance of the subset-sum distribution `Σ_{i∈S} u_i mod q_0` from uniform (`0` for
`q_0 ≤ 0`). -/
noncomputable def sigTV {τ : ℕ} (q0 : ℤ) (u : Fin τ → ℤ) : ℝ :=
  if h : 0 < q0 then
    haveI : NeZero q0.toNat := ⟨by omega⟩
    (tv (sigmaDist q0 u) (uniform (ZMod q0.toNat))).toReal
  else 0

lemma tv_le_one {α : Type*} (P Q : PMF α) : tv P Q ≤ 1 := by
  unfold tv
  calc ∑' x, (P x - Q x) ≤ ∑' x, P x := ENNReal.tsum_le_tsum fun x => tsub_le_self
    _ = 1 := P.tsum_coe

lemma sigTV_nonneg {τ : ℕ} (q0 : ℤ) (u : Fin τ → ℤ) : 0 ≤ sigTV q0 u := by
  unfold sigTV; split_ifs <;> simp

lemma sigTV_le_one {τ : ℕ} (q0 : ℤ) (u : Fin τ → ℤ) : sigTV q0 u ≤ 1 := by
  unfold sigTV; split_ifs
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact tv_le_one _ _)
  · norm_num

/-- `sigmaDist` is LeftoverHash's `P_x` (subsets as indicator vectors). -/
lemma sigmaDist_toReal {τ : ℕ} {q0 : ℤ} [NeZero q0.toNat] (u : Fin τ → ℤ) (h : ZMod q0.toNat) :
    ((sigmaDist q0 u) h).toReal = LeftoverHash.dist (fun i => ((u i : ℤ) : ZMod q0.toNat)) h := by
  unfold sigmaDist LeftoverHash.dist
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniform_apply]
  rw [ENNReal.toReal_sum (fun b _ => by split_ifs <;> simp)]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_finset, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  push_cast
  congr 2
  refine Finset.card_nbij' (fun S j => decide (j ∈ S)) (fun b => univ.filter fun j => b j = true)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hS ⊢
    rw [hS, LeftoverHash.subsetSum, ← Finset.sum_filter]
    congr 1; ext j; simp
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
    rw [eq_comm, ← hb, LeftoverHash.subsetSum, ← Finset.sum_filter]
  · intro S _; ext j; simp
  · intro b _; funext j; simp

/-- **Lemma 4.4** in the form used here: summed over `g ∈ ℤ_{q_0}^τ`, the subset-sum distance
is at most `q_0^τ·½·√(q_0/2^τ)`. -/
theorem sum_sigTV_le {τ : ℕ} (q0 : ℤ) [NeZero q0.toNat] (hq0 : 0 < q0) :
    ∑ g : Fin τ → ZMod q0.toNat, sigTV q0 (fun i => ((g i).val : ℤ)) ≤
      (q0.toNat : ℝ) ^ τ * ((1 / 2) * √(q0.toNat / 2 ^ τ)) := by
  have h := LeftoverHash.expected_statDist_le (G := ZMod q0.toNat) (l := τ)
  rw [ZMod.card] at h
  have hv : (0 : ℝ) < (q0.toNat : ℝ) ^ τ := by
    have : 0 < q0.toNat := by omega
    positivity
  rw [div_le_iff₀ hv] at h
  have e : ∀ g : Fin τ → ZMod q0.toNat, sigTV q0 (fun i => ((g i).val : ℤ)) =
      (1 / 2) * ∑ h, |LeftoverHash.dist g h - 1 / (q0.toNat : ℝ)| := by
    intro g
    unfold sigTV
    rw [dif_pos hq0, tv_toReal_eq]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [sigmaDist_toReal]
    simp only [uniform_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    congr 3
    funext i
    simp
  simp_rw [e]
  rw [← Finset.mul_sum]
  nlinarith [Real.sqrt_nonneg ((q0.toNat : ℝ) / 2 ^ τ)]

/-- Quotient vectors `< q_0` are the elements of `ℤ_{q_0}^τ`. -/
lemma sum_lt_eq_sum_zmod {τ N : ℕ} (q0 : ℤ) [NeZero q0.toNat] (hN : q0.toNat ≤ N) :
    ∑ rq : Fin τ → Fin N, (if ∀ i, ((rq i : ℕ) : ℤ) < q0 then
        sigTV q0 (fun i => ((rq i : ℕ) : ℤ)) else 0) =
      ∑ g : Fin τ → ZMod q0.toNat, sigTV q0 (fun i => ((g i).val : ℤ)) := by
  rw [← Finset.sum_filter]
  have hlt : ∀ rq : Fin τ → Fin N, (∀ i, ((rq i : ℕ) : ℤ) < q0) ↔ ∀ i, (rq i : ℕ) < q0.toNat :=
    fun rq => forall_congr' fun i => by omega
  refine Finset.sum_nbij' (fun rq i => ((rq i : ℕ) : ZMod q0.toNat))
    (fun g i => ⟨(g i).val, (ZMod.val_lt (g i)).trans_le hN⟩) ?_ ?_ ?_ ?_ ?_
  · intro rq _; simp
  · intro g _
    simp only [mem_filter, mem_univ, true_and]
    intro i
    have := ZMod.val_lt (g i)
    omega
  · intro rq hrq
    simp only [mem_filter, mem_univ, true_and] at hrq
    funext i
    exact Fin.ext (ZMod.val_cast_of_lt ((hlt rq).mp hrq i))
  · intro g _
    funext i
    simp
  · intro rq hrq
    simp only [mem_filter, mem_univ, true_and] at hrq
    congr 1
    funext i
    rw [ZMod.val_cast_of_lt ((hlt rq).mp hrq i)]

/-- The noise coordinates of a coin vector only multiply sums of quotient functions. -/
lemma sum_coin_quot {τ : ℕ} {γ ρ p : ℕ} (f : (Fin τ → Fin (qCount γ p)) → ℝ) :
    ∑ r : Fin τ → Coin γ ρ p, f (fun i => (r i).1) =
      (rCount ρ : ℝ) ^ τ * ∑ rq : Fin τ → Fin (qCount γ p), f rq := by
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin τ) _ _).symm
    (fun x => f x.1) _ (fun x => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  simp

lemma pow_succ_sub_pow_mul_le {v N τ : ℕ} (hv : v + 1 ≤ N) :
    (N : ℝ) * (((v : ℝ) + 1) ^ τ - (v : ℝ) ^ τ) ≤ τ * (N : ℝ) ^ τ := by
  rcases τ with _ | k
  · simp
  · have h := PowerSum.pow_succ_sub_pow_le (a := (v : ℝ) + 1) (b := v) (by positivity)
      (by linarith) k
    have hN : (v : ℝ) + 1 ≤ N := by exact_mod_cast hv
    have h2 : ((v : ℝ) + 1) ^ k ≤ (N : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hN k
    have hN0 : (0 : ℝ) ≤ N := by positivity
    push_cast
    calc (N : ℝ) * (((v : ℝ) + 1) ^ (k + 1) - (v : ℝ) ^ (k + 1))
        ≤ N * ((k + 1) * (N : ℝ) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ hN0
          calc _ ≤ (k + 1) * ((v : ℝ) + 1) ^ k * ((v : ℝ) + 1 - v) := h
            _ = (k + 1) * ((v : ℝ) + 1) ^ k := by ring
            _ ≤ (k + 1) * (N : ℝ) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (k + 1) * (N : ℝ) ^ (k + 1) := by ring

/-- Quotient vectors `≤ v`: those `< v` plus at most `(v+1)^τ − v^τ` with distance `≤ 1`. -/
lemma sum_le_quot_bound {τ N : ℕ} (v : ℕ) (hv : v + 1 ≤ N) :
    N * ∑ rq : Fin τ → Fin N, (if ∀ i, (rq i : ℕ) ≤ v then
        sigTV (v : ℤ) (fun i => ((rq i : ℕ) : ℤ)) else 0) ≤
      N * (N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) + τ * (N : ℝ) ^ τ := by
  set s : (Fin τ → Fin N) → ℝ := fun rq => sigTV (v : ℤ) (fun i => ((rq i : ℕ) : ℤ))
  have hpt : ∀ rq : Fin τ → Fin N, (if ∀ i, (rq i : ℕ) ≤ v then s rq else 0) ≤
      (if ∀ i, ((rq i : ℕ) : ℤ) < (v : ℤ) then s rq else 0) +
        ((if ∀ i, (rq i : ℕ) ≤ v then 1 else 0) - (if ∀ i, (rq i : ℕ) < v then 1 else 0)) := by
    intro rq
    have h1 := sigTV_nonneg (v : ℤ) (fun i => ((rq i : ℕ) : ℤ))
    have h2 := sigTV_le_one (v : ℤ) (fun i => ((rq i : ℕ) : ℤ))
    by_cases hlt : ∀ i, (rq i : ℕ) < v
    · have hle : ∀ i, (rq i : ℕ) ≤ v := fun i => (hlt i).le
      have hlt' : ∀ i, ((rq i : ℕ) : ℤ) < (v : ℤ) := fun i => by exact_mod_cast hlt i
      simp [hle, hlt, hlt']
    · have hlt' : ¬ ∀ i, ((rq i : ℕ) : ℤ) < (v : ℤ) := fun h => hlt fun i => by exact_mod_cast h i
      simp only [hlt, hlt', if_false]
      split_ifs <;> simp [s]; linarith
  have hsum := Finset.sum_le_sum fun rq (_ : rq ∈ univ) => hpt rq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_boole] at hsum
  have hcle : ((univ.filter fun rq : Fin τ → Fin N => ∀ i, (rq i : ℕ) ≤ v).card : ℝ) =
      ((v : ℝ) + 1) ^ τ := by
    have := MaxDecomp.card_pi_filter (n := τ) (univ.filter fun i : Fin N => (i : ℕ) < v + 1)
    rw [card_fin_lt hv] at this
    have e : (univ.filter fun rq : Fin τ → Fin N => ∀ i, (rq i : ℕ) ≤ v) =
        univ.filter fun r : Fin τ → Fin N => ∀ i, r i ∈ univ.filter fun i : Fin N => (i : ℕ) < v + 1 := by
      ext r; simp
    rw [e, this]; push_cast; ring
  have hclt : ((univ.filter fun rq : Fin τ → Fin N => ∀ i, (rq i : ℕ) < v).card : ℝ) =
      (v : ℝ) ^ τ := by
    have := MaxDecomp.card_pi_filter (n := τ) (univ.filter fun i : Fin N => (i : ℕ) < v)
    rw [card_fin_lt (by omega : v ≤ N)] at this
    have e : (univ.filter fun rq : Fin τ → Fin N => ∀ i, (rq i : ℕ) < v) =
        univ.filter fun r : Fin τ → Fin N => ∀ i, r i ∈ univ.filter fun i : Fin N => (i : ℕ) < v := by
      ext r; simp
    rw [e, this]; push_cast; ring
  rw [hcle, hclt] at hsum
  have hmain : ∑ rq : Fin τ → Fin N, (if ∀ i, ((rq i : ℕ) : ℤ) < (v : ℤ) then s rq else 0) ≤
      (N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst h0
      refine (Finset.sum_le_sum fun rq _ => ?_).trans_eq (Finset.sum_const_zero) |>.trans
        (by positivity)
      split_ifs <;> simp [s, sigTV]
    · have : NeZero ((v : ℤ).toNat) := ⟨by simp; omega⟩
      have hvN : (v : ℤ).toNat ≤ N := by simp; omega
      rw [sum_lt_eq_sum_zmod (v : ℤ) hvN]
      have hb := sum_sigTV_le (τ := τ) (v : ℤ) (by exact_mod_cast hpos)
      rw [show (((v : ℤ).toNat : ℕ) : ℝ) = v by simp] at hb
      refine hb.trans ?_
      have hvN' : (v : ℝ) ≤ N := by exact_mod_cast (by omega : v ≤ N)
      gcongr
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hd := pow_succ_sub_pow_mul_le (τ := τ) hv
  calc (N : ℝ) * ∑ rq : Fin τ → Fin N, (if ∀ i, (rq i : ℕ) ≤ v then s rq else 0)
      ≤ N * ((N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) + (((v : ℝ) + 1) ^ τ - (v : ℝ) ^ τ)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hN0
    _ ≤ _ := by nlinarith

section Coins

variable {γ ρ p : ℕ}

/-- The Lemma 4.4 distance of the key drawn with coins `c` (after KeyGen's relabeling):
`q_0 = q(x_0)` and `q_i = q(x_i)`. -/
noncomputable def keyTV {τ : ℕ} (c : Fin (τ + 1) → Coin γ ρ p) : ℝ :=
  sigTV (((c 0).1 : ℕ) : ℤ) (fun i => (((c i.succ).1 : ℕ) : ℤ))

/-- **Lemma 4.4 for KeyGen keys**: the subset-sum distance summed over all coin vectors (with
the relabeling that puts the largest sample first) is at most
`(τ+1)·|Coin|^{τ+1}·(½√(N/2^τ) + τ/N)`, `N = qCount γ p`. -/
theorem sum_keyTV_le (τ : ℕ) (h2 : 2 * 2 ^ ρ ≤ p) :
    ∑ c : Fin (τ + 1) → Coin γ ρ p, keyTV (c ∘ Equiv.swap 0 (am γ ρ p c)) ≤
      (τ + 1) * ((qCount γ p : ℝ) * rCount ρ) ^ (τ + 1) *
        ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) := by
  set N := qCount γ p
  set M := rCount ρ
  have hsplit := MaxDecomp.sum_le_split (n := τ) (fun a : Coin γ ρ p => (a.1 : ℕ))
    (am γ ρ p) (fun c i => le_am h2 c i) keyTV (fun c => sigTV_nonneg _ _)
  refine hsplit.trans ?_
  have hinner : ∀ a : Coin γ ρ p, (N : ℝ) * ∑ r : Fin τ → Coin γ ρ p,
      (if ∀ i, ((r i).1 : ℕ) ≤ (a.1 : ℕ) then keyTV (Fin.cons a r) else 0) ≤
      (M : ℝ) ^ τ * (N * (N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) + τ * (N : ℝ) ^ τ) := by
    intro a
    have e := sum_coin_quot (ρ := ρ) (fun rq : Fin τ → Fin N => if ∀ i, (rq i : ℕ) ≤ (a.1 : ℕ)
      then sigTV (((a.1 : ℕ)) : ℤ) (fun i => ((rq i : ℕ) : ℤ)) else 0)
    have e' : ∑ r : Fin τ → Coin γ ρ p,
        (if ∀ i, ((r i).1 : ℕ) ≤ (a.1 : ℕ) then keyTV (Fin.cons a r) else 0) =
        ∑ r : Fin τ → Coin γ ρ p, (if ∀ i, ((r i).1 : ℕ) ≤ (a.1 : ℕ) then
          sigTV (((a.1 : ℕ)) : ℤ) (fun i => (((r i).1 : ℕ) : ℤ)) else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [keyTV]
    rw [e', e]
    have hb := sum_le_quot_bound (τ := τ) (N := N) (a.1 : ℕ) a.1.isLt
    have hM : (0 : ℝ) ≤ (M : ℝ) ^ τ := by positivity
    calc (N : ℝ) * ((M : ℝ) ^ τ * _) = (M : ℝ) ^ τ * (N * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hM
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have : IsEmpty (Coin γ ρ p) := by
      rw [Coin]; exact isEmpty_prod.mpr (Or.inl (by show IsEmpty (Fin N); rw [hN]; infer_instance))
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ a : Coin γ ρ p, ∑ r : Fin τ → Coin γ ρ p,
      (if ∀ i, ((r i).1 : ℕ) ≤ (a.1 : ℕ) then keyTV (Fin.cons a r) else 0) ≤
      (N : ℝ) * M * ((M : ℝ) ^ τ * (N * (N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) +
        τ * (N : ℝ) ^ τ)) / N := by
    have := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Coin γ ρ p))) => hinner a
    rw [← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul] at this
    rw [le_div_iff₀ hNr]
    rw [Nat.cast_mul] at this
    linarith
  have hτ : (0 : ℝ) ≤ τ + 1 := by positivity
  calc ((τ : ℝ) + 1) * ∑ a : Coin γ ρ p, ∑ r : Fin τ → Coin γ ρ p,
        (if ∀ i, ((r i).1 : ℕ) ≤ (a.1 : ℕ) then keyTV (Fin.cons a r) else 0)
      ≤ (τ + 1) * ((N : ℝ) * M * ((M : ℝ) ^ τ * (N * (N : ℝ) ^ τ * ((1 / 2) * √(N / 2 ^ τ)) +
        τ * (N : ℝ) ^ τ)) / N) := mul_le_mul_of_nonneg_left hsum hτ
    _ = _ := by field_simp; ring

/-- Lemma 4.4's distance for a public key: `q_0 = q_p(x_0)` and `q_i = q_p(x_i)`. -/
noncomputable def pkTV (p : ℕ) {τ : ℕ} (pk : PublicKey τ) : ℝ :=
  sigTV (qp p pk.x0) (fun i => qp p (pk.x i))

lemma qp_xOf (h2 : 2 * 2 ^ ρ < p) (a : Coin γ ρ p) : qp p (xOf γ ρ p a) = ((a.1 : ℕ) : ℤ) := by
  have hp : 0 < p := by have := Nat.one_le_two_pow (n := ρ); omega
  have := abs_noiseOf_lt ρ a.2
  have h2' : 2 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h2
  exact qp_mul_add hp _ _ (by linarith)

lemma pkTV_xOf {τ : ℕ} (h2 : 2 * 2 ^ ρ < p) (c : Fin (τ + 1) → Coin γ ρ p) :
    pkTV p (pkOf (fun i => xOf γ ρ p (c i))) = keyTV (c ∘ Equiv.swap 0 (am γ ρ p c)) := by
  unfold pkTV pkOf keyTV
  rw [relabel_xOf]
  simp only [qp_xOf h2]

/-- **Markov**: over the samples of KeyGen (before conditioning), the relabeled key has
subset-sum distance above `σ` with probability at most `(τ+1)(½√(N/2^τ) + τ/N)/σ`. -/
theorem prob_pkTV_gt_le (τ : ℕ) (h2 : 2 * 2 ^ ρ < p) {σ : ℝ} (hσ : 0 < σ) :
    prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | σ < pkTV p (pkOf xs)} ≤
      (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ := by
  rw [prob_iid_dist]
  simp only [Set.mem_setOf_eq]
  set D : ℝ := ((qCount γ p * rCount ρ : ℕ) : ℝ) ^ (τ + 1)
  set K : ℝ := (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p)
  have hK : 0 ≤ K := by positivity
  have hsum := sum_keyTV_le (γ := γ) (ρ := ρ) (p := p) τ h2.le
  have hcount : σ * ((univ.filter fun c : Fin (τ + 1) → Coin γ ρ p =>
      σ < pkTV p (pkOf fun i => xOf γ ρ p (c i))).card : ℝ) ≤ D * K := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _c ∈ univ.filter (fun c : Fin (τ + 1) → Coin γ ρ p =>
          σ < pkTV p (pkOf fun i => xOf γ ρ p (c i))), σ
        ≤ ∑ c ∈ univ.filter (fun c : Fin (τ + 1) → Coin γ ρ p =>
          σ < pkTV p (pkOf fun i => xOf γ ρ p (c i))), keyTV (c ∘ Equiv.swap 0 (am γ ρ p c)) :=
          Finset.sum_le_sum fun c hc => by
            rw [mem_filter, pkTV_xOf h2] at hc; exact hc.2.le
      _ ≤ ∑ c : Fin (τ + 1) → Coin γ ρ p, keyTV (c ∘ Equiv.swap 0 (am γ ρ p c)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun c _ _ => sigTV_nonneg _ _
      _ ≤ D * K := by
          refine hsum.trans (le_of_eq ?_)
          simp only [D, K]; push_cast; ring
  rcases (show (0 : ℝ) ≤ D by positivity).eq_or_lt with hD | hD
  · rw [← hD, div_zero]; positivity
  · rw [div_le_div_iff₀ hD hσ]
    nlinarith

end Coins

/-- **Conditioning on `G`**: under KeyGen (which conditions on `keyGood`), the probability of a
bad key is at most its unconditioned probability divided by `Pr[keyGood]`. -/
theorem prob_keyGen_le {τ γ ρ p : ℕ}
    (hk : ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (ApproxGCD.dist γ ρ p) (τ + 1)).support)
    (E : Set (PublicKey τ)) :
    prob (keyGenDist γ ρ p hk) E ≤
      prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) (pkOf ⁻¹' E) /
        prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} := by
  unfold keyGenDist
  rw [prob_map, prob_filter]
  exact div_le_div_of_nonneg_right (prob_mono _ Set.inter_subset_right) (prob_nonneg _ _)

end FheSchemes.DGHV
