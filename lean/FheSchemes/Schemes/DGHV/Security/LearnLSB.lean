/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.Lemma43
import FheSchemes.Common.Probability.Amplify

/-!
# Learn-LSB is a reliable parity oracle ([DGHV10, §4.1, Step 2 and §4.1.1])

"Subroutine Learn-LSB(z, pk): 1. For `j = 1` to `poly(λ)/ε` do: 2. Choose noise `r_j`, a bit
`m_j` and a random subset `S_j` 3. Set `c_j ← [z + m_j + 2r_j + 2Σ_{k∈S_j} x_k]_{x_0}`
4. Call `A` to get a prediction `a_j ← A(pk, c_j)` 5. Set `b_j ← a_j ⊕ parity(z) ⊕ m_j`
6. Output the majority vote among the `b_j`'s." ... "if `A` has a noticeable advantage in
guessing the encrypted bit under `pk` (and the conditions in Lemma 4.3 are met), then
Learn-LSB(z, pk) will return `[q_p(z)]_2` with overwhelming probability."

Formally, for a fixed public key and an attacker `A : ℤ → PMF (ZMod 2)`:
* `succ`: `Pr[A(Encrypt(pk, m)) = m]` for a uniform bit `m`;
* `vote`: one round of lines 2–5 (`c_j` is a sample of `C_pk(z + m_j)`);
* `learnLSB`: `k` independent rounds and the majority (line 6).

`learnLSB_correct`: if every `C_pk(z + m)` is within `δ` of `Encrypt(pk, [r_p(z)]_2 ⊕ m)`
(Lemma 4.3, `lemma_4_3`) and `succ ≥ 1/2 + η + δ`, then Learn-LSB errs with probability at
most `(1 − 2η²)^k`.
-/

namespace FheSchemes.DGHV

open PMF

section Generic

/-! ### Generic form

Learn-LSB only uses the scheme through `encD m` (`Encrypt(pk, m)`) and `cD x*` (`C_pk(x*)`), so
it is stated for arbitrary such distributions; [CMNT11, App. D] reuses it. -/

variable {C : Type*} (encD : ZMod 2 → PMF C) (cD : ℤ → PMF C) (A : C → PMF (ZMod 2))

/-- **Definition** (success probability of `A` on encryptions of a uniform bit). -/
noncomputable def succOf : ℝ :=
  probTrue ((uniform (ZMod 2)).bind fun m =>
    (encD m).bind fun c => (A c).map fun a => decide (a = m))

/-- **Algorithm** (Learn-LSB, lines 2–5): one vote `b_j = a_j ⊕ parity(z) ⊕ m_j`. -/
noncomputable def voteOf (z : ℤ) : PMF (ZMod 2) :=
  (uniform (ZMod 2)).bind fun mj =>
    (cD (z + (mj.val : ℤ))).bind fun c => (A c).map fun a => a + (z : ZMod 2) + mj

/-- The majority of `k` votes (ties go to `0`). -/
def majority {k : ℕ} (xs : Fin k → ZMod 2) : ZMod 2 :=
  if k < 2 * (Finset.univ.filter fun i => xs i = 1).card then 1 else 0

/-- **Algorithm** (Learn-LSB): majority of `k` independent votes. -/
noncomputable def learnLSBOf (k : ℕ) (z : ℤ) : PMF (ZMod 2) :=
  (iid (voteOf cD A z) k).map majority

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- More than half the votes equal to `t` make the majority `t`. -/
lemma majority_eq {k : ℕ} (xs : Fin k → ZMod 2) (t : ZMod 2)
    (h : k < 2 * (Finset.univ.filter fun i => xs i = t).card) : majority xs = t := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => xs i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hnot : (Finset.univ.filter fun i => ¬ xs i = 1) = Finset.univ.filter fun i => xs i = 0 := by
    ext i; rcases zmod2_cases (xs i) with h | h <;> simp [h]
  rw [hnot] at hsum
  unfold majority
  rcases zmod2_cases t with rfl | rfl
  · rw [if_neg]; omega
  · rw [if_pos h]

/-- `a + parity(z) + m = [q]_2` iff `a = [r]_2 + m`, for `z = q·p + r` with `p` odd. -/
lemma vote_iff {p : ℕ} (hp : Odd p) (q r : ℤ) (m a : ZMod 2) :
    a + ((q * p + r : ℤ) : ZMod 2) + m = (q : ZMod 2) ↔ a = (r : ZMod 2) + m := by
  rw [qp_parity hp q r]
  generalize ((q * p + r : ℤ) : ZMod 2) = Z
  generalize (r : ZMod 2) = R
  rcases zmod2_cases m with rfl | rfl <;> rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases Z with rfl | rfl <;> rcases zmod2_cases R with rfl | rfl <;> decide

/-- A vote is correct with probability `≥ succ − δ`. -/
theorem probTrue_voteOf_ge {p : ℕ} (hp : Odd p) (q r : ℤ) {δ : ℝ}
    (hδ : ∀ m : ZMod 2, (tv (cD (q * p + r + (m.val : ℤ)))
      (encD ((r : ZMod 2) + m))).toReal ≤ δ) :
    succOf encD A - δ ≤ probTrue ((voteOf cD A (q * p + r)).map fun b => decide (b = (q : ZMod 2))) := by
  have hv : (voteOf cD A (q * p + r)).map (fun b => decide (b = (q : ZMod 2))) =
      (uniform (ZMod 2)).bind fun m =>
        (cD (q * p + r + (m.val : ℤ))).bind fun c => (A c).map fun a =>
          decide (a = (r : ZMod 2) + m) := by
    unfold voteOf
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1; funext m; congr 1; funext c; congr 1; funext a
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr (vote_iff hp q r m a)
  rw [hv, probTrue_bind_uniform, succOf, probTrue_bind_uniform]
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  rw [hcard]
  have hsum : ∑ m : ZMod 2, probTrue ((encD m).bind fun c => (A c).map fun a =>
        decide (a = m)) =
      ∑ m : ZMod 2, probTrue ((encD ((r : ZMod 2) + m)).bind fun c => (A c).map
        fun a => decide (a = (r : ZMod 2) + m)) :=
    (Equiv.sum_comp (Equiv.addLeft ((r : ZMod 2))) (fun m => probTrue ((encD m).bind
      fun c => (A c).map fun a => decide (a = m)))).symm
  rw [hsum]
  have hle : ∀ m : ZMod 2, probTrue ((encD ((r : ZMod 2) + m)).bind fun c => (A c).map
        fun a => decide (a = (r : ZMod 2) + m)) ≤
      probTrue ((cD (q * p + r + (m.val : ℤ))).bind fun c => (A c).map fun a =>
        decide (a = (r : ZMod 2) + m)) + δ := fun m => by
    refine (probTrue_bind_le_add_tv _ _ _).trans (add_le_add le_rfl ?_)
    rw [tv_comm]; exact hδ m
  have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hle m
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- **Learn-LSB is correct** ([DGHV10, §4.1 and §4.1.1]): if every simulated ciphertext
`C_pk(z + m)` is `δ`-close to `Encrypt(pk, [r_p(z)]_2 ⊕ m)` (Lemma 4.3) and
`Pr[A(Encrypt(pk, m)) = m] ≥ 1/2 + η + δ` with `0 ≤ η ≤ 1/2`, then Learn-LSB(z, pk) with `k`
votes returns `[q_p(z)]_2` except with probability `≤ (1 − 2η²)^k`. -/
theorem learnLSBOf_correct {p : ℕ} (hp : Odd p) (q r : ℤ) {δ η : ℝ}
    (hδ : ∀ m : ZMod 2, (tv (cD (q * p + r + (m.val : ℤ)))
      (encD ((r : ZMod 2) + m))).toReal ≤ δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hsucc : 1 / 2 + η + δ ≤ succOf encD A) (k : ℕ) :
    prob (learnLSBOf cD A k (q * p + r)) {b | b ≠ (q : ZMod 2)} ≤ (1 - 2 * η ^ 2) ^ k := by
  classical
  set V := voteOf cD A (q * p + r)
  set f : ZMod 2 → Bool := fun b => decide (b = (q : ZMod 2))
  have hb : 1 / 2 + η ≤ probTrue (V.map f) := by
    have := probTrue_voteOf_ge encD cD A hp q r hδ; linarith
  have hmaj := prob_majority_wrong_le (V.map f) hη0 hη1 hb k
  rw [learnLSBOf, prob_map]
  have hiid : iid (V.map f) k = (iid V k).map fun xs i => f (xs i) := by
    show iid (V.bind fun x => PMF.pure (f x)) k = _
    rw [← iid_bind_pure_comp]; rfl
  rw [hiid, prob_map] at hmaj
  refine le_trans (prob_mono _ ?_) hmaj
  intro xs hxs
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hxs ⊢
  by_contra hlt
  push Not at hlt
  apply hxs
  refine majority_eq xs _ ?_
  have : (Finset.univ.filter fun i => f (xs i) = true) = Finset.univ.filter fun i => xs i = (q : ZMod 2) := by
    ext i; simp [f]
  rwa [this] at hlt

end Generic

/-! ### The DGHV instance -/

variable {τ : ℕ} (pk : PublicKey τ) (ρ' : ℕ) (A : ℤ → PMF (ZMod 2))

/-- **Definition** (success probability of `A` on encryptions of a uniform bit). -/
noncomputable def succ : ℝ := succOf (encDist pk ρ') A

/-- **Algorithm** (Learn-LSB, lines 2–5): one vote `b_j = a_j ⊕ parity(z) ⊕ m_j`. -/
noncomputable def vote (z : ℤ) : PMF (ZMod 2) := voteOf (cDist pk ρ') A z

/-- **Algorithm** (Learn-LSB): majority of `k` independent votes. -/
noncomputable def learnLSB (k : ℕ) (z : ℤ) : PMF (ZMod 2) :=
  learnLSBOf (cDist pk ρ') A k z

/-- **Learn-LSB is correct** ([DGHV10, §4.1 and §4.1.1]): if every simulated ciphertext
`C_pk(z + m)` is `δ`-close to `Encrypt(pk, [r_p(z)]_2 ⊕ m)` (Lemma 4.3) and
`Pr[A(Encrypt(pk, m)) = m] ≥ 1/2 + η + δ` with `0 ≤ η ≤ 1/2`, then Learn-LSB(z, pk) with `k`
votes returns `[q_p(z)]_2` except with probability `≤ (1 − 2η²)^k`. -/
theorem learnLSB_correct {p : ℕ} (hp : Odd p) (q r : ℤ) {δ η : ℝ}
    (hδ : ∀ m : ZMod 2, (tv (cDist pk ρ' (q * p + r + (m.val : ℤ)))
      (encDist pk ρ' ((r : ZMod 2) + m))).toReal ≤ δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hsucc : 1 / 2 + η + δ ≤ succ pk ρ' A) (k : ℕ) :
    prob (learnLSB pk ρ' A k (q * p + r)) {b | b ≠ (q : ZMod 2)} ≤ (1 - 2 * η ^ 2) ^ k :=
  learnLSBOf_correct (encDist pk ρ') (cDist pk ρ') A hp q r hδ hη0 hη1 hsucc k

end FheSchemes.DGHV
