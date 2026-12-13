/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Event

/-!
# Adaptive oracle algorithms and a union bound over their queries

[DGHV10, §4.1] replaces a perfect parity oracle by Learn-LSB, which answers each query
correctly "with overwhelming probability", and concludes that the solver still succeeds.
This file makes that step precise for any algorithm that queries an oracle adaptively:

* `OComp Q A α`: an algorithm as a tree of queries `q : Q` with answers `a : A`;
* `runD O c`: the run with a deterministic oracle `O`; `runR O' c`: the run with a randomized
  oracle `O'`, each query answered independently;
* `depth O c`, `GoodPath O G c`: the number of queries on the path followed under `O`, and
  that all of them lie in a set `G`;
* `runR_err`: if `O'` disagrees with `O` with probability `≤ e` on every query in `G`, then
  the randomized run differs from the deterministic one with probability `≤ depth·e`.
-/

namespace FheSchemes

open PMF

/-- **Definition** (an adaptive oracle algorithm). -/
inductive OComp (Q A α : Type*) where
  | ret : α → OComp Q A α
  | query : Q → (A → OComp Q A α) → OComp Q A α

namespace OComp

variable {Q A α β : Type*}

/-- Sequential composition. -/
def bind : OComp Q A α → (α → OComp Q A β) → OComp Q A β
  | ret a, f => f a
  | query q k, f => query q fun b => bind (k b) f

/-- Run with a deterministic oracle. -/
def runD (O : Q → A) : OComp Q A α → α
  | ret a => a
  | query q k => runD O (k (O q))

/-- Run with a randomized oracle (fresh coins for each query). -/
noncomputable def runR (O : Q → PMF A) : OComp Q A α → PMF α
  | ret a => PMF.pure a
  | query q k => (O q).bind fun b => runR O (k b)

/-- Number of queries on the path followed under `O`. -/
def depth (O : Q → A) : OComp Q A α → ℕ
  | ret _ => 0
  | query q k => depth O (k (O q)) + 1

/-- Every query on the path followed under `O` lies in `G`. -/
def GoodPath (O : Q → A) (G : Q → Prop) : OComp Q A α → Prop
  | ret _ => True
  | query q k => G q ∧ GoodPath O G (k (O q))

@[simp] lemma runD_ret (O : Q → A) (a : α) : runD O (ret a) = a := rfl
@[simp] lemma runD_query (O : Q → A) (q : Q) (k : A → OComp Q A α) :
    runD O (query q k) = runD O (k (O q)) := rfl
@[simp] lemma depth_ret (O : Q → A) (a : α) : depth O (ret a) = 0 := rfl
@[simp] lemma depth_query (O : Q → A) (q : Q) (k : A → OComp Q A α) :
    depth O (query q k) = depth O (k (O q)) + 1 := rfl
@[simp] lemma goodPath_ret (O : Q → A) (G : Q → Prop) (a : α) : GoodPath O G (ret a) := trivial
@[simp] lemma goodPath_query (O : Q → A) (G : Q → Prop) (q : Q) (k : A → OComp Q A α) :
    GoodPath O G (query q k) ↔ G q ∧ GoodPath O G (k (O q)) := Iff.rfl

lemma runD_bind (O : Q → A) (c : OComp Q A α) (f : α → OComp Q A β) :
    runD O (bind c f) = runD O (f (runD O c)) := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma depth_bind (O : Q → A) (c : OComp Q A α) (f : α → OComp Q A β) :
    depth O (bind c f) = depth O c + depth O (f (runD O c)) := by
  induction c with
  | ret a => simp [bind]
  | query q k ih => simp only [bind, depth_query, runD_query]; rw [ih]; omega

lemma goodPath_bind (O : Q → A) (G : Q → Prop) (c : OComp Q A α) (f : α → OComp Q A β) :
    GoodPath O G (bind c f) ↔ GoodPath O G c ∧ GoodPath O G (f (runD O c)) := by
  induction c with
  | ret a => simp [bind]
  | query q k ih => simp only [bind, goodPath_query, runD_query]; rw [ih]; tauto

/-- **Union bound over adaptive queries**: a randomized oracle that errs with probability
`≤ e` on each good query changes the outcome with probability `≤ depth·e`. -/
theorem runR_err (O : Q → A) (O' : Q → PMF A) (G : Q → Prop) {e : ℝ} (he : 0 ≤ e)
    (hO : ∀ q, G q → prob (O' q) {b | b ≠ O q} ≤ e) (c : OComp Q A α)
    (hc : GoodPath O G c) : prob (runR O' c) {x | x ≠ runD O c} ≤ depth O c * e := by
  induction c with
  | ret a =>
    simp only [runR, runD_ret, depth_ret, CharP.cast_eq_zero, zero_mul]
    exact (prob_pure_of_not_mem (by simp)).le
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    simp only [runR, runD_query, depth_query]
    have hδ : (0 : ℝ) ≤ depth O (k (O q)) * e := mul_nonneg (Nat.cast_nonneg _) he
    have := prob_bind_le_add (O' q) (fun b => runR O' (k b)) {x | x ≠ runD O (k (O q))}
      {b | b ≠ O q} hδ (fun b hb => by
        simp only [Set.mem_setOf_eq, not_not] at hb
        subst hb; exact ih (O q) hk)
    push_cast
    linarith [hO q hq]

end OComp

end FheSchemes
