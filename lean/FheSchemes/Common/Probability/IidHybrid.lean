/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage

/-!
# The hybrid argument for independent samples sharing a public parameter

Let `h ← H` be a public parameter and `x₀, …, x_{n-1}` independent samples from `p h`.
Replacing them one at a time by samples from `u` gives

  `|Pr[D(h, x) = 1 | x ← p h^n] − Pr[D(h, x) = 1 | x ← u^n]| ≤ Σ_i adv(B_i)`

where `B_i` distinguishes one pair `(h, x)` with `x ← p h` from `(h, x)` with `x ← u`: it puts
its sample at position `i`, samples positions `< i` from `u` and positions `> i` from `p h`.
This is the standard hybrid argument, used e.g. for the `ℓ` encryptions of zero in a
flattened NTRU ciphertext ([DS16, §5]).
-/

namespace FheSchemes

open PMF

variable {γ α : Type*}

/-- **Definition.** The one-sample distribution `(h, x)`, `h ← H`, `x ← P h`. -/
noncomputable def pairDist (H : PMF γ) (P : γ → PMF α) : PMF (γ × α) :=
  H.bind fun h => (P h).bind fun x => PMF.pure (h, x)

/-- **Definition** (hybrid reductions). `hybRed H p u n D i` plays `D` with its sample at
position `i`, positions `< i` from `u` and positions `> i` from `p h`. -/
noncomputable def hybRed (p : γ → PMF α) (u : PMF α) :
    (n : ℕ) → (γ → (Fin n → α) → PMF Bool) → Fin n → γ × α → PMF Bool
  | 0, _, i => i.elim0
  | n + 1, D, i => Fin.cases
      (fun hx => (iid (p hx.1) n).bind fun xs => D hx.1 (Fin.cons hx.2 xs))
      (fun j => hybRed p u n (fun h xs => u.bind fun x => D h (Fin.cons x xs)) j) i

/-- **Theorem** (hybrid argument). -/
theorem abs_probTrue_iid_sub_le (H : PMF γ) (p : γ → PMF α) (u : PMF α) :
    ∀ (n : ℕ) (D : γ → (Fin n → α) → PMF Bool),
      |probTrue (H.bind fun h => (iid (p h) n).bind (D h))
          - probTrue (H.bind fun h => (iid u n).bind (D h))|
        ≤ ∑ i, distAdv (hybRed p u n D i) (pairDist H p) (pairDist H fun _ => u)
  | 0, D => by simp [iid]
  | n + 1, D => by
    set R₀ : γ × α → PMF Bool :=
      fun hx => (iid (p hx.1) n).bind fun xs => D hx.1 (Fin.cons hx.2 xs)
    set D' : γ → (Fin n → α) → PMF Bool := fun h xs => u.bind fun x => D h (Fin.cons x xs)
    have hreal : (H.bind fun h => (iid (p h) (n + 1)).bind (D h)) = (pairDist H p).bind R₀ := by
      simp only [pairDist, R₀, iid_succ_bind, bind_bind, pure_bind]
    have hmid₁ : (pairDist H fun _ => u).bind R₀
        = H.bind fun h => (iid (p h) n).bind (D' h) := by
      simp only [pairDist, R₀, D', bind_bind, pure_bind]
      refine congrArg H.bind (funext fun h => ?_)
      exact bind_comm _ _ _
    have hideal : (H.bind fun h => (iid u (n + 1)).bind (D h))
        = H.bind fun h => (iid u n).bind (D' h) := by
      simp only [iid_succ_bind, D']
      refine congrArg H.bind (funext fun h => ?_)
      exact bind_comm _ _ _
    have ih := abs_probTrue_iid_sub_le H p u n D'
    rw [Fin.sum_univ_succ]
    have e0 : hybRed p u (n + 1) D 0 = R₀ := rfl
    have es : ∀ j : Fin n, hybRed p u (n + 1) D j.succ = hybRed p u n D' j := fun _ => rfl
    simp only [e0, es]
    rw [hreal, hideal]
    have := abs_sub_le (probTrue ((pairDist H p).bind R₀))
      (probTrue ((pairDist H fun _ => u).bind R₀))
      (probTrue (H.bind fun h => (iid u n).bind (D' h)))
    rw [hmid₁] at this
    have h0 : distAdv R₀ (pairDist H p) (pairDist H fun _ => u)
        = |probTrue ((pairDist H p).bind R₀)
            - probTrue (H.bind fun h => (iid (p h) n).bind (D' h))| := by
      rw [distAdv, hmid₁]
    rw [h0]
    linarith

/-- **Theorem.** If `u` is invariant under translation, so is `u^n`. -/
theorem iid_bind_add [AddCommGroup α] {u : PMF α}
    (hu : ∀ (x : α) (F : α → PMF Bool), u.bind (fun a => F (a + x)) = u.bind F) :
    ∀ (n : ℕ) (v : Fin n → α) (F : (Fin n → α) → PMF Bool),
      (iid u n).bind (fun c => F (c + v)) = (iid u n).bind F
  | 0, v, F => by
    simp only [iid, pure_bind]
    congr 1; funext i; exact i.elim0
  | n + 1, v, F => by
    have hc : ∀ (a : α) (xs : Fin n → α),
        (Fin.cons a xs : Fin (n + 1) → α) + v = Fin.cons (a + v 0) (xs + Fin.tail v) := by
      intro a xs; funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    simp only [iid_succ_bind, hc]
    have := fun a : α => iid_bind_add hu n (Fin.tail v) (fun xs => F (Fin.cons (a + v 0) xs))
    simp only [this]
    exact hu (v 0) (fun b => (iid u n).bind fun xs => F (Fin.cons b xs))

/-- **Theorem.** `n` independent samples of `φ(a, b)`, `a ← p`, `b ← q`, are `φ` applied
coordinatewise to `n` samples of `p` and `n` samples of `q`. -/
theorem iid_bind_zip {β δ : Type*} (p : PMF α) (q : PMF β) (φ : α → β → δ) :
    ∀ n : ℕ, iid (p.bind fun a => q.bind fun b => PMF.pure (φ a b)) n
      = (iid p n).bind fun as => (iid q n).bind fun bs => PMF.pure fun i => φ (as i) (bs i)
  | 0 => by
    simp only [iid, pure_bind]
    congr 1; funext i; exact i.elim0
  | n + 1 => by
    rw [iid_succ_bind, iid, iid_bind_zip p q φ n]
    simp only [bind_bind, pure_bind, iid_succ_bind]
    refine congrArg p.bind (funext fun a => ?_)
    rw [bind_comm]
    refine congrArg (iid p n).bind (funext fun as => ?_)
    refine congrArg q.bind (funext fun b => ?_)
    refine congrArg (iid q n).bind (funext fun bs => ?_)
    congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end FheSchemes
