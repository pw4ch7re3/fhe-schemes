/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.StatDist

/-!
# Statistical distance of independent samples and of images of uniform samples

* `iid_uniform`: `n` independent uniform samples are uniform on `Fin n → α`.
* `tv_iid_le`: `Δ(P^n, Q^n) ⩽ n·Δ(P, Q)` (hybrid argument).
* `tv_image_uniform`: if `f : S → Q` is injective on a subset `A ↪ S`, the image of a uniform
  sample of `S` is `(1 − |A|/|S|) + (1 − |A|/|Q|)`-close to uniform on `Q`. This is the counting
  argument of [CLT13, App. B.5] (proof of Lemma 8) in abstract form.
-/

namespace FheSchemes

open PMF

variable {α β γ : Type*}

/-- `n` independent uniform samples are uniform on the product. -/
theorem iid_uniform [Fintype α] [Nonempty α] (n : ℕ) : iid (uniform α) n = uniform (Fin n → α) := by
  induction n with
  | zero =>
    ext f
    have : f = Fin.elim0 := funext fun i => i.elim0
    subst this
    simp [iid]
  | succ n ih =>
    rw [← uniform_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α), uniform_prod, map_bind]
    simp only [iid, ih, map_comp]
    congr 1

/-- **Hybrid argument**: `Δ(P^n, Q^n) ⩽ n·Δ(P, Q)`. -/
theorem tv_iid_le (P Q : PMF α) (n : ℕ) : tv (iid P n) (iid Q n) ≤ n * tv P Q := by
  induction n with
  | zero => simp [iid, tv_self]
  | succ n ih =>
    simp only [iid]
    set KP : α → PMF (Fin (n + 1) → α) := fun x => (iid P n).bind fun xs => PMF.pure (Fin.cons x xs)
    set KQ : α → PMF (Fin (n + 1) → α) := fun x => (iid Q n).bind fun xs => PMF.pure (Fin.cons x xs)
    calc tv (P.bind KP) (Q.bind KQ) ≤ tv (P.bind KP) (Q.bind KP) + tv (Q.bind KP) (Q.bind KQ) :=
          tv_triangle _ _ _
      _ ≤ tv P Q + n * tv P Q := by
          gcongr
          · exact tv_bind_left _ _ _
          · exact tv_bind_right _ _ _ fun x _ => (tv_bind_left _ _ _).trans ih
      _ = ((n + 1 : ℕ) : ENNReal) * tv P Q := by push_cast; ring

/-- The image of a uniform sample of `S` under `f`, where `f` is injective on (the image of)
`A ↪ S`, is `(1 − |A|/|S|) + (1 − |A|/|Q|)`-close to uniform on `Q`. -/
theorem tv_image_uniform [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
    [Nonempty γ] (g : α ↪ β) (f : β → γ) (hf : Function.Injective (f ∘ g)) :
    tv ((uniform β).map f) (uniform γ) ≤
      (1 - Fintype.card α / Fintype.card β) + (1 - Fintype.card α / Fintype.card γ) := by
  calc tv ((uniform β).map f) (uniform γ)
      ≤ tv ((uniform β).map f) (((uniform α).map g).map f) +
        tv (((uniform α).map g).map f) (uniform γ) := tv_triangle _ _ _
    _ ≤ _ := by
        gcongr
        · refine (tv_map _ _ _).trans ?_
          rw [tv_comm]; exact tv_map_emb_uniform g
        · rw [map_comp]; exact tv_map_emb_uniform ⟨f ∘ g, hf⟩

end FheSchemes
