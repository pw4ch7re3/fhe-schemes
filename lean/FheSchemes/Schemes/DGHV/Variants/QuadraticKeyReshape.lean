/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeySolver

/-!
# Splitting the samples of the CMNT11 solver into independent runs

As for DGHV (`Security/Reshape`): the solver of [CMNT11, Theorem 4.1] receives a vector of
`nSamplesEF β L T` samples of `D'_ρ(p, q_0)` and `reshapeEF` cuts it into `T` blocks (key
samples, a pair, check samples). `iid_map_reshapeEF`: the blocks are independent copies of
`blkEF`.
-/

namespace FheSchemes.DGHV.CMNT11

open PMF ApproxGCD Finset

variable (β L : ℕ)

/-- The sample positions of one run. -/
abbrev IdxEF := (Fin β × Fin 2) ⊕ Fin 2 ⊕ Fin L

/-- The samples of one run. -/
abbrev BlkEF (X : Type) := (Fin β → Fin 2 → X) × (X × X) × (Fin L → X)

/-- The number of samples used by `T` runs. -/
noncomputable def nSamplesEF (T : ℕ) : ℕ := Fintype.card (Fin T × IdxEF β L)

/-- An enumeration of the sample positions. -/
noncomputable def posEquivEF (T : ℕ) : Fin T × IdxEF β L ≃ Fin (nSamplesEF β L T) :=
  Fintype.equivFin _

variable {β L}

/-- **Algorithm** (cutting the samples into runs). -/
noncomputable def reshapeEF {X : Type} (T : ℕ) (xs : Fin (nSamplesEF β L T) → X) :
    Fin T → BlkEF β L X := fun j =>
  (fun i b => xs (posEquivEF β L T (j, .inl (i, b))),
    (xs (posEquivEF β L T (j, .inr (.inl 0))), xs (posEquivEF β L T (j, .inr (.inl 1)))),
    fun l => xs (posEquivEF β L T (j, .inr (.inr l))))

/-- The inverse of `reshapeEF`. -/
noncomputable def unreshapeEF {X : Type} {T : ℕ} (bs : Fin T → BlkEF β L X) :
    Fin T × IdxEF β L → X
  | (j, .inl (i, b)) => (bs j).1 i b
  | (j, .inr (.inl c)) => if c = 0 then (bs j).2.1.1 else (bs j).2.1.2
  | (j, .inr (.inr l)) => (bs j).2.2 l

/-- `reshapeEF` is a bijection. -/
noncomputable def reshapeEquivEF (X : Type) (T : ℕ) :
    (Fin (nSamplesEF β L T) → X) ≃ (Fin T → BlkEF β L X) where
  toFun := reshapeEF T
  invFun bs t := unreshapeEF bs ((posEquivEF β L T).symm t)
  left_inv xs := by
    funext t
    obtain ⟨u, rfl⟩ := (posEquivEF β L T).surjective t
    show unreshapeEF (reshapeEF T xs) ((posEquivEF β L T).symm (posEquivEF β L T u)) = _
    rw [Equiv.symm_apply_apply]
    rcases u with ⟨j, (⟨i, b⟩ | c | l)⟩
    · rfl
    · fin_cases c <;> rfl
    · rfl
  right_inv bs := by
    funext j
    simp only [reshapeEF, Equiv.symm_apply_apply, unreshapeEF]
    rfl

/-- Apply `f` to every sample of a run. -/
def mapBlkEF {X Y : Type} (f : X → Y) (b : BlkEF β L X) : BlkEF β L Y :=
  (fun i c => f (b.1 i c), (f b.2.1.1, f b.2.1.2), fun l => f (b.2.2 l))

/-- One run's samples, as uniform coins. -/
theorem blkEF_eq {C : Type} [Fintype C] [Nonempty C] (f : C → ℤ) :
    blkEF ((uniform C).map f) β L = (uniform (BlkEF β L C)).map (mapBlkEF f) := by
  have hK : iid (iid ((uniform C).map f) 2) β =
      (uniform (Fin β → Fin 2 → C)).map fun c i b => f (c i b) := by
    rw [iid_map, iid_uniform, iid_map, iid_uniform]
  have hY : iid ((uniform C).map f) L = (uniform (Fin L → C)).map fun c l => f (c l) := by
    rw [iid_map, iid_uniform]
  unfold blkEF
  rw [hK, pairD_map_uniform, hY]
  rw [show uniform (BlkEF β L C) = (uniform (Fin β → Fin 2 → C)).bind fun a =>
      (uniform ((C × C) × (Fin L → C))).map fun b => (a, b) from uniform_prod]
  rw [show uniform ((C × C) × (Fin L → C)) = (uniform (C × C)).bind fun a =>
      (uniform (Fin L → C)).map fun b => (a, b) from uniform_prod]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rfl

/-- **The runs are independent copies of `blkEF`.** -/
theorem iid_map_reshapeEF {C : Type} [Fintype C] [Nonempty C] (f : C → ℤ) (T : ℕ) :
    (iid ((uniform C).map f) (nSamplesEF β L T)).map (reshapeEF T) =
      iid (blkEF ((uniform C).map f) β L) T := by
  rw [blkEF_eq, iid_map, iid_uniform, iid_map, iid_uniform, PMF.map_comp]
  have e : (reshapeEF T ∘ fun (c : Fin (nSamplesEF β L T) → C) i => f (c i)) =
      (fun bs j => mapBlkEF f (bs j)) ∘ (reshapeEquivEF (β := β) (L := L) C T) := rfl
  rw [e, ← PMF.map_comp, uniform_map_equiv]

end FheSchemes.DGHV.CMNT11
