/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.RunProb

/-!
# Splitting the samples of `B` into independent runs

The approximate-GCD solver of [DGHV10, Definition 4.1] receives "polynomially many samples"; we
give it a vector of `nSamples T` samples and let `reshape` cut it into `T` blocks, one per run of
`B` (key attempts, pairs, check samples). `iid_map_reshape`: the blocks are independent and each
has the distribution `blkD` of one run.
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset
open scoped Classical

variable (τ K Kz L : ℕ)

/-- The sample positions of one run. -/
abbrev Idx := (Fin (K + 1) × Fin (τ + 1)) ⊕ (Fin (Kz + 1) × Fin 2) ⊕ Fin L

/-- The samples of one run, arranged as key attempts, pairs and check samples. -/
abbrev Blk (X : Type) := (Fin (K + 1) → Fin (τ + 1) → X) × (Fin (Kz + 1) → X × X) × (Fin L → X)

/-- The number of samples used by `T` runs. -/
noncomputable def nSamples (T : ℕ) : ℕ := Fintype.card (Fin T × Idx τ K Kz L)

/-- An enumeration of the sample positions. -/
noncomputable def posEquiv (T : ℕ) : Fin T × Idx τ K Kz L ≃ Fin (nSamples τ K Kz L T) :=
  Fintype.equivFin _

variable {τ K Kz L}

/-- **Algorithm** (cutting the samples into runs). -/
noncomputable def reshape {X : Type} (T : ℕ) (xs : Fin (nSamples τ K Kz L T) → X) :
    Fin T → Blk τ K Kz L X := fun j =>
  (fun a i => xs (posEquiv τ K Kz L T (j, .inl (a, i))),
    fun b => (xs (posEquiv τ K Kz L T (j, .inr (.inl (b, 0)))),
      xs (posEquiv τ K Kz L T (j, .inr (.inl (b, 1))))),
    fun l => xs (posEquiv τ K Kz L T (j, .inr (.inr l))))

/-- The inverse of `reshape`. -/
noncomputable def unreshapeAt {X : Type} {T : ℕ} (bs : Fin T → Blk τ K Kz L X) :
    Fin T × Idx τ K Kz L → X
  | (j, .inl (a, i)) => (bs j).1 a i
  | (j, .inr (.inl (b, c))) => if c = 0 then ((bs j).2.1 b).1 else ((bs j).2.1 b).2
  | (j, .inr (.inr l)) => (bs j).2.2 l

/-- `reshape` is a bijection. -/
noncomputable def reshapeEquiv (X : Type) (T : ℕ) :
    (Fin (nSamples τ K Kz L T) → X) ≃ (Fin T → Blk τ K Kz L X) where
  toFun := reshape T
  invFun bs t := unreshapeAt bs ((posEquiv τ K Kz L T).symm t)
  left_inv xs := by
    funext t
    obtain ⟨u, rfl⟩ := (posEquiv τ K Kz L T).surjective t
    show unreshapeAt (reshape T xs) ((posEquiv τ K Kz L T).symm (posEquiv τ K Kz L T u)) = _
    rw [Equiv.symm_apply_apply]
    rcases u with ⟨j, (⟨a, i⟩ | ⟨b, c⟩ | l)⟩
    · rfl
    · fin_cases c <;> rfl
    · rfl
  right_inv bs := by
    funext j
    simp only [reshape, Equiv.symm_apply_apply, unreshapeAt]
    rfl

/-- Apply `f` to every sample of a run. -/
def mapBlk {X Y : Type} (f : X → Y) (b : Blk τ K Kz L X) : Blk τ K Kz L Y :=
  (fun a i => f (b.1 a i), fun j => (f (b.2.1 j).1, f (b.2.1 j).2), fun l => f (b.2.2 l))

lemma reshape_map {X Y : Type} (f : X → Y) (T : ℕ) (xs : Fin (nSamples τ K Kz L T) → X) :
    reshape T (fun t => f (xs t)) = fun j => mapBlk f (reshape T xs j) := rfl

variable {γ ρ p : ℕ}

lemma iid_dist_eq [Nonempty (Coin γ ρ p)] (n : ℕ) :
    iid (ApproxGCD.dist γ ρ p) n =
      (uniform (Fin n → Coin γ ρ p)).map fun c i => xOf γ ρ p (c i) := by
  rw [dist_eq_map, iid_map, iid_uniform]

/-- One run's samples, as uniform coins. -/
theorem blkD_eq [Nonempty (Coin γ ρ p)] :
    blkD (ApproxGCD.dist γ ρ p) τ K Kz L =
      (uniform (Blk τ K Kz L (Coin γ ρ p))).map (mapBlk (xOf γ ρ p)) := by
  have hK : iid (iid (ApproxGCD.dist γ ρ p) (τ + 1)) (K + 1) =
      (uniform (Fin (K + 1) → Fin (τ + 1) → Coin γ ρ p)).map
        fun c a i => xOf γ ρ p (c a i) := by
    rw [iid_dist_eq, iid_map, iid_uniform]
  have hZ : iid (pairD (ApproxGCD.dist γ ρ p)) (Kz + 1) =
      (uniform (Fin (Kz + 1) → Coin γ ρ p × Coin γ ρ p)).map
        fun c j => (xOf γ ρ p (c j).1, xOf γ ρ p (c j).2) := by
    rw [pairD_eq, iid_map, iid_uniform]
  unfold blkD
  rw [hK, hZ, iid_dist_eq, uniform_prod, uniform_prod, PMF.map_bind, PMF.bind_map]
  congr 1; funext a
  simp only [Function.comp_apply, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  rfl

/-- **The runs are independent copies of `blkD`.** -/
theorem iid_map_reshape [Nonempty (Coin γ ρ p)] (T : ℕ) :
    (iid (ApproxGCD.dist γ ρ p) (nSamples τ K Kz L T)).map (reshape T) =
      iid (blkD (ApproxGCD.dist γ ρ p) τ K Kz L) T := by
  rw [blkD_eq, iid_map, iid_uniform, iid_dist_eq, PMF.map_comp]
  have e : (reshape T ∘ fun (c : Fin (nSamples τ K Kz L T) → Coin γ ρ p) i => xOf γ ρ p (c i)) =
      (fun bs j => mapBlk (xOf γ ρ p) (bs j)) ∘ (reshapeEquiv (Coin γ ρ p) T) := rfl
  rw [e, ← PMF.map_comp, uniform_map_equiv]

end FheSchemes.DGHV
