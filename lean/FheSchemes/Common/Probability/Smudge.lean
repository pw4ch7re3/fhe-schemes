/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.TvIid

/-!
# Smudging by uniform integer intervals

* `tv_map_le_prob_ne` (coupling): `Δ(f(x), g(x)) ⩽ Pr[f(x) ≠ g(x)]`.
* `tv_shift_le`: shifting `U([a, a+n))` by `z` moves it by at most `|z|/n` — the step "the
  statistical distance between `b'` and `b' − ⌊Π''^{−1}·u'⌉` is at most …" of [CLT13, App. B.3].
* `piDist`, `tv_piDist_le`: independent coordinates, `Δ(⊗P_j, ⊗Q_j) ⩽ Σ_j Δ(P_j, Q_j)`.
-/

namespace FheSchemes

open PMF Finset

variable {α β γ : Type*}

/-- **Coupling bound**: `Δ(f(x), g(x)) ⩽ Pr[f(x) ≠ g(x)]`. -/
theorem tv_map_le_prob_ne [DecidableEq β] (P : PMF α) (f g : α → β) :
    tv (P.map f) (P.map g) ≤ ∑' x, if f x ≠ g x then P x else 0 := by
  classical
  have hpt : ∀ y, (P.map f) y - (P.map g) y ≤ ∑' x, if f x ≠ g x ∧ y = f x then P x else 0 := by
    intro y
    rw [map_apply, map_apply, tsub_le_iff_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases h1 : y = f x
    · by_cases h2 : f x = g x
      · simp [h1, h2]
      · simp [h1, h2]
    · simp only [h1, ite_false, and_false]; exact zero_le
  calc tv (P.map f) (P.map g) ≤ ∑' y, ∑' x, if f x ≠ g x ∧ y = f x then P x else 0 :=
        ENNReal.tsum_le_tsum hpt
    _ = ∑' x, ∑' y, if f x ≠ g x ∧ y = f x then P x else 0 := ENNReal.tsum_comm
    _ = ∑' x, if f x ≠ g x then P x else 0 := by
        refine tsum_congr fun x => ?_
        by_cases h : f x ≠ g x
        · rw [tsum_eq_single (f x)]
          · simp [h]
          · intro y hy; simp [hy]
        · simp [h]

/-- Shifting a uniform interval: `Δ(U([a+z, a+z+n)), U([a, a+n))) ⩽ |z|/n`. -/
theorem tv_shift_le (n : ℕ) [NeZero n] (a z : ℤ) :
    tv ((uniform (Fin n)).map fun i : Fin n => a + z + i)
      ((uniform (Fin n)).map fun i : Fin n => a + i) ≤ (z.natAbs : ENNReal) / n := by
  -- couple `i ↦ a + z + i` with `i ↦ a + ((i + z) mod n)`, which is again uniform
  set zf : Fin n := ⟨(z % n).toNat, by
    have h0 := Int.emod_nonneg z (by exact_mod_cast NeZero.ne n : (n : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos z (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0 : ℤ) < n)
    omega⟩
  have hU : (uniform (Fin n)).map (fun i : Fin n => a + ((i + zf : Fin n) : ℕ)) =
      (uniform (Fin n)).map fun i : Fin n => a + i := by
    rw [show (fun i : Fin n => a + ((i + zf : Fin n) : ℕ)) =
        (fun i : Fin n => a + (i : ℕ)) ∘ Equiv.addRight zf from rfl, ← map_comp,
      uniform_map_equiv]
  rw [← hU]
  refine (tv_map_le_prob_ne _ _ _).trans ?_
  -- the two maps agree unless `i + z ∉ [0, n)`
  have hagree : ∀ i : Fin n, 0 ≤ (i : ℤ) + z → (i : ℤ) + z < n →
      a + z + (i : ℕ) = a + ((i + zf : Fin n) : ℕ) := by
    intro i h0 h1
    rw [Fin.val_add]
    have hz : ((zf : ℕ) : ℤ) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast NeZero.ne n))
    have : (((i : ℕ) + (zf : ℕ)) % n : ℕ) = (((i : ℤ) + z).toNat : ℕ) := by
      zify [h0]
      rw [hz, Int.toNat_of_nonneg h0, Int.add_emod_emod]
      exact Int.emod_eq_of_lt h0 h1
    rw [this, Int.toNat_of_nonneg h0]; ring
  calc (∑' i, if a + z + ((i : Fin n) : ℕ) ≠ a + ((i + zf : Fin n) : ℕ) then uniform (Fin n) i else 0)
      ≤ ∑' i : Fin n, if ¬ (0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n) then (n : ENNReal)⁻¹ else 0 := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        by_cases h : 0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n
        · rw [if_neg (not_not.2 (hagree i h.1 h.2))]; exact zero_le
        · rw [if_pos h]; split_ifs <;> simp [uniform_apply]
    _ = (#{i : Fin n | ¬ (0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n)} : ENNReal) * (n : ENNReal)⁻¹ := by
        rw [tsum_fintype, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (z.natAbs : ENNReal) * (n : ENNReal)⁻¹ := by
        gcongr
        exact_mod_cast card_bad_le n z
    _ = _ := (div_eq_mul_inv _ _).symm
where
  card_bad_le (n : ℕ) (z : ℤ) : #{i : Fin n | ¬ (0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n)} ≤ z.natAbs := by
    rcases le_or_gt 0 z with hz | hz
    · -- bad `i` satisfy `i ≥ n − z`
      calc #{i : Fin n | ¬ (0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n)}
          ≤ #(Finset.Ico (n - z.natAbs) n) := by
            refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) fun i _ j _ h => Fin.ext h
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi
            simp only [coe_Ico, Set.mem_Ico]
            have := i.isLt; omega
        _ ≤ z.natAbs := by simp; omega
    · calc #{i : Fin n | ¬ (0 ≤ (i : ℤ) + z ∧ (i : ℤ) + z < n)}
          ≤ #(Finset.range z.natAbs) := by
            refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) fun i _ j _ h => Fin.ext h
            simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hi
            simp only [coe_range, Set.mem_Iio]
            have := i.isLt; omega
        _ = z.natAbs := card_range _

/-- **Definition.** Independent samples `x_j ← P_j`. -/
noncomputable def piDist : {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, P => (P 0).bind fun x => (piDist fun j => P j.succ).bind fun xs => PMF.pure (Fin.cons x xs)

/-- `Δ(⊗P_j, ⊗Q_j) ⩽ Σ_j Δ(P_j, Q_j)`. -/
theorem tv_piDist_le : ∀ {n : ℕ} (P Q : Fin n → PMF α), tv (piDist P) (piDist Q) ≤ ∑ j, tv (P j) (Q j)
  | 0, P, Q => by simp [piDist, tv_self]
  | n + 1, P, Q => by
    simp only [piDist]
    set KP : α → PMF (Fin (n + 1) → α) :=
      fun x => (piDist fun j => P j.succ).bind fun xs => PMF.pure (Fin.cons x xs)
    set KQ : α → PMF (Fin (n + 1) → α) :=
      fun x => (piDist fun j => Q j.succ).bind fun xs => PMF.pure (Fin.cons x xs)
    calc tv ((P 0).bind KP) ((Q 0).bind KQ)
        ≤ tv ((P 0).bind KP) ((Q 0).bind KP) + tv ((Q 0).bind KP) ((Q 0).bind KQ) :=
          tv_triangle _ _ _
      _ ≤ tv (P 0) (Q 0) + ∑ j : Fin n, tv (P j.succ) (Q j.succ) := by
          gcongr
          · exact tv_bind_left _ _ _
          · exact tv_bind_right _ _ _ fun x _ =>
              (tv_bind_left _ _ _).trans (tv_piDist_le _ _)
      _ = ∑ j, tv (P j) (Q j) := by rw [Fin.sum_univ_succ]

/-- Coordinatewise images of a uniform vector are independent. -/
theorem uniform_map_pi [Fintype β] [Nonempty β] : ∀ {n : ℕ} (f : Fin n → β → α),
    (uniform (Fin n → β)).map (fun b j => f j (b j)) = piDist fun j => (uniform β).map (f j)
  | 0, f => by
    ext x
    have : x = Fin.elim0 := funext fun i => i.elim0
    subst this
    rw [map_apply, tsum_eq_single Fin.elim0]
    · simp only [piDist, PMF.pure_apply]
      simp [uniform]
      exact funext fun i => i.elim0
    · intro b hb; exact absurd (funext fun i => i.elim0) hb
  | n + 1, f => by
    have h : uniform (Fin (n + 1) → β) = ((uniform β).bind fun a =>
        (uniform (Fin n → β)).map fun b => (a, b)).map (Fin.consEquiv fun _ => β) := by
      rw [← uniform_prod, uniform_map_equiv]
    rw [h, PMF.map_comp, PMF.map_bind]
    simp only [piDist]
    rw [← uniform_map_pi (fun j => f j.succ), PMF.bind_map]
    congr 1; funext a
    simp only [Function.comp_apply, PMF.map_comp]
    rw [PMF.bind_map]
    show _ = (uniform (Fin n → β)).bind (PMF.pure ∘ fun b =>
      (Fin.cons (f 0 a) (fun j : Fin n => f j.succ (b j)) : Fin (n + 1) → α))
    rw [PMF.bind_pure_comp]
    congr 1; funext b
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.consEquiv]

end FheSchemes
