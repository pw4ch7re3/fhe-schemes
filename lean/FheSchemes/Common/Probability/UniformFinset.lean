/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.OddCoprime

/-!
# The uniform distribution on a finite set

`unifFinset s d`: uniform on the finite set `s` (the default `d` if `s` is empty), and
`prob_unifFinset`: `Pr[x ∈ E] = |s ∩ E|/|s|`.
-/

namespace FheSchemes

open PMF Finset

variable {α : Type*}

/-- **Definition** (uniform on a finite set; `d` if the set is empty). -/
noncomputable def unifFinset (s : Finset α) (d : α) : PMF α :=
  if h : s.Nonempty then
    haveI : Nonempty s := h.to_subtype
    (uniform s).map Subtype.val
  else PMF.pure d

theorem prob_unifFinset [DecidableEq α] (s : Finset α) (d : α) (h : s.Nonempty) (E : Set α)
    [DecidablePred (· ∈ E)] :
    prob (unifFinset s d) E = (#(s.filter (· ∈ E)) : ℝ) / #s := by
  classical
  have : Nonempty s := h.to_subtype
  unfold unifFinset
  rw [dif_pos h, prob_map, prob_uniform, Fintype.card_coe]
  congr 1
  norm_cast
  refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ hxy => Subtype.ext hxy)
    (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and, Set.mem_preimage] at hx
    exact mem_filter.mpr ⟨x.2, hx⟩
  · obtain ⟨hys, hyE⟩ := mem_filter.mp hy
    exact ⟨⟨y, hys⟩, by simpa using hyE, rfl⟩

lemma mem_support_unifFinset {s : Finset α} {d : α} (h : s.Nonempty) {x : α}
    (hx : x ∈ (unifFinset s d).support) : x ∈ s := by
  have : Nonempty s := h.to_subtype
  unfold unifFinset at hx
  rw [dif_pos h, PMF.support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

lemma unifFinset_apply_of_mem {s : Finset α} (d : α) {x : α} (hx : x ∈ s) :
    unifFinset s d x = (#s : ENNReal)⁻¹ := by
  have h : s.Nonempty := ⟨x, hx⟩
  have : Nonempty s := h.to_subtype
  unfold unifFinset
  rw [dif_pos h, map_apply, tsum_eq_single ⟨x, hx⟩]
  · simp
  · intro y hy; rw [if_neg]; intro h'; exact hy (Subtype.ext h'.symm)

end FheSchemes
