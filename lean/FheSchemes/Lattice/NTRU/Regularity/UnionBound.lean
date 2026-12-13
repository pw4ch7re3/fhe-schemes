/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.ShortCount

/-!
# The union bound of [SS11, proof of Lemma 3.2]

[SS11, proof of Lemma 3.2]: "We bound `p` from above by using the union bound, summing the
probabilities `p(t, s) = Pr_a[∀i, t_i = a_i s mod I_S]` over all possible values for `t` of
infinity norm `< B` and `s ∈ R_q/I_S`. … Wlog we can assume that `gcd(s, Φ_S) = gcd(t_i, Φ_S)`
… So, overall, there are `(q^{d_q} − 1)^{k_q + k − |S|}` distinct `a_i`'s in `R_q^×` such that
`t_i = a_i s mod I_S`."

All counting is done through the CRT `R_q ≅ ∏_j 𝔽_q[x]/Φ_j` (`crt`). With `D = q^{d_q} − 1`:

* `card_units_filter_le` : for fixed `t, s`, `#{a ∈ R_q^× : t = a s mod I_S} ≤ D^{k_q − |S| + k}`
  where `k = #{j ∈ S : s ≡ 0 mod Φ_j}`, and it is `0` unless `s` and `t` vanish at the same
  `j ∈ S` (the "wlog" of the paper).
* `card_reps_le` : the number of representatives `s` (zero outside `S`, so that `s` ranges over
  `R_q/I_S`) vanishing exactly on `S' ⊆ S` is `D^{|S| − |S'|}` ([SS11] uses the weaker
  `q^{d_q(|S| − k)}`).
* `card_bad_le` : the union bound,
  `#{a ∈ (R_q^×)^m : L(a, I_S) has a short nonzero vector}
     ≤ Σ_{S' ⊆ S} D^{|S|−|S'|} · #{t ∈ (I_{S'})^m short, t ≠ 0} · D^{m(k_q − |S| + |S'|)}`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-- `D = q^{d_q} − 1 = |𝔽_{q^{d_q}}^×|`. -/
abbrev Factorization.D : ℕ := q ^ F.d - 1

lemma card_K_sub_one (j : Fin F.k) : Fintype.card (Kfield F j) - 1 = F.D := by
  rw [card_K]

open Classical in
/-- **Lemma** (one coordinate of the union bound). -/
theorem card_units_filter_le (S : Finset (Fin F.k)) (t s : Rq q n) :
    ((Finset.univ : Finset (Rq q n)ˣ).filter
        fun x : (Rq q n)ˣ => t - (x : Rq q n) * s ∈ idealS F S).card ≤
      if ∀ j ∈ S, (crt F s j = 0 ↔ crt F t j = 0) then
        F.D ^ (Finset.univ.filter fun j => ¬ (j ∈ S ∧ crt F s j ≠ 0)).card
      else 0 := by
  set C : (j : Fin F.k) → Finset (Kfield F j) := fun j =>
    Finset.univ.filter fun v => v ≠ 0 ∧ (j ∈ S → crt F t j = v * crt F s j)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Rq q n)ˣ).filter
      (fun x : (Rq q n)ˣ => t - (x : Rq q n) * s ∈ idealS F S),
      crt F (x : Rq q n) ∈ Fintype.piFinset C := by
    intro x hx
    rw [Finset.mem_filter, mem_idealS_iff] at hx
    rw [Fintype.mem_piFinset]
    intro j
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(isUnit_iff_crt F x).mp x.isUnit j, fun hj => ?_⟩
    have := hx.2 j hj
    rw [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, sub_eq_zero] at this
    exact this
  have h1 := Finset.card_le_card_of_injOn _ hmaps
    (fun x _ y _ h => Units.ext ((crt F).injective h))
  rw [Fintype.card_piFinset] at h1
  refine h1.trans ?_
  split_ifs with hcond
  · rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_le_prod fun j _ => ?_
    by_cases hj : j ∈ S ∧ crt F s j ≠ 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hj)), Finset.card_le_one]
      intro v hv w hw
      simp only [C, Finset.mem_filter] at hv hw
      have := (hv.2.2 hj.1).symm.trans (hw.2.2 hj.1)
      exact mul_right_cancel₀ hj.2 this
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ← card_K_sub_one F j, ← Finset.card_univ,
        ← Finset.card_erase_of_mem (Finset.mem_univ (0 : Kfield F j))]
      exact Finset.card_le_card fun v hv => by
        simp only [C, Finset.mem_filter] at hv
        exact Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ _⟩
  · push Not at hcond
    obtain ⟨j, hjS, hj⟩ := hcond
    apply Nat.le_zero.mpr
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [C, Finset.mem_filter] at hv
    have heq := hv.2.2 hjS
    rcases hj with ⟨hs0, ht0⟩ | ⟨hs0, ht0⟩
    · exact ht0 (by rw [heq, hs0, mul_zero])
    · rw [ht0] at heq
      exact hs0 ((mul_eq_zero.mp heq.symm).resolve_left hv.2.1)

omit [NeZero n] in
open Classical in
/-- `#{j : j ∉ S ∨ s ≡ 0 mod Φ_j} = (k_q − |S|) + #{j ∈ S : s ≡ 0 mod Φ_j}`. -/
lemma card_exponent (S : Finset (Fin F.k)) (s : Rq q n) :
    (Finset.univ.filter fun j => ¬ (j ∈ S ∧ crt F s j ≠ 0)).card =
      (F.k - S.card) + (S.filter fun j => crt F s j = 0).card := by
  have : (Finset.univ.filter fun j => ¬ (j ∈ S ∧ crt F s j ≠ 0)) =
      (Finset.univ \ S) ∪ S.filter fun j => crt F s j = 0 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]; tauto
  rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1),
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

open Classical in
/-- **Lemma.** The number of `s` with `s ≡ 0 mod Φ_j` for `j ∉ S` (representatives of
`R_q/I_S`) and vanishing exactly at `S' ⊆ S` among `j ∈ S` is at most `D^{|S| − |S'|}`. -/
theorem card_reps_le (S S' : Finset (Fin F.k)) (hS' : S' ⊆ S) :
    ((Finset.univ : Finset (Rq q n)).filter fun s =>
        (∀ j ∉ S, crt F s j = 0) ∧ S.filter (fun j => crt F s j = 0) = S').card ≤
      F.D ^ (S.card - S'.card) := by
  set C : (j : Fin F.k) → Finset (Kfield F j) := fun j =>
    if j ∈ S ∧ j ∉ S' then Finset.univ.erase 0 else {0}
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Rq q n)).filter (fun s =>
        (∀ j ∉ S, crt F s j = 0) ∧ S.filter (fun j => crt F s j = 0) = S'),
      crt F s ∈ Fintype.piFinset C := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨-, hout, hS'eq⟩ := hs
    rw [Fintype.mem_piFinset]
    intro j
    simp only [C]
    by_cases hj : j ∈ S ∧ j ∉ S'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), Finset.mem_erase]
      refine ⟨fun h0 => hj.2 ?_, Finset.mem_univ _⟩
      rw [← hS'eq, Finset.mem_filter]; exact ⟨hj.1, h0⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), Finset.mem_singleton]
      by_cases hjS : j ∈ S
      · have : j ∈ S' := by tauto
        rw [← hS'eq, Finset.mem_filter] at this; exact this.2
      · exact hout j hjS
  have h1 := Finset.card_le_card_of_injOn _ hmaps (fun x _ y _ h => (crt F).injective h)
  rw [Fintype.card_piFinset] at h1
  refine h1.trans (le_of_eq ?_)
  have : ∀ j, (C j).card = if j ∈ S \ S' then F.D else 1 := by
    intro j
    simp only [C, Finset.mem_sdiff]
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_K_sub_one]
    · rfl
  rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.card_sdiff_of_subset hS']

open Classical in
/-- **Definition.** The `a ∈ (R_q^×)^m` for which `L(a, I_S)` has a nonzero vector of infinity
norm `< B` (as a residue vector; for `B ≤ q` this is `λ_1^∞(L(a, I_S)) < B`, see
`Lemma32`). -/
noncomputable def badSet (m : ℕ) (S : Finset (Fin F.k)) (B : ℝ) :
    Finset (Fin m → (Rq q n)ˣ) :=
  Finset.univ.filter fun a => ∃ u ∈ latA (fun i => (a i : Rq q n)) (idealS F S),
    u ≠ 0 ∧ ∀ i, (Rq.infNorm (u i) : ℝ) < B

open Classical in
/-- **Definition.** Nonzero `t ∈ (I_S)^m` with `‖t_i‖_∞ < B` for all `i`. -/
noncomputable def shortVecs (m : ℕ) (S : Finset (Fin F.k)) (B : ℝ) : Finset (Fin m → Rq q n) :=
  (Fintype.piFinset fun _ => shortIdeal F S B).filter (· ≠ 0)

open Classical in
/-- **Theorem** (union bound of [SS11, Lemma 3.2]).
`#bad ≤ Σ_{S' ⊆ S} D^{|S|−|S'|} · #{short t ∈ (I_{S'})^m ∖ 0} · D^{m(k_q − |S| + |S'|)}`. -/
theorem card_bad_le (m : ℕ) (S : Finset (Fin F.k)) (B : ℝ) :
    (badSet F m S B).card ≤ ∑ S' ∈ S.powerset,
      F.D ^ (S.card - S'.card) * (shortVecs F m S' B).card *
        F.D ^ (m * (F.k - S.card + S'.card)) := by
  set reps := (Finset.univ : Finset (Rq q n)).filter fun s => ∀ j ∉ S, crt F s j = 0
  set SV := (Fintype.piFinset fun _ : Fin m =>
    (Finset.univ : Finset (Rq q n)).filter fun t => (Rq.infNorm t : ℝ) < B).filter (· ≠ 0)
  set A : (Fin m → Rq q n) → Rq q n → Finset (Fin m → (Rq q n)ˣ) := fun u s =>
    Fintype.piFinset fun i => (Finset.univ : Finset (Rq q n)ˣ).filter
      fun x : (Rq q n)ˣ => u i - (x : Rq q n) * s ∈ idealS F S
  set w : Rq q n → Rq q n → ℕ := fun t s =>
    if ∀ j ∈ S, (crt F s j = 0 ↔ crt F t j = 0) then
      F.D ^ (Finset.univ.filter fun j => ¬ (j ∈ S ∧ crt F s j ≠ 0)).card else 0
  -- Step 1: `bad ⊆ ⋃_{u, s} A u s`.
  have hsub : badSet F m S B ⊆ (SV ×ˢ reps).biUnion fun p => A p.1 p.2 := by
    intro a ha
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨u, ⟨s, hs⟩, hu0, hushort⟩ := ha
    set s' := (crt F).symm fun j => if j ∈ S then crt F s j else 0
    have hs' : ∀ j, crt F s' j = if j ∈ S then crt F s j else 0 := fun j => by
      simp [s']
    rw [Finset.mem_biUnion]
    refine ⟨(u, s'), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [SV, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]
      exact ⟨hushort, hu0⟩
    · simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj; rw [hs', ite_eq_right_of_eq_false _ _ (eq_false hj)]
    · simp only [A, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have := hs i
      rw [mem_idealS_iff] at this ⊢
      intro j hj
      have h := this j hj
      simp only [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply] at h ⊢
      rw [hs', ite_eq_left_of_eq_true _ _ (eq_true hj)]; exact h
  -- Step 2: `#A u s ≤ ∏_i w(u_i, s)`.
  have hA : ∀ u s, (A u s).card ≤ ∏ i, w (u i) s := by
    intro u s
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod fun i _ => card_units_filter_le F S (u i) s
  -- Step 3: sum over `u` for fixed `s` vanishing exactly on `S'`.
  have hu : ∀ S' ∈ S.powerset, ∀ s ∈ reps.filter (fun s => S.filter (fun j => crt F s j = 0) = S'),
      ∑ u ∈ SV, ∏ i, w (u i) s ≤
        (shortVecs F m S' B).card * F.D ^ (m * (F.k - S.card + S'.card)) := by
    intro S' _ s hs
    rw [Finset.mem_filter] at hs
    have hE := card_exponent F S s
    rw [hs.2] at hE
    calc ∑ u ∈ SV, ∏ i, w (u i) s
        = ∑ u ∈ SV.filter (fun u => ∀ i, ∀ j ∈ S, (crt F s j = 0 ↔ crt F (u i) j = 0)),
            F.D ^ (m * (F.k - S.card + S'.card)) := by
          rw [Finset.sum_filter (s := SV)
            (p := fun u => ∀ i, ∀ j ∈ S, (crt F s j = 0 ↔ crt F (u i) j = 0))]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs with hall
          · simp only [w, hE]
            rw [Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (hall i)),
              Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
          · push Not at hall
            obtain ⟨i, hi⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (ite_eq_right_of_eq_false _ _ (eq_false (by push Not; exact hi)))
      _ = (SV.filter _).card * F.D ^ (m * (F.k - S.card + S'.card)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (shortVecs F m S' B).card * F.D ^ (m * (F.k - S.card + S'.card)) := by
          refine Nat.mul_le_mul_right _ (Finset.card_le_card fun u hu => ?_)
          simp only [SV, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]
            at hu
          simp only [shortVecs, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => (mem_shortIdeal F).mpr ⟨?_, hu.1.1 i⟩, hu.1.2⟩
          rw [mem_idealS_iff]
          intro j hj
          rw [← hs.2, Finset.mem_filter] at hj
          exact (hu.2 i j hj.1).mp hj.2
  calc (badSet F m S B).card
      ≤ ∑ p ∈ SV ×ˢ reps, (A p.1 p.2).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ p ∈ SV ×ˢ reps, ∏ i, w (p.1 i) p.2 := Finset.sum_le_sum fun p _ => hA p.1 p.2
    _ = ∑ s ∈ reps, ∑ u ∈ SV, ∏ i, w (u i) s := by
        rw [Finset.sum_product, Finset.sum_comm]
    _ = ∑ S' ∈ S.powerset, ∑ s ∈ reps.filter
          (fun s => S.filter (fun j => crt F s j = 0) = S'), ∑ u ∈ SV, ∏ i, w (u i) s := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun s => S.filter fun j => crt F s j = 0)
          (fun s _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)) _).symm
    _ ≤ ∑ S' ∈ S.powerset, ∑ s ∈ reps.filter
          (fun s => S.filter (fun j => crt F s j = 0) = S'),
            (shortVecs F m S' B).card * F.D ^ (m * (F.k - S.card + S'.card)) :=
        Finset.sum_le_sum fun S' hS' => Finset.sum_le_sum fun s hs => hu S' hS' s hs
    _ ≤ ∑ S' ∈ S.powerset, F.D ^ (S.card - S'.card) * (shortVecs F m S' B).card *
          F.D ^ (m * (F.k - S.card + S'.card)) := by
        refine Finset.sum_le_sum fun S' hS' => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        have := card_reps_le F S S' (Finset.mem_powerset.mp hS')
        refine (Finset.card_le_card fun s hs => ?_).trans this
        simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, hs.2⟩

end FheSchemes.NTRU.Regularity
