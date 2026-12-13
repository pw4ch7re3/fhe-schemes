/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Lemma32

/-!
# [SS11, Lemma 3.3]: `a^⊥(I_S)` has no unusually short vectors

**[SS11, Lemma 3.3].** "Let `n ≥ 8` be a power of 2 and `q ≥ 5`. Assume that `Φ = x^n + 1`
splits into `k_q` distinct irreducible factors modulo `q`, each of degree `d_q = n/k_q`. Then,
for `m ≥ 2` and `ε > 0`, we have

  `λ_1^∞(a^⊥(I_S)) ≥ (1/√n)·q^{1/m + (1 − 1/m)|S|/k_q − ε}` for any `0 ≤ |S| ≤ k_q`,
  `λ_1^∞(a^⊥(I_S)) ≥ q^{1/m − k_q ε}` for `|S| = 0`,

except with probability `≤ 2^{4n} q^{−εmn}` over the uniformly random choice of `a` in
`(R_q^×)^m`."

**Finding.** The proof in [SS11] bounds `N(B, k) ≤ 2^{2n} q^{(β − (|S|+k)/k_q)n}` and then sums
`N(B, k)^m`, which carries the factor `2^{2nm}`; its displayed bound `2^{2|S̄| + 2n}` drops the
`m`, and the stated `2^{4n}` does not follow. The proof gives `2^{2|S̄|}·3^{mn} ≤ 2^{4mn}` here
(`lemma3_3_first`, `lemma3_3_second`), the same constant as Lemma 3.2. The only use in [SS11]
(proof of Theorem 3.2, `m = 2`) needs any `2^{O(n)}`.

Union bound ([SS11]): for fixed `t ∈ (I_S)^m ∖ 0`,
`Pr_a[Σ t_i a_i = 0] ≤ (q^{d_q} − 1)^{−(|S̄| − k)}`
where `k` counts the `j ∉ S` with `t_i ≡ 0 mod Φ_j` for all `i` (`card_perp_units_le`); [SS11]
writes `= 1/(q^{d_q} − 1)` per factor, which is an upper bound since the forced value of
`a_i mod Φ_j` may be `0`.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

open Classical in
/-- **Definition.** The `a ∈ (R_q^×)^m` for which `a^⊥(I_S)` has a nonzero vector of infinity
norm `< B` (residue form of `λ_1^∞(a^⊥(I_S)) < B`). -/
noncomputable def perpBadSet (m : ℕ) (S : Finset (Fin F.k)) (B : ℝ) :
    Finset (Fin m → (Rq q n)ˣ) :=
  Finset.univ.filter fun a => ∃ t ∈ aPerp (fun i => (a i : Rq q n)) (idealS F S),
    t ≠ 0 ∧ ∀ i, (Rq.infNorm (t i) : ℝ) < B

open Classical in
/-- `Z(t) = {j : t_i ≡ 0 mod Φ_j for all i}`. -/
noncomputable def zeroSet {m : ℕ} (t : Fin m → Rq q n) : Finset (Fin F.k) :=
  Finset.univ.filter fun j => ∀ i, crt F (t i) j = 0

open Classical in
/-- **Lemma** (one factor `Φ_j`). If `c ≠ 0` then `#{w ∈ (K^×)^m : Σ c_i w_i = 0} ≤ D^{m−1}`. -/
lemma card_kernel_le {m : ℕ} (j : Fin F.k) (c : Fin m → Kfield F j) (i0 : Fin m)
    (hc : c i0 ≠ 0) :
    ((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Kfield F j)).erase 0).filter
      fun w => ∑ i, c i * w i = 0).card ≤ F.D ^ (m - 1) := by
  set T := Fintype.piFinset fun _ : {i : Fin m // i ≠ i0} =>
    (Finset.univ : Finset (Kfield F j)).erase 0
  have hmaps : ∀ w ∈ (Fintype.piFinset fun _ : Fin m =>
      (Finset.univ : Finset (Kfield F j)).erase 0).filter (fun w => ∑ i, c i * w i = 0),
      (fun i : {i : Fin m // i ≠ i0} => w i) ∈ T := by
    intro w hw
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hw
    simp only [T, Fintype.mem_piFinset]
    exact fun i => hw.1 i
  have hinj : Set.InjOn (fun w : Fin m → Kfield F j => fun i : {i : Fin m // i ≠ i0} => w i)
      ((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Kfield F j)).erase 0).filter
        fun w => ∑ i, c i * w i = 0) := by
    intro w hw w' hw' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw hw'
    have hoff : ∀ i, i ≠ i0 → w i = w' i := fun i hi => congrFun h ⟨i, hi⟩
    funext i
    by_cases hi : i = i0
    · subst hi
      have e1 := hw.2
      have e2 := hw'.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e1 e2
      have hsum : ∑ x ∈ Finset.univ.erase i, c x * w x = ∑ x ∈ Finset.univ.erase i, c x * w' x :=
        Finset.sum_congr rfl fun x hx => by rw [hoff x (Finset.ne_of_mem_erase hx)]
      rw [hsum] at e1
      exact mul_left_cancel₀ hc (by linear_combination e1 - e2)
    · exact hoff i hi
  have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_K_sub_one, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique] at h1
  exact h1

open Classical in
/-- **Lemma** (one `t` of the union bound). `#{a ∈ (R_q^×)^m : Σ t_i a_i = 0} ≤
D^{m |Z(t)|}·D^{(m−1)(k_q − |Z(t)|)}`. -/
theorem card_perp_units_le {m : ℕ} (t : Fin m → Rq q n) :
    ((Finset.univ : Finset (Fin m → (Rq q n)ˣ)).filter
        fun a => ∑ i, t i * (a i : Rq q n) = 0).card ≤
      F.D ^ (m * (zeroSet F t).card) * F.D ^ ((m - 1) * (F.k - (zeroSet F t).card)) := by
  set C : (j : Fin F.k) → Finset (Fin m → Kfield F j) := fun j =>
    (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Kfield F j)).erase 0).filter
      fun w => ∑ i, crt F (t i) j * w i = 0
  set φ : (Fin m → (Rq q n)ˣ) → ((j : Fin F.k) → Fin m → Kfield F j) :=
    fun a j i => crt F (a i : Rq q n) j
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin m → (Rq q n)ˣ)).filter
      (fun a => ∑ i, t i * (a i : Rq q n) = 0), φ a ∈ Fintype.piFinset C := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Fintype.mem_piFinset]
    intro j
    simp only [C, φ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨fun i => (isUnit_iff_crt F _).mp (a i).isUnit j, ?_⟩
    have := congrFun (congrArg (crt F) ha.2) j
    simpa [map_sum] using this
  have h1 := Finset.card_le_card_of_injOn _ hmaps (fun a _ b _ h => funext fun i => Units.ext
    ((crt F).injective (funext fun j => congrFun (congrFun h j) i)))
  rw [Fintype.card_piFinset] at h1
  refine h1.trans ?_
  have hj : ∀ j, (C j).card ≤ if j ∈ zeroSet F t then F.D ^ m else F.D ^ (m - 1) := by
    intro j
    split_ifs with hz
    · refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_K_sub_one, Finset.card_univ, Fintype.card_fin]
    · simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hz
      obtain ⟨i0, hi0⟩ := hz
      exact card_kernel_le F j _ i0 hi0
  calc ∏ j, (C j).card ≤ ∏ j, (if j ∈ zeroSet F t then F.D ^ m else F.D ^ (m - 1)) :=
        Finset.prod_le_prod fun j _ => hj j
    _ = F.D ^ (m * (zeroSet F t).card) * F.D ^ ((m - 1) * (F.k - (zeroSet F t).card)) := by
        have hZ : ((Finset.univ : Finset (Fin F.k)).filter fun j => j ∈ zeroSet F t).card =
            (zeroSet F t).card := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin F.k)))
          (fun j => j ∈ zeroSet F t)
        rw [hZ, Finset.card_univ, Fintype.card_fin] at hc
        have hn : ((Finset.univ : Finset (Fin F.k)).filter fun j => ¬ j ∈ zeroSet F t).card =
            F.k - (zeroSet F t).card := by omega
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hZ, hn, ← pow_mul, ← pow_mul,
          mul_comm m, mul_comm (m - 1)]

lemma exp_identity' {m z k : ℕ} (hm : 1 ≤ m) (hz : z ≤ k) :
    m * z + ((m - 1) * (k - z) + (k - z)) = m * k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = z + r := ⟨k - z, by omega⟩
  rw [Nat.add_sub_cancel_left]; simp; ring

lemma subset_zeroSet {m : ℕ} {S : Finset (Fin F.k)} {t : Fin m → Rq q n}
    (ht : ∀ i, t i ∈ idealS F S) : S ⊆ zeroSet F t := by
  classical
  intro j hj
  simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun i => (mem_idealS_iff F S (t i)).mp (ht i) j hj

/-- **Theorem** (union bound of [SS11, Lemma 3.3], normalized).
`#perpBad ≤ D^{m k_q} Σ_{S' ⊆ S̄} (2/q^{d_q})^{k_q − |S| − |S'|}
  · #{short t ∈ (I_{S ∪ S'})^m ∖ 0}`. -/
theorem card_perpBad_le_real {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin F.k)) (B : ℝ) :
    ((perpBadSet F m S B).card : ℝ) ≤ (F.D : ℝ) ^ (m * F.k) * ∑ S' ∈ Sᶜ.powerset,
      (2 / (q : ℝ) ^ F.d) ^ (F.k - S.card - S'.card) * (shortVecs F m (S ∪ S') B).card := by
  classical
  set A : (Fin m → Rq q n) → Finset (Fin m → (Rq q n)ˣ) := fun t =>
    (Finset.univ : Finset (Fin m → (Rq q n)ˣ)).filter fun a => ∑ i, t i * (a i : Rq q n) = 0
  have hD : (0 : ℝ) < F.D := by exact_mod_cast D_pos F
  have hqd : (0 : ℝ) < (q : ℝ) ^ F.d := by have := one_lt_q (q := q); positivity
  have hsub : perpBadSet F m S B ⊆ (shortVecs F m S B).biUnion A := by
    intro a ha
    simp only [perpBadSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨t, ⟨htI, hts⟩, ht0, htB⟩ := ha
    rw [Finset.mem_biUnion]
    refine ⟨t, ?_, ?_⟩
    · simp only [shortVecs, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i => (mem_shortIdeal F).mpr ⟨htI i, htB i⟩, ht0⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hts
  -- per-`t` bound in `ℝ`
  have hz : ∀ t : Fin m → Rq q n, ((A t).card : ℝ) ≤
      (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - (zeroSet F t).card) := by
    intro t
    have hzk : (zeroSet F t).card ≤ F.k := by simpa using (zeroSet F t).card_le_univ
    have h := card_perp_units_le F t
    calc ((A t).card : ℝ) ≤ (F.D : ℝ) ^ (m * (zeroSet F t).card) *
          (F.D : ℝ) ^ ((m - 1) * (F.k - (zeroSet F t).card)) := by exact_mod_cast h
      _ = (F.D : ℝ) ^ (m * F.k) * ((F.D : ℝ) ^ (F.k - (zeroSet F t).card))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ (by positivity), mul_assoc, ← pow_add, ← pow_add]
          congr 1
          exact exp_identity' hm hzk
      _ ≤ (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - (zeroSet F t).card) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← inv_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [inv_le_comm₀ hD (by positivity), inv_div]
          exact half_qd_le_D F
  calc ((perpBadSet F m S B).card : ℝ)
      ≤ ∑ t ∈ shortVecs F m S B, ((A t).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ t ∈ shortVecs F m S B,
          (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - (zeroSet F t).card) :=
        Finset.sum_le_sum fun t _ => hz t
    _ = ∑ S' ∈ Sᶜ.powerset, ∑ t ∈ (shortVecs F m S B).filter (fun t => zeroSet F t \ S = S'),
          (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - (zeroSet F t).card) := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun t => zeroSet F t \ S)
          (fun t _ => ?_) _).symm
        rw [Finset.mem_powerset]
        intro j hj; rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hj).2
    _ ≤ ∑ S' ∈ Sᶜ.powerset, (shortVecs F m (S ∪ S') B).card *
          ((F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - S.card - S'.card)) := by
        refine Finset.sum_le_sum fun S' hS' => ?_
        have hdisj : Disjoint S S' := by
          rw [Finset.mem_powerset] at hS'
          exact Finset.disjoint_left.mpr fun j h1 h2 => Finset.mem_compl.mp (hS' h2) h1
        calc ∑ t ∈ (shortVecs F m S B).filter (fun t => zeroSet F t \ S = S'),
              (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - (zeroSet F t).card)
            = ∑ t ∈ (shortVecs F m S B).filter (fun t => zeroSet F t \ S = S'),
              (F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - S.card - S'.card) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [Finset.mem_filter] at ht
              have hSZ : S ⊆ zeroSet F t := by
                simp only [shortVecs, Finset.mem_filter, Fintype.mem_piFinset] at ht
                exact subset_zeroSet F fun i => ((mem_shortIdeal F).mp (ht.1.1 i)).1
              have hZ : zeroSet F t = S ∪ S' := by
                rw [← ht.2, Finset.union_sdiff_of_subset hSZ]
              rw [hZ, Finset.card_union_of_disjoint hdisj, Nat.sub_sub]
          _ = ((shortVecs F m S B).filter (fun t => zeroSet F t \ S = S')).card *
              ((F.D : ℝ) ^ (m * F.k) * (2 / (q : ℝ) ^ F.d) ^ (F.k - S.card - S'.card)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_)
              rw [Finset.mem_filter] at ht
              simp only [shortVecs, Finset.mem_filter, Fintype.mem_piFinset] at ht ⊢
              have hSZ : S ⊆ zeroSet F t :=
                subset_zeroSet F fun i => ((mem_shortIdeal F).mp (ht.1.1 i)).1
              refine ⟨fun i => (mem_shortIdeal F).mpr ⟨?_, ((mem_shortIdeal F).mp (ht.1.1 i)).2⟩,
                ht.1.2⟩
              rw [mem_idealS_iff]
              intro j hj
              have : j ∈ zeroSet F t := by
                rcases Finset.mem_union.mp hj with h | h
                · exact hSZ h
                · rw [← ht.2] at h; exact (Finset.mem_sdiff.mp h).1
              simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this i
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero n] in
lemma card_union_compl {S S' : Finset (Fin F.k)} (hS' : S' ∈ Sᶜ.powerset) :
    (S ∪ S').card = S.card + S'.card ∧ S.card + S'.card ≤ F.k := by
  rw [Finset.mem_powerset] at hS'
  have hdisj : Disjoint S S' :=
    Finset.disjoint_left.mpr fun j h1 h2 => Finset.mem_compl.mp (hS' h2) h1
  have h := Finset.card_union_of_disjoint hdisj
  refine ⟨h, ?_⟩
  rw [← h]; simpa using (S ∪ S').card_le_univ

/-- **Lemma 3.3, first bound** ([SS11]). With `β = 1/m + (1 − 1/m)|S|/k_q − ε` and
`B = q^β/√n`, `Pr_a[λ_1^∞(a^⊥(I_S)) < B] ≤ 2^{4mn} q^{−εmn}` ([SS11] states `2^{4n}`, see the
module docstring). -/
theorem lemma3_3_first (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin F.k)) (ε : ℝ) :
    ((perpBadSet F m S
        ((q : ℝ) ^ (1 / (m : ℝ) + (1 - 1 / (m : ℝ)) * S.card / F.k - ε) / Real.sqrt n)).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  set β := 1 / (m : ℝ) + (1 - 1 / (m : ℝ)) * S.card / F.k - ε
  set B := (q : ℝ) ^ β / Real.sqrt n
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hB0 : 0 ≤ B := by positivity
  have hkn := k_le_n F
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ S' ∈ Sᶜ.powerset,
      (2 / (q : ℝ) ^ F.d) ^ (F.k - S.card - S'.card) * (shortVecs F m (S ∪ S') B).card ≤
        2 ^ F.k * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
    intro S' hS'
    obtain ⟨hcu, hle⟩ := card_union_compl F hS'
    set a := F.k - S.card - S'.card
    by_cases hcase : β ≤ ((S ∪ S').card : ℝ) / F.k
    · have hBle : B ≤ (q : ℝ) ^ (((S ∪ S').card : ℝ) / F.k) / Real.sqrt n :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le hcase) hsn.le
      rw [shortVecs_eq_empty F fun t ht => eq_zero_of_short F hirr hBle ht]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
    · push Not at hcase
      set γ := β - ((S ∪ S').card : ℝ) / F.k
      have hγ : 0 < γ := by simp only [γ]; linarith
      set lam := (q : ℝ) ^ (((S ∪ S').card : ℝ) / F.k) / Real.sqrt n
      have hlam : 0 < lam := by positivity
      have hN := card_shortIdeal_le_first F hirr (S ∪ S') hB0 hlam le_rfl
      have h2B : 2 * B / lam = 2 * (q : ℝ) ^ γ := by
        have : B / lam = (q : ℝ) ^ β / (q : ℝ) ^ (((S ∪ S').card : ℝ) / F.k) :=
          div_div_div_cancel_right₀ hsn.ne' _ _
        rw [mul_div_assoc, this, ← Real.rpow_sub hq0]
      have hx : 1 ≤ (q : ℝ) ^ γ := Real.one_le_rpow hq1.le hγ.le
      have hN3 : ((shortIdeal F (S ∪ S') B).card : ℝ) ≤ (3 * (q : ℝ) ^ γ) ^ n := by
        refine hN.trans (pow_le_pow_left₀ (by positivity) ?_ n)
        rw [h2B]; linarith
      have hSV : ((shortVecs F m (S ∪ S') B).card : ℝ) ≤
          3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m)) := by
        calc ((shortVecs F m (S ∪ S') B).card : ℝ)
            ≤ ((shortIdeal F (S ∪ S') B).card : ℝ) ^ m := by
              exact_mod_cast card_shortVecs_le F m (S ∪ S') B
          _ ≤ ((3 * (q : ℝ) ^ γ) ^ n) ^ m := pow_le_pow_left₀ (by positivity) hN3 m
          _ = 3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m)) := by
              rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ γ), ← Real.rpow_mul hq0.le]
              push_cast; ring_nf
      have h2q : (2 / (q : ℝ) ^ F.d) ^ a = 2 ^ a * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ))) := by
        rw [div_pow, ← pow_mul, div_eq_mul_inv,
          show ((F.d : ℝ) * (a : ℕ)) = (((F.d * a) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hq0.le, Real.rpow_natCast]
      have hexp : -((F.d : ℝ) * (a : ℕ)) + γ * (n * m) ≤ -(ε * m * n) := by
        have ha : (a : ℝ) = F.k - S.card - S'.card := by
          simp only [a]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [ha, d_real F]
        simp only [γ, β]
        rw [hcu]
        push_cast
        have : -(n / F.k * (F.k - S.card - S'.card)) +
            (1 / m + (1 - 1 / m) * S.card / F.k - ε - (S.card + S'.card) / F.k) * (n * m) +
              ε * m * n = (n / F.k) * S'.card * (1 - m) := by
          field_simp; ring
        have hneg : (n / F.k) * S'.card * (1 - (m : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(by exact_mod_cast hm :
            (1 : ℝ) ≤ m)])
        linarith
      calc (2 / (q : ℝ) ^ F.d) ^ a * (shortVecs F m (S ∪ S') B).card
          ≤ 2 ^ a * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ))) *
              (3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m))) := by
            rw [h2q]; exact mul_le_mul_of_nonneg_left hSV (by positivity)
        _ = 2 ^ a * 3 ^ (n * m) * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ)) + γ * (n * m)) := by
            rw [Real.rpow_add hq0]; ring
        _ ≤ 2 ^ F.k * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hmain := card_perpBad_le_real F hm S B
  rw [card_unitsVec, ← pow_mul]
  push_cast
  have hSc : Sᶜ.card ≤ F.k := by simpa using Sᶜ.card_le_univ
  calc ((perpBadSet F m S B).card : ℝ)
      ≤ (F.D : ℝ) ^ (m * F.k) * (2 ^ Sᶜ.card * (2 ^ F.k * 3 ^ (n * m) *
          (q : ℝ) ^ (-(ε * m * n)))) :=
        hmain.trans (mul_le_mul_of_nonneg_left (sum_powerset_le F hterm) (by positivity))
    _ ≤ (F.D : ℝ) ^ (m * F.k) * (2 ^ F.k * (2 ^ F.k * 3 ^ (n * m) *
          (q : ℝ) ^ (-(ε * m * n)))) := by
        gcongr; norm_num
    _ = (2 : ℝ) ^ (F.k + F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) *
          (F.D : ℝ) ^ (F.k * m) := by rw [pow_add, mul_comm m F.k]; ring
    _ ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * (F.D : ℝ) ^ (F.k * m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        calc (2 : ℝ) ^ (F.k + F.k) * 3 ^ (n * m) ≤ 2 ^ (n + n) * 4 ^ (n * m) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
          _ ≤ 2 ^ (4 * m * n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- **Lemma 3.3, second bound** ([SS11]). For `S = ∅` and `B = q^{1/m − k_q ε}`,
`Pr_a[λ_1^∞(a^⊥) < B] ≤ 2^{4mn} q^{−εmn}`. -/
theorem lemma3_3_second {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    ((perpBadSet F m ∅ ((q : ℝ) ^ (1 / (m : ℝ) - F.k * ε))).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  set B := (q : ℝ) ^ (1 / (m : ℝ) - F.k * ε)
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hkn := k_le_n F
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_or_gt ε 0 with hε | hε
  · have h1 : (1 : ℝ) ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_rpow hq1.le (by nlinarith [mul_nonneg hm0.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
    calc ((perpBadSet F m ∅ B).card : ℝ) ≤ Fintype.card (Fin m → (Rq q n)ˣ) := by
          exact_mod_cast Finset.card_le_univ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hterm : ∀ S' ∈ (∅ : Finset (Fin F.k))ᶜ.powerset,
      (2 / (q : ℝ) ^ F.d) ^ (F.k - (∅ : Finset (Fin F.k)).card - S'.card) *
        (shortVecs F m (∅ ∪ S') B).card ≤ 2 ^ F.k * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
    intro S' _
    rw [Finset.card_empty, Nat.sub_zero, Finset.empty_union]
    have hrhs : 0 ≤ 2 ^ F.k * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by positivity
    by_cases hfull : S' = Finset.univ
    · subst hfull
      rw [shortVecs_eq_empty F fun t ht =>
        eq_zero_of_mem_idealS_univ F ((mem_shortIdeal F).mp ht).1]
      simpa using hrhs
    by_cases hB1 : B ≤ 1
    · rw [shortVecs_eq_empty F fun t ht =>
        eq_zero_of_infNorm_lt_one ((((mem_shortIdeal F).mp ht).2).trans_le hB1)]
      simpa using hrhs
    push Not at hB1
    have hk' : S'.card < F.k := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
      simpa using this
    set e := n - (ΦS F S').natDegree
    have he : e = (F.k - S'.card) * F.d := by
      simp only [e]; rw [natDegree_ΦS_eq, Nat.sub_mul, mul_comm F.k F.d, F.d_mul_k]
    have hN := card_shortIdeal_le_second F S' (B := B) (by positivity)
    have hN3 : ((shortIdeal F S' B).card : ℝ) ≤ (3 * B) ^ e :=
      hN.trans (pow_le_pow_left₀ (by positivity) (by linarith) e)
    set a := F.k - S'.card
    have hSV : ((shortVecs F m S' B).card : ℝ) ≤ 3 ^ (e * m) * B ^ (e * m) := by
      calc ((shortVecs F m S' B).card : ℝ) ≤ ((shortIdeal F S' B).card : ℝ) ^ m := by
            exact_mod_cast card_shortVecs_le F m S' B
        _ ≤ ((3 * B) ^ e) ^ m := pow_le_pow_left₀ (by positivity) hN3 m
        _ = 3 ^ (e * m) * B ^ (e * m) := by rw [← pow_mul, mul_pow]
    have h2q : (2 / (q : ℝ) ^ F.d) ^ a = 2 ^ a * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ))) := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv,
        show ((F.d : ℝ) * (a : ℕ)) = (((F.d * a) : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hBe : B ^ (e * m) = (q : ℝ) ^ ((1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast B, ← Real.rpow_mul hq0.le]
    have hexp : -((F.d : ℝ) * (a : ℕ)) + (1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)
        ≤ -(ε * m * n) := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hnd : (n : ℝ) = F.d * F.k := by exact_mod_cast F.d_mul_k.symm
      rw [he]
      push_cast
      rw [hnd]
      have hd : (0 : ℝ) < F.d := by exact_mod_cast F.d_pos
      have : -(F.d * a) + (1 / m - F.k * ε) * (a * F.d * m) = -(a * F.d * m * F.k * ε) := by
        field_simp; ring
      rw [this]
      have : ε * m * (F.d * F.k) ≤ a * F.d * m * F.k * ε := by
        have := mul_le_mul_of_nonneg_right ha1
          (show 0 ≤ ε * m * (F.d * F.k) by positivity)
        linarith
      linarith
    calc (2 / (q : ℝ) ^ F.d) ^ a * (shortVecs F m S' B).card
        ≤ 2 ^ a * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ))) * (3 ^ (e * m) * B ^ (e * m)) := by
          rw [h2q]; exact mul_le_mul_of_nonneg_left hSV (by positivity)
      _ = 2 ^ a * 3 ^ (e * m) * (q : ℝ) ^ (-((F.d : ℝ) * (a : ℕ)) +
            (1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)) := by
          rw [hBe, Real.rpow_add hq0]; ring
      _ ≤ 2 ^ F.k * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
          refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
              (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (by positivity) (by positivity)
  have hmain := card_perpBad_le_real F hm ∅ B
  rw [card_unitsVec, ← pow_mul]
  push_cast
  calc ((perpBadSet F m ∅ B).card : ℝ)
      ≤ (F.D : ℝ) ^ (m * F.k) * (2 ^ (∅ : Finset (Fin F.k))ᶜ.card * (2 ^ F.k * 3 ^ (n * m) *
          (q : ℝ) ^ (-(ε * m * n)))) :=
        hmain.trans (mul_le_mul_of_nonneg_left (sum_powerset_le F hterm) (by positivity))
    _ = (2 : ℝ) ^ (F.k + F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) *
          (F.D : ℝ) ^ (F.k * m) := by
        rw [Finset.compl_empty, Finset.card_univ, Fintype.card_fin, pow_add, mul_comm m F.k]; ring
    _ ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * (F.D : ℝ) ^ (F.k * m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        calc (2 : ℝ) ^ (F.k + F.k) * 3 ^ (n * m) ≤ 2 ^ (n + n) * 4 ^ (n * m) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
          _ ≤ 2 ^ (4 * m * n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- **Lemma.** For `B ≤ q`, a nonzero integer vector `x ∈ a^⊥(I_S)` with `‖x‖_∞ < B` puts `a`
in `perpBadSet`: `λ_1^∞(a^⊥(I_S)) < B ⇒ a ∈ perpBadSet F m S B`. -/
theorem mem_perpBadSet_of_short {m : ℕ} {S : Finset (Fin F.k)} {B : ℝ} (hBq : B ≤ q)
    (a : Fin m → (Rq q n)ˣ) (x : Fin m → Fin n → ℤ) (hx0 : x ≠ 0)
    (hx : (fun i => redHom q n (x i)) ∈ aPerp (fun i => (a i : Rq q n)) (idealS F S))
    (hxB : ∀ i j, |((x i j : ℤ) : ℝ)| < B) : a ∈ perpBadSet F m S B := by
  classical
  simp only [perpBadSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨_, hx, ?_, fun i => infNorm_redHom_le (hxB i)⟩
  intro h0
  apply hx0
  funext i j
  have h := congrArg (fun u => coeff (u i) j) h0
  simp only [coeff_redHom, Pi.zero_apply, map_zero] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hlt : |x i j| < (q : ℤ) := by
    have := (hxB i j).trans_le hBq
    exact_mod_cast this
  exact Int.eq_zero_of_abs_lt_dvd h hlt

end FheSchemes.NTRU.Regularity
