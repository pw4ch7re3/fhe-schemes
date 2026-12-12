/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Chebyshev nodes and the node polynomial of [HK20, §4.1]

[HK20, §4.1] ("Our Optimized Nodes") place `d_i` Chebyshev nodes in each interval
`I_i = [c_i − ε, c_i + ε]` (`c_i = i − 1/4`): `t_{i,j} = c_i + ε·cos((2j − 1)π/(2d_i))`, and state

  `‖w(t)‖ ≤ (1/2^{d_i−1}) · ε^{d_i} · Π_{j=1}^{K−1−i} (j + ε)^{d_{i+j}} · Π_{j=1}^{K−1+i} (j + ε)^{d_{i−j}}`

for `t ∈ I_i`, where `w(t) = Π (t − t_{l,j})`. The paper gives no proof. We prove it:

* the own interval contributes `ε^{d}·|Π_k (s − x_k)| = ε^d |T_d(s)|/2^{d−1} ≤ ε^d/2^{d−1}`
  (`abs_prod_sub_chebNode_le`, from `T_d = 2^{d−1} Π (X − x_k)`, `eval_T_eq_prod`);
* another interval `I_l` contributes at most `(|i − l| + ε)^{d_l}`. This is *not* the naive
  bound: a single factor `|t − t_{l,k}|` can reach `|i − l| + 2ε`. It holds for the product
  because the nodes are symmetric (`Σ x_k = 0`), so by AM–GM `Π |y − x_k| ≤ |y|^d` for `|y| ≥ 1`
  (`prod_abs_sub_chebNode_le`).

Main result: `abs_hkW_le` (needs `ε ≤ 1/2`).
-/

namespace FheSchemes.Approx

open Real Finset Polynomial
open Polynomial.Chebyshev (T)

/-- The `k`-th Chebyshev node `x_k = cos((2k + 1)π/(2d))` (`k < d`). -/
noncomputable def chebNode (d k : ℕ) : ℝ := cos ((2 * k + 1) * π / (2 * d))

/-- `T_d(s) = 2^{d−1} Π_{k<d} (s − x_k)`. -/
theorem eval_T_eq_prod (d : ℕ) (s : ℝ) :
    (T ℝ d).eval s = 2 ^ (d - 1) * ∏ k ∈ range d, (s - chebNode d k) := by
  have hcard : Multiset.card (T ℝ d).roots = (T ℝ d).natDegree := by
    rw [Chebyshev.roots_T_real, Chebyshev.natDegree_T, Int.natAbs_natCast]
    simp only [Finset.card_val]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range d).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup d)
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← h, eval_mul, eval_C, Chebyshev.leadingCoeff_T, Int.natAbs_natCast, eval_multiset_prod,
    Chebyshev.roots_T_real]
  congr 1
  rw [Finset.image_val_of_injOn ((Finset.range d).nodup_map_iff_injOn.mp
    (Chebyshev.roots_T_real_nodup d))]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  rfl

/-- **Local factor**: `|Π (s − x_k)| ≤ 1/2^{d−1}` for `|s| ≤ 1`. -/
theorem abs_prod_sub_chebNode_le (d : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    |∏ k ∈ range d, (s - chebNode d k)| ≤ 1 / 2 ^ (d - 1) := by
  have h := eval_T_eq_prod d s
  have hT : |(T ℝ d).eval s| ≤ 1 := Chebyshev.abs_eval_T_real_le_one d hs
  rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (d - 1))] at hT
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hT

/-- The nodes are symmetric: `Σ_k x_k = 0`. -/
lemma sum_chebNode (d : ℕ) : ∑ k ∈ range d, chebNode d k = 0 := by
  have h : ∑ k ∈ range d, chebNode d k = -∑ k ∈ range d, chebNode d k := by
    conv_rhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have hd : (d : ℝ) ≠ 0 := by have : 0 < d := by omega
                                exact_mod_cast this.ne'
    rw [chebNode, chebNode, show ((2 * ((d - 1 - k : ℕ) : ℝ) + 1) * π / (2 * d)) =
      π - (2 * k + 1) * π / (2 * d) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; field_simp; ring,
      cos_pi_sub, neg_neg]
  linarith

/-- AM–GM in the form used here: `Π z_k ≤ A^d` when `z ≥ 0` and `Σ_{k<d} z_k = d·A`. -/
lemma prod_le_pow_of_sum_eq {d : ℕ} {z : ℕ → ℝ} {A : ℝ} (hz : ∀ k ∈ range d, 0 ≤ z k)
    (hsum : ∑ k ∈ range d, z k = d * A) : ∏ k ∈ range d, z k ≤ A ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := geom_mean_le_arith_mean (range d) (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp [hd]) hz
  simp only [rpow_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [hsum, mul_div_cancel_left₀ _ hd'.ne'] at h
  have hP : 0 ≤ ∏ k ∈ range d, z k := prod_nonneg hz
  calc ∏ k ∈ range d, z k = ((∏ k ∈ range d, z k) ^ (d : ℝ)⁻¹) ^ d := by
        rw [rpow_inv_natCast_pow hP hd.ne']
    _ ≤ A ^ d := pow_le_pow_left₀ (rpow_nonneg hP _) h d

/-- **Far factor**: `Π |y − x_k| ≤ |y|^d` for `|y| ≥ 1`. -/
theorem prod_abs_sub_chebNode_le (d : ℕ) {y : ℝ} (hy : 1 ≤ |y|) :
    ∏ k ∈ range d, |y - chebNode d k| ≤ |y| ^ d := by
  have hx : ∀ k, |chebNode d k| ≤ 1 := fun k => abs_cos_le_one _
  refine prod_le_pow_of_sum_eq (fun k _ => abs_nonneg _) ?_
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢
    rw [sum_congr rfl fun k _ => abs_of_nonneg (by linarith [(abs_le.1 (hx k)).2] :
      0 ≤ y - chebNode d k), sum_sub_distrib, sum_chebNode]
    simp
  · rw [abs_of_neg h0] at hy ⊢
    rw [sum_congr rfl fun k _ => abs_of_nonpos (by linarith [(abs_le.1 (hx k)).1] :
      y - chebNode d k ≤ 0)]
    simp only [neg_sub, sum_sub_distrib, sum_chebNode, sum_const, card_range, nsmul_eq_mul]
    ring

/-- The node polynomial of [HK20, §4.1] for intervals `I_l = [c_l − ε, c_l + ε]`, `l ∈ L`, with
`d_l` Chebyshev nodes each: `w(t) = Π_l Π_{k<d_l} (t − c_l − ε x_{d_l,k})`. -/
noncomputable def hkW (L : Finset ℤ) (c : ℤ → ℝ) (dd : ℤ → ℕ) (ε t : ℝ) : ℝ :=
  ∏ l ∈ L, ∏ k ∈ range (dd l), (t - (c l + ε * chebNode (dd l) k))

/-- One interval's factor, scaled: `Π_k (t − c − εx_k) = ε^d Π_k ((t − c)/ε − x_k)`. -/
lemma prod_interval_eq {d : ℕ} {c ε t : ℝ} (hε : 0 < ε) :
    ∏ k ∈ range d, (t - (c + ε * chebNode d k)) =
      ε ^ d * ∏ k ∈ range d, ((t - c) / ε - chebNode d k) := by
  rw [← card_range d, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  field_simp
  ring

/-- **Theorem** ([HK20, §4.1], bound on `‖w(t)‖`). For `t ∈ I_i`, centers `c_l = l + δ`,
`0 < ε ≤ 1/2`: `|w(t)| ≤ ε^{d_i}/2^{d_i − 1} · Π_{l ≠ i} (|i − l| + ε)^{d_l}`. -/
theorem abs_hkW_le (L : Finset ℤ) (δ : ℝ) (dd : ℤ → ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {i : ℤ} (hi : i ∈ L) {t : ℝ} (ht : |t - (i + δ)| ≤ ε) :
    |hkW L (fun l => l + δ) dd ε t| ≤
      ε ^ dd i / 2 ^ (dd i - 1) * ∏ l ∈ L.erase i, (|(i : ℝ) - l| + ε) ^ dd l := by
  have far : ∀ l ∈ L.erase i, |∏ k ∈ range (dd l), (t - ((l : ℝ) + δ + ε * chebNode (dd l) k))| ≤
      (|(i : ℝ) - l| + ε) ^ dd l := by
    intro l hl
    have hli : l ≠ i := ne_of_mem_erase hl
    have hdist : 1 ≤ |(i : ℝ) - l| := by
      have : (1 : ℤ) ≤ |i - l| := Int.one_le_abs (sub_ne_zero.2 hli.symm)
      exact_mod_cast this
    have hy : 1 ≤ |(t - (l + δ)) / ε| := by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
      have : |(i : ℝ) - l| ≤ |t - (l + δ)| + |t - (i + δ)| := by
        calc |(i : ℝ) - l| = |(t - (l + δ)) - (t - (i + δ))| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith
    have hfar := prod_abs_sub_chebNode_le (dd l) hy
    rw [prod_interval_eq hε, abs_mul, abs_pow, abs_of_pos hε, abs_prod]
    have hup : |t - (l + δ)| ≤ |(i : ℝ) - l| + ε := by
      calc |t - (l + δ)| = |(t - (i + δ)) + ((i : ℝ) - l)| := by ring_nf
        _ ≤ |t - (i + δ)| + |(i : ℝ) - l| := abs_add_le _ _
        _ ≤ _ := by linarith
    calc ε ^ dd l * ∏ k ∈ range (dd l), |(t - (l + δ)) / ε - chebNode (dd l) k|
        ≤ ε ^ dd l * |(t - (l + δ)) / ε| ^ dd l := mul_le_mul_of_nonneg_left hfar (by positivity)
      _ = |t - (l + δ)| ^ dd l := by
        rw [← mul_pow, abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne']
      _ ≤ (|(i : ℝ) - l| + ε) ^ dd l := pow_le_pow_left₀ (abs_nonneg _) hup _
  rw [hkW, ← mul_prod_erase L _ hi, abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  rotate_left
  · rw [abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l hl => ?_)
    exact far l hl
  · -- own interval
    rw [prod_interval_eq hε, abs_mul, abs_pow, abs_of_pos hε]
    have hs : |(t - (i + δ)) / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_one hε]; exact ht
    have := abs_prod_sub_chebNode_le (dd i) hs
    calc ε ^ dd i * |∏ k ∈ range (dd i), ((t - (i + δ)) / ε - chebNode (dd i) k)|
        ≤ ε ^ dd i * (1 / 2 ^ (dd i - 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε ^ dd i / 2 ^ (dd i - 1) := by ring

/-- Scaling ([HK20, §4.3], nodes `t̃_{i,j} = t_{i,j}/2^r`): with centers `σ(l + δ)` and radius
`σε`, `w(σu) = σ^{Σ d_l} · w(u)`. -/
lemma hkW_scale (L : Finset ℤ) (δ : ℝ) (dd : ℤ → ℕ) (σ ε u : ℝ) :
    hkW L (fun l => σ * (l + δ)) dd (σ * ε) (σ * u) =
      σ ^ (∑ l ∈ L, dd l) * hkW L (fun l => l + δ) dd ε u := by
  rw [hkW, hkW, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [← card_range (dd l), ← prod_const, card_range, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by ring

/-- The nodes of [HK20, §4.1/§4.3] as a family over `Σ l ∈ L, range d_l`. -/
noncomputable def hkNode (dd : ℤ → ℕ) (σ δ ε : ℝ) (x : Σ _ : ℤ, ℕ) : ℝ :=
  σ * (x.1 + δ) + σ * ε * chebNode (dd x.1) x.2

lemma chebNode_injOn (d : ℕ) : Set.InjOn (chebNode d) (range d) := by
  have := (Finset.range d).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup d)
  intro a ha b hb h
  exact this ha hb h

/-- For `ε < 1/2` and `σ ≠ 0` the nodes are pairwise distinct. -/
lemma hkNode_injOn (L : Finset ℤ) (dd : ℤ → ℕ) {σ ε : ℝ} (δ : ℝ) (hσ : σ ≠ 0) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) : Set.InjOn (hkNode dd σ δ ε) (L.sigma fun l => range (dd l)) := by
  rintro ⟨l, k⟩ hx ⟨l', k'⟩ hy h
  simp only [hkNode] at h
  have hxk : |chebNode (dd l) k| ≤ 1 := abs_cos_le_one _
  have hyk : |chebNode (dd l') k'| ≤ 1 := abs_cos_le_one _
  have h' : (l : ℝ) - l' = ε * (chebNode (dd l') k' - chebNode (dd l) k) := by
    have := mul_left_cancel₀ hσ (show σ * ((l : ℝ) + δ + ε * chebNode (dd l) k) =
      σ * ((l' : ℝ) + δ + ε * chebNode (dd l') k') by linear_combination h)
    linarith
  have hll : l = l' := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
      have : (1 : ℤ) ≤ |l - l'| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    rw [h', abs_mul, abs_of_pos hε] at h1
    have : |chebNode (dd l') k' - chebNode (dd l) k| ≤ 2 := by
      calc _ ≤ |chebNode (dd l') k'| + |chebNode (dd l) k| := abs_sub _ _
        _ ≤ 2 := by linarith
    nlinarith
  subst hll
  have hk : chebNode (dd l) k = chebNode (dd l) k' := by
    rw [sub_self] at h'
    have := mul_eq_zero.1 h'.symm
    rcases this with h0 | h0
    · exact absurd h0 hε.ne'
    · linarith
  have hx' : k ∈ range (dd l) := (mem_sigma.1 hx).2
  have hy' : k' ∈ range (dd l) := (mem_sigma.1 hy).2
  rw [chebNode_injOn (dd l) hx' hy' hk]

/-- `w` as a product over the node family equals `hkW`. -/
lemma prod_hkNode_eq (L : Finset ℤ) (dd : ℤ → ℕ) (σ δ ε t : ℝ) :
    ∏ x ∈ L.sigma (fun l => range (dd l)), (t - hkNode dd σ δ ε x) =
      hkW L (fun l => σ * (l + δ)) dd (σ * ε) t := by
  rw [prod_sigma, hkW]
  refine prod_congr rfl fun l _ => prod_congr rfl fun k _ => ?_
  simp only [hkNode]

end FheSchemes.Approx
