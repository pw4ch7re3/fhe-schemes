/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.DiscreteGaussian

/-!
# An upper bound on the smoothing parameter ([SS11, Lemma 2.1], `ℓ∞` part)

**[SS11, Lemma 2.1]** ([Pei08, Lemma 3.5], [MR04, Lemma 3.3]). "For any full-rank lattice
`L ⊆ ℝⁿ` and `δ ∈ (0, 1)`, we have
`η_δ(L) ≤ √(ln(2n(1 + 1/δ))/π) · min(λ_n(L), 1/λ₁^∞(L̂))`."

This file proves the `1/λ₁^∞(L̂)` bound ([Pei08, Lemma 3.5]) for `q`-ary lattices
(`lemma2_1_dual`). The proof is Peikert's: by Banaszczyk's coordinatewise tail bound
(`tail_coord_le`), `ρ_s({x ∈ Λ : |x_i| ≥ r}) ≤ 2e^{−πr²/s²}·ρ_s(Λ)`, proved here by comparing
`ρ_s(x)` with `ρ_s(x ∓ r·e_i)` and using `ρ_s(Λ + v) ≤ ρ_s(Λ)` ([SS11, Lemma 2.2],
`cosetLatSum_le`). Every `x ∈ L̂ \ 0` has some `|x_i| ≥ λ₁^∞(L̂)`, so
`ρ_{1/σ}(L̂ \ 0) ≤ 2n·e^{−πλ²σ²}·(1 + ρ_{1/σ}(L̂ \ 0))`, which is `≤ δ` for the stated `σ`.

In the integer coordinates `w ∈ L_{H^⊥} = q·L̂_H`, the Gaussian is `ρ_{q/σ}` and the minimum is
`q·λ₁^∞(L̂_H)`.
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real

variable {q N : ℕ} [NeZero q]

/-- `x − a·e_i`. -/
def shiftCoord (x : Fin N → ℝ) (i : Fin N) (a : ℝ) : Fin N → ℝ :=
  fun j => x j - if j = i then a else 0

lemma sum_sq_shiftCoord (x : Fin N → ℝ) (i : Fin N) (a : ℝ) :
    ∑ j, shiftCoord x i a j ^ 2 = ∑ j, x j ^ 2 - 2 * a * x i + a ^ 2 := by
  simp only [shiftCoord, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ j, 2 * x j * (if j = i then a else 0) = 2 * a * x i := by
    simp [mul_ite, Finset.sum_ite_eq']; ring
  have h2 : ∑ j, (if j = i then a else 0) ^ 2 = a ^ 2 := by
    simp [ite_pow, Finset.sum_ite_eq']
  rw [h1, h2]

/-- If `a·x_i ≥ a²` then `ρ_s(x) ≤ e^{−πa²/s²}·ρ_s(x − a·e_i)`. -/
lemma rho_le_shift {s : ℝ} (x : Fin N → ℝ) (i : Fin N) {a : ℝ} (ha : a ^ 2 ≤ a * x i) :
    rho s x ≤ Real.exp (-π * a ^ 2 / s ^ 2) * rho s (shiftCoord x i a) := by
  rw [rho, rho, ← Real.exp_add, Real.exp_le_exp, sum_sq_shiftCoord]
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs]
  have : 0 < s ^ 2 := by positivity
  rw [← add_div, div_le_div_iff_of_pos_right this]
  nlinarith [Real.pi_pos]

open Classical in
/-- `Σ_{w ∈ L_K} ρ_s(w − c) = ρ_s(L_K − c)`. -/
lemma tsum_lat_eq {s : ℝ} (hs : 0 < s) (K : AddSubgroup (Fin N → ZMod q)) (c : Fin N → ℝ) :
    ∑' w, (if modq w ∈ K then gw s c w else 0) = cosetLatSum s K 0 (fun i => -c i) := by
  rw [← tsum_coset_eq hs c K 0]
  refine tsum_congr fun w => ?_
  congr 1
  rw [QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff]

open Classical in
/-- `ρ_s(L_K + v) ≤ ρ_s(L_K)` written over `ℤ^N`. -/
lemma tsum_lat_shift_le {s : ℝ} (hs : 0 < s) (K : AddSubgroup (Fin N → ZMod q))
    (v : Fin N → ℝ) :
    ∑' w, (if modq w ∈ K then gw s v w else 0) ≤ ∑' w, (if modq w ∈ K then gw s 0 w else 0) := by
  rw [tsum_lat_eq hs, tsum_lat_eq hs]
  have h0 : (fun i => -(0 : Fin N → ℝ) i) = 0 := by funext i; simp
  rw [h0]
  exact cosetLatSum_le hs K 0 _

lemma summable_lat {s : ℝ} (hs : 0 < s) (P : (Fin N → ℤ) → Prop) [DecidablePred P]
    (c : Fin N → ℝ) : Summable fun w => if P w then gw s c w else 0 :=
  (summable_gw hs c).of_nonneg_of_le (fun w => by split_ifs <;> simp [(gw_pos s c w).le])
    (fun w => by split_ifs <;> simp [(gw_pos s c w).le])

lemma gw_zero (s : ℝ) (w : Fin N → ℤ) : gw s 0 w = rho s (fun i => (w i : ℝ)) := by
  simp [gw]

open Classical in
/-- **Lemma** (Banaszczyk's coordinatewise tail bound, [Pei08, Lemma 2.?]/[Ban95], for
`q`-ary lattices): `ρ_s({w ∈ L_K : |w_i| ≥ r}) ≤ 2e^{−πr²/s²}·ρ_s(L_K)`. -/
theorem tail_coord_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (K : AddSubgroup (Fin N → ZMod q))
    (i : Fin N) :
    ∑' w, (if modq w ∈ K ∧ r ≤ |(w i : ℝ)| then gw s 0 w else 0)
      ≤ 2 * Real.exp (-π * r ^ 2 / s ^ 2) * ∑' w, (if modq w ∈ K then gw s 0 w else 0) := by
  set E := Real.exp (-π * r ^ 2 / s ^ 2)
  let vp : Fin N → ℝ := fun j => if j = i then r else 0
  let vm : Fin N → ℝ := fun j => if j = i then -r else 0
  have hpt : ∀ w : Fin N → ℤ, (if modq w ∈ K ∧ r ≤ |(w i : ℝ)| then gw s 0 w else 0)
      ≤ E * (if modq w ∈ K then gw s vp w else 0) + E * (if modq w ∈ K then gw s vm w else 0) := by
    intro w
    by_cases h : modq w ∈ K ∧ r ≤ |(w i : ℝ)|
    · simp only [h, and_self, ↓reduceIte, gw_zero]
      have hE : 0 ≤ E := (Real.exp_pos _).le
      have hpos1 := mul_nonneg hE (gw_pos s vp w).le
      have hpos2 := mul_nonneg hE (gw_pos s vm w).le
      rcases le_abs'.mp h.2 with hneg | hpos
      · -- `w_i ≤ −r`: shift by `−r`
        have := rho_le_shift (s := s) (fun j => (w j : ℝ)) i (a := -r) (by nlinarith)
        have he : shiftCoord (fun j => (w j : ℝ)) i (-r) = fun j => (w j : ℝ) - vm j := rfl
        rw [he, neg_sq] at this
        have : rho s (fun j => (w j : ℝ)) ≤ E * gw s vm w := this
        linarith
      · have := rho_le_shift (s := s) (fun j => (w j : ℝ)) i (a := r) (by nlinarith)
        have he : shiftCoord (fun j => (w j : ℝ)) i r = fun j => (w j : ℝ) - vp j := rfl
        rw [he] at this
        have : rho s (fun j => (w j : ℝ)) ≤ E * gw s vp w := this
        linarith
    · simp only [h, ↓reduceIte]
      have hE : 0 ≤ E := (Real.exp_pos _).le
      split_ifs <;> nlinarith [gw_pos s vp w, gw_pos s vm w]
  have hs1 := summable_lat hs (fun w => modq w ∈ K ∧ r ≤ |(w i : ℝ)|) 0
  have hsp := (summable_lat hs (fun w => modq w ∈ K) vp).mul_left E
  have hsm := (summable_lat hs (fun w => modq w ∈ K) vm).mul_left E
  calc _ ≤ ∑' w, (E * (if modq w ∈ K then gw s vp w else 0)
            + E * (if modq w ∈ K then gw s vm w else 0)) :=
        Summable.tsum_le_tsum hpt hs1 (hsp.add hsm)
    _ = E * ∑' w, (if modq w ∈ K then gw s vp w else 0)
          + E * ∑' w, (if modq w ∈ K then gw s vm w else 0) := by
        rw [hsp.tsum_add hsm, tsum_mul_left, tsum_mul_left]
    _ ≤ E * ∑' w, (if modq w ∈ K then gw s 0 w else 0)
          + E * ∑' w, (if modq w ∈ K then gw s 0 w else 0) := by
        have hE : 0 ≤ E := (Real.exp_pos _).le
        exact add_le_add (mul_le_mul_of_nonneg_left (tsum_lat_shift_le hs K vp) hE)
          (mul_le_mul_of_nonneg_left (tsum_lat_shift_le hs K vm) hE)
    _ = _ := by ring

open Classical in
/-- `ρ_{q/σ}(L_{H^⊥}) = 1 + ρ_{1/σ}(L̂_H \ 0)`. -/
lemma tsum_perp_eq {σ : ℝ} (hσ : 0 < σ) (H : AddSubgroup (Fin N → ZMod q)) :
    ∑' w, (if modq w ∈ perp H then gw (q / σ) 0 w else 0) = 1 + dualTail σ H := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs := summable_lat (div_pos hq hσ) (fun w => modq w ∈ perp H) 0
  rw [hs.tsum_eq_add_tsum_ite 0, dualTail]
  have h0 : modq (q := q) (0 : Fin N → ℤ) = 0 := by funext i; simp [modq]
  congr 1
  · simp [h0, (perp H).zero_mem, gw, rho]
  · refine tsum_congr fun w => ?_
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte, ne_eq, not_false_eq_true, and_true, gw_zero]

open Classical in
/-- **Lemma** ([SS11, Lemma 2.1], `1/λ₁^∞(L̂)` part = [Pei08, Lemma 3.5], for `q`-ary
lattices). Let `λ ≤ λ₁^∞(L̂_H)`, i.e. every `w ∈ L_{H^⊥} \ 0` has a coordinate `|w_i| ≥ qλ`.
If `σ ≥ √(ln(2N(1 + 1/δ))/π)/λ` then `σ ≥ η_δ(L_H)`, i.e. `ρ_{1/σ}(L̂_H \ 0) ≤ δ`. -/
theorem lemma2_1_dual {σ δ lam : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hlam : 0 < lam)
    (H : AddSubgroup (Fin N → ZMod q))
    (hmin : ∀ w : Fin N → ℤ, modq w ∈ perp H → w ≠ 0 → ∃ i, q * lam ≤ |(w i : ℝ)|)
    (hσlam : Real.sqrt (Real.log (2 * N * (1 + 1 / δ)) / π) / lam ≤ σ) :
    dualTail σ H ≤ δ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set S := (q : ℝ) / σ with hS
  have hSpos : 0 < S := div_pos hq hσ
  set R := (q : ℝ) * lam with hR
  have hR0 : 0 ≤ R := by positivity
  set e := Real.exp (-π * R ^ 2 / S ^ 2) with he
  have he' : e = Real.exp (-(π * lam ^ 2 * σ ^ 2)) := by
    rw [he]; congr 1; rw [hR, hS]; field_simp
  set T := dualTail σ H with hT
  have hT0 : 0 ≤ T := dualTail_nonneg σ H
  -- the union bound over coordinates
  have hpt : ∀ w : Fin N → ℤ,
      (if modq w ∈ perp H ∧ w ≠ 0 then rho (q / σ) (fun i => (w i : ℝ)) else 0)
        ≤ ∑ i, (if modq w ∈ perp H ∧ R ≤ |(w i : ℝ)| then gw S 0 w else 0) := by
    intro w
    have hnn : ∀ i ∈ Finset.univ,
        0 ≤ (if modq w ∈ perp H ∧ R ≤ |(w i : ℝ)| then gw S 0 w else 0) := fun i _ => by
      split_ifs <;> simp [(gw_pos S 0 w).le]
    by_cases h : modq w ∈ perp H ∧ w ≠ 0
    · obtain ⟨i, hi⟩ := hmin w h.1 h.2
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
      simp only [h, and_self, ↓reduceIte, ne_eq, not_false_eq_true, hi, gw_zero, hS,
        le_refl]
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg hnn
  have hsum : ∀ i : Fin N, Summable fun w : Fin N → ℤ =>
      if modq w ∈ perp H ∧ R ≤ |(w i : ℝ)| then gw S 0 w else 0 := fun i =>
    summable_lat hSpos _ 0
  have hunion : T ≤ 2 * N * e * (1 + T) := by
    calc T ≤ ∑' w, ∑ i, (if modq w ∈ perp H ∧ R ≤ |(w i : ℝ)| then gw S 0 w else 0) :=
          Summable.tsum_le_tsum hpt (summable_dualTail hσ H)
            (summable_sum fun i _ => hsum i)
      _ = ∑ i, ∑' w, (if modq w ∈ perp H ∧ R ≤ |(w i : ℝ)| then gw S 0 w else 0) :=
          Summable.tsum_finsetSum fun i _ => hsum i
      _ ≤ ∑ _i : Fin N, 2 * e * (1 + T) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := tail_coord_le hSpos hR0 (perp H) i
          rw [tsum_perp_eq hσ H] at this
          exact this
      _ = 2 * N * e * (1 + T) := by simp; ring
  -- the choice of `σ`
  have hε : 2 * N * e ≤ δ / (1 + δ) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]; positivity
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have harg : 0 < 2 * N * (1 + 1 / δ) := by positivity
    have hlog : Real.log (2 * N * (1 + 1 / δ)) ≤ π * lam ^ 2 * σ ^ 2 := by
      have h1 : Real.sqrt (Real.log (2 * N * (1 + 1 / δ)) / π) ≤ σ * lam := by
        rwa [div_le_iff₀ hlam] at hσlam
      have hl0 : 0 ≤ Real.log (2 * N * (1 + 1 / δ)) / π := by
        apply div_nonneg _ Real.pi_pos.le
        apply Real.log_nonneg
        have : 1 ≤ 1 + 1 / δ := by have := one_div_pos.mpr hδ; linarith
        nlinarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hl0, div_le_iff₀ Real.pi_pos] at h2
      nlinarith
    have hexp : e ≤ 1 / (2 * N * (1 + 1 / δ)) := by
      rw [he', one_div, ← Real.exp_log harg, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc 2 * N * e ≤ 2 * N * (1 / (2 * N * (1 + 1 / δ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = δ / (1 + δ) := by field_simp; ring
  have hε1 : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set ε := 2 * N * e
  have hεT : ε * (1 + δ) ≤ δ := by rwa [le_div_iff₀ (by linarith)] at hε
  nlinarith

/-! ### The `λ_n(L)` part ([MR04, Lemma 3.3]) -/

lemma sum_sq_sub_smul (x u : Fin N → ℝ) (hu : ∑ j, u j ^ 2 = 1) (a : ℝ) :
    ∑ j, (x j - a * u j) ^ 2 = ∑ j, x j ^ 2 - 2 * a * ∑ j, x j * u j + a ^ 2 := by
  have : ∀ j, (x j - a * u j) ^ 2 = x j ^ 2 - 2 * a * (x j * u j) + a ^ 2 * u j ^ 2 :=
    fun j => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu,
    mul_one]

/-- If `a·⟨x, u⟩ ≥ a²` for a unit vector `u`, then `ρ_s(x) ≤ e^{−πa²/s²}·ρ_s(x − a·u)`. -/
lemma rho_le_shiftDir {s : ℝ} (x u : Fin N → ℝ) (hu : ∑ j, u j ^ 2 = 1) {a : ℝ}
    (ha : a ^ 2 ≤ a * ∑ j, x j * u j) :
    rho s x ≤ Real.exp (-π * a ^ 2 / s ^ 2) * rho s (fun j => x j - a * u j) := by
  rw [rho, rho, ← Real.exp_add, Real.exp_le_exp, sum_sq_sub_smul x u hu]
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs]
  have : 0 < s ^ 2 := by positivity
  rw [← add_div, div_le_div_iff_of_pos_right this]
  nlinarith [Real.pi_pos]

open Classical in
/-- **Lemma** (Banaszczyk's tail bound in a direction `u`, `‖u‖ = 1`, for `q`-ary lattices):
`ρ_s({w ∈ L_K : |⟨w, u⟩| ≥ r}) ≤ 2e^{−πr²/s²}·ρ_s(L_K)`. -/
theorem tail_dir_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (K : AddSubgroup (Fin N → ZMod q))
    (u : Fin N → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    ∑' w, (if modq w ∈ K ∧ r ≤ |∑ j, (w j : ℝ) * u j| then gw s 0 w else 0)
      ≤ 2 * Real.exp (-π * r ^ 2 / s ^ 2) * ∑' w, (if modq w ∈ K then gw s 0 w else 0) := by
  set E := Real.exp (-π * r ^ 2 / s ^ 2)
  let vp : Fin N → ℝ := fun j => r * u j
  let vm : Fin N → ℝ := fun j => -r * u j
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ w : Fin N → ℤ,
      (if modq w ∈ K ∧ r ≤ |∑ j, (w j : ℝ) * u j| then gw s 0 w else 0)
      ≤ E * (if modq w ∈ K then gw s vp w else 0) + E * (if modq w ∈ K then gw s vm w else 0) := by
    intro w
    by_cases h : modq w ∈ K ∧ r ≤ |∑ j, (w j : ℝ) * u j|
    · simp only [h, and_self, ↓reduceIte, gw_zero]
      have hpos1 := mul_nonneg hE (gw_pos s vp w).le
      have hpos2 := mul_nonneg hE (gw_pos s vm w).le
      rcases le_abs'.mp h.2 with hneg | hpos
      · have := rho_le_shiftDir (s := s) (fun j => (w j : ℝ)) u hu (a := -r) (by nlinarith)
        rw [neg_sq] at this
        have : rho s (fun j => (w j : ℝ)) ≤ E * gw s vm w := this
        linarith
      · have := rho_le_shiftDir (s := s) (fun j => (w j : ℝ)) u hu (a := r) (by nlinarith)
        have : rho s (fun j => (w j : ℝ)) ≤ E * gw s vp w := this
        linarith
    · simp only [h, ↓reduceIte]
      split_ifs <;> nlinarith [gw_pos s vp w, gw_pos s vm w]
  have hs1 := summable_lat hs (fun w => modq w ∈ K ∧ r ≤ |∑ j, (w j : ℝ) * u j|) 0
  have hsp := (summable_lat hs (fun w => modq w ∈ K) vp).mul_left E
  have hsm := (summable_lat hs (fun w => modq w ∈ K) vm).mul_left E
  calc _ ≤ ∑' w, (E * (if modq w ∈ K then gw s vp w else 0)
            + E * (if modq w ∈ K then gw s vm w else 0)) :=
        Summable.tsum_le_tsum hpt hs1 (hsp.add hsm)
    _ = E * ∑' w, (if modq w ∈ K then gw s vp w else 0)
          + E * ∑' w, (if modq w ∈ K then gw s vm w else 0) := by
        rw [hsp.tsum_add hsm, tsum_mul_left, tsum_mul_left]
    _ ≤ E * ∑' w, (if modq w ∈ K then gw s 0 w else 0)
          + E * ∑' w, (if modq w ∈ K then gw s 0 w else 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (tsum_lat_shift_le hs K vp) hE)
          (mul_le_mul_of_nonneg_left (tsum_lat_shift_le hs K vm) hE)
    _ = _ := by ring

/-- The choice `log(2N(1 + 1/δ)) ≤ πX` makes `2N·e^{−πX} ≤ δ/(1 + δ)`. -/
lemma two_N_exp_le {δ X : ℝ} (hδ : 0 < δ) (hX : Real.log (2 * N * (1 + 1 / δ)) ≤ π * X) :
    2 * N * Real.exp (-(π * X)) ≤ δ / (1 + δ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]; positivity
  have harg : 0 < 2 * (N : ℝ) * (1 + 1 / δ) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hexp : Real.exp (-(π * X)) ≤ 1 / (2 * N * (1 + 1 / δ)) := by
    rw [one_div, ← Real.exp_log harg, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 2 * N * Real.exp (-(π * X)) ≤ 2 * N * (1 / (2 * N * (1 + 1 / δ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ / (1 + δ) := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp; ring

/-- `T ≤ ε(1 + T)` with `ε ≤ δ/(1 + δ)` gives `T ≤ δ`. -/
lemma le_of_le_eps_mul {T ε δ : ℝ} (hδ : 0 < δ) (hT : T ≤ ε * (1 + T))
    (hε : ε ≤ δ / (1 + δ)) : T ≤ δ := by
  have hε1 : ε * (1 + δ) ≤ δ := by rwa [le_div_iff₀ (by linarith)] at hε
  have : ε < 1 := by
    have : δ / (1 + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  nlinarith

open Classical in
/-- **Lemma** ([SS11, Lemma 2.1], `λ_n(L)` part = [MR04, Lemma 3.3], for `q`-ary lattices).
Let `v_1, …, v_N ∈ L_H` be linearly independent with `‖v_i‖ ≤ λ`. If
`σ ≥ √(ln(2N(1 + 1/δ))/π)·λ` then `σ ≥ η_δ(L_H)`, i.e. `ρ_{1/σ}(L̂_H \ 0) ≤ δ`. -/
theorem lemma2_1_primal {σ δ lam : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hlam : 0 < lam)
    (H : AddSubgroup (Fin N → ZMod q)) (v : Fin N → Fin N → ℤ) (hv : ∀ i, modq (v i) ∈ H)
    (hli : LinearIndependent ℝ (fun i j => (v i j : ℝ)))
    (hlen : ∀ i, Real.sqrt (∑ j, (v i j : ℝ) ^ 2) ≤ lam)
    (hσlam : Real.sqrt (Real.log (2 * N * (1 + 1 / δ)) / π) * lam ≤ σ) :
    dualTail σ H ≤ δ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set S := (q : ℝ) / σ with hS
  have hSpos : 0 < S := div_pos hq hσ
  set R := (q : ℝ) / lam with hR
  have hR0 : 0 ≤ R := by positivity
  -- the vectors are nonzero; unit vectors `u_i = v_i/‖v_i‖`
  have hnorm : ∀ i, 0 < Real.sqrt (∑ j, (v i j : ℝ) ^ 2) := by
    intro i
    apply Real.sqrt_pos.mpr
    by_contra h0
    have hz : (fun j => (v i j : ℝ)) = 0 := by
      funext j
      have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((v i j : ℝ))) |>.mp
        (le_antisymm (not_lt.mp h0) (Finset.sum_nonneg fun j _ => sq_nonneg _)) j
        (Finset.mem_univ j)
      simpa using this
    exact hli.ne_zero i hz
  let nv : Fin N → ℝ := fun i => Real.sqrt (∑ j, (v i j : ℝ) ^ 2)
  let u : Fin N → Fin N → ℝ := fun i j => (v i j : ℝ) / nv i
  have hu : ∀ i, ∑ j, u i j ^ 2 = 1 := by
    intro i
    simp only [u, div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact div_self (by have := hnorm i; rw [Real.sqrt_pos] at this; exact this.ne')
  -- every nonzero `w ∈ L_{H^⊥}` has `|⟨w, u_i⟩| ≥ q/λ` for some `i`
  have hmin : ∀ w : Fin N → ℤ, modq w ∈ perp H → w ≠ 0 →
      ∃ i, R ≤ |∑ j, (w j : ℝ) * u i j| := by
    intro w hw hw0
    have hex : ∃ i, ∑ j, w j * v i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw0
      have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
      let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ j, (w j : ℝ) * x j
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hφ : φ = 0 := LinearMap.ext_on_range hspan fun i => by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        exact_mod_cast hall i
      funext k
      have := LinearMap.congr_fun hφ (Pi.single k 1)
      simpa [φ, Pi.single_apply] using this
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hdvd : (q : ℤ) ∣ ∑ j, w j * v i j := by
      have h := hw (modq (v i)) (hv i)
      have : ((∑ j, w j * v i j : ℤ) : ZMod q) = 0 := by
        rw [← h]; simp [dot, modq, mul_comm]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    have habs : (q : ℝ) ≤ |∑ j, (w j : ℝ) * v i j| := by
      have := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs _ _).mpr hdvd)
      have : ((q : ℤ) : ℝ) ≤ ((|∑ j, w j * v i j| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    have hsum : ∑ j, (w j : ℝ) * u i j = (∑ j, (w j : ℝ) * v i j) / nv i := by
      simp only [u, Finset.sum_div, mul_div_assoc]
    rw [hsum, abs_div, abs_of_pos (hnorm i), hR, div_le_div_iff₀ hlam (hnorm i)]
    calc (q : ℝ) * nv i ≤ q * lam := mul_le_mul_of_nonneg_left (hlen i) hq.le
      _ ≤ |∑ j, (w j : ℝ) * v i j| * lam := mul_le_mul_of_nonneg_right habs hlam.le
  -- union bound over the directions
  set T := dualTail σ H
  set e := Real.exp (-π * R ^ 2 / S ^ 2) with he
  have hpt : ∀ w : Fin N → ℤ,
      (if modq w ∈ perp H ∧ w ≠ 0 then rho (q / σ) (fun i => (w i : ℝ)) else 0)
        ≤ ∑ i, (if modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j| then gw S 0 w else 0) := by
    intro w
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j|
        then gw S 0 w else 0) := fun i _ => by split_ifs <;> simp [(gw_pos S 0 w).le]
    by_cases h : modq w ∈ perp H ∧ w ≠ 0
    · obtain ⟨i, hi⟩ := hmin w h.1 h.2
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
      have hc : modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j| := ⟨h.1, hi⟩
      simp only [eq_true h, eq_true hc, ite_true, gw_zero]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg hnn
  have hsumm : ∀ i : Fin N, Summable fun w : Fin N → ℤ =>
      if modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j| then gw S 0 w else 0 := fun i =>
    summable_lat hSpos _ 0
  have hunion : T ≤ 2 * N * e * (1 + T) := by
    calc T ≤ ∑' w, ∑ i, (if modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j|
            then gw S 0 w else 0) :=
          Summable.tsum_le_tsum hpt (summable_dualTail hσ H) (summable_sum fun i _ => hsumm i)
      _ = ∑ i, ∑' w, (if modq w ∈ perp H ∧ R ≤ |∑ j, (w j : ℝ) * u i j|
            then gw S 0 w else 0) := Summable.tsum_finsetSum fun i _ => hsumm i
      _ ≤ ∑ _i : Fin N, 2 * e * (1 + T) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := tail_dir_le hSpos hR0 (perp H) (u i) (hu i)
          rw [tsum_perp_eq hσ H] at this
          exact this
      _ = 2 * N * e * (1 + T) := by simp; ring
  -- the choice of `σ`
  have hX : Real.log (2 * N * (1 + 1 / δ)) ≤ π * (σ ^ 2 / lam ^ 2) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]; positivity
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hl0 : 0 ≤ Real.log (2 * N * (1 + 1 / δ)) / π := by
      apply div_nonneg _ Real.pi_pos.le
      apply Real.log_nonneg
      have : 1 ≤ 1 + 1 / δ := by have := one_div_pos.mpr hδ; linarith
      nlinarith
    have h1 : Real.sqrt (Real.log (2 * N * (1 + 1 / δ)) / π) ≤ σ / lam := by
      rwa [le_div_iff₀ hlam]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hl0, div_le_iff₀ Real.pi_pos, div_pow] at h2
    linarith
  have he' : e = Real.exp (-(π * (σ ^ 2 / lam ^ 2))) := by
    rw [he]; congr 1; rw [hR, hS]; field_simp
  exact le_of_le_eps_mul hδ hunion (by rw [he']; exact two_N_exp_le hδ hX)

end FheSchemes.Gaussian
