/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.FiniteCoins
import FheSchemes.Common.Probability.Event

/-!
# Statistical distance under restarts and under independent repetition

Generic facts used by the random-oracle proof of [CNT12, Theorem 1]:

* `condOr P s`: a restart loop ("sample from `P`, restart unless the sample lies in `s`"),
  i.e. `P` conditioned on `s` (and `P` itself if `s` has probability zero);
* `toOuterMeasure_le_add_tv`: `P(s) ≤ Q(s) + d(P, Q)`;
* `tv_filter_le`, `tv_condOr_le`: conditioning on `s` multiplies the distance by at most
  `2 / P(s)`;
* `tv_iid_le`: `d(Pⁿ, Qⁿ) ≤ n·d(P, Q)` (hybrid argument);
* `iid_map_perm`: permuting the indices of independent samples does not change their law;
* `iid_bind_map`: `n` independent samples of `f(x, d)` (`x ← P`, `d ← D`) are the `n` samples
  of `P` and the `n` samples of `D` combined coordinate-wise;
* `condOr_bind`: conditioning on an event of the first stage of a two-stage sample that the
  second stage records.
-/

namespace FheSchemes

open PMF
open scoped Classical

variable {α β γ : Type*}

/-- **Definition** (restart loop): `P` conditioned on `s` (`P.filter`), and `P` itself when no
sample of `P` lies in `s`. -/
noncomputable def condOr (P : PMF α) (s : Set α) : PMF α :=
  if h : ∃ a ∈ s, a ∈ P.support then P.filter s h else P

lemma exists_of_toOuterMeasure_ne_zero {P : PMF α} {s : Set α} (h : P.toOuterMeasure s ≠ 0) :
    ∃ a ∈ s, a ∈ P.support := by
  by_contra hn
  push Not at hn
  exact h ((toOuterMeasure_apply_eq_zero_iff P s).mpr
    (Set.disjoint_left.mpr fun a ha hs => hn a hs ha))

lemma toOuterMeasure_eq_zero_of_not_exists {P : PMF α} {s : Set α}
    (h : ¬ ∃ a ∈ s, a ∈ P.support) : P.toOuterMeasure s = 0 :=
  (toOuterMeasure_apply_eq_zero_iff P s).mpr
    (Set.disjoint_left.mpr fun a ha hs => h ⟨a, hs, ha⟩)

/-- **Lemma.** `P(s) ≤ Q(s) + d(P, Q)`. -/
theorem toOuterMeasure_le_add_tv (P Q : PMF α) (s : Set α) :
    P.toOuterMeasure s ≤ Q.toOuterMeasure s + tv P Q := by
  rw [toOuterMeasure_apply, toOuterMeasure_apply, tv, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]; exact le_add_tsub
  · simp [Set.indicator_of_notMem hx]

/-- **Lemma** (conditioning): `d(P|s, Q|s) ≤ 2·d(P, Q)/P(s)`. -/
theorem tv_filter_le (P Q : PMF α) (s : Set α) (hP : ∃ a ∈ s, a ∈ P.support)
    (hQ : ∃ a ∈ s, a ∈ Q.support) :
    tv (P.filter s hP) (Q.filter s hQ) ≤ 2 * tv P Q / P.toOuterMeasure s := by
  set a := P.toOuterMeasure s with ha
  set b := Q.toOuterMeasure s with hb
  have ha0 : a ≠ 0 := by
    obtain ⟨x, hxs, hx⟩ := hP
    rw [ha, Ne, toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]; exact ⟨x, hx, hxs⟩
  have hb1 : b ≠ ⊤ := toOuterMeasure_ne_top Q s
  have hpt : ∀ x, (P.filter s hP) x - (Q.filter s hQ) x ≤
      (P x - Q x) * a⁻¹ + s.indicator Q x * (a⁻¹ - b⁻¹) := by
    intro x
    rw [filter_apply, filter_apply, ← toOuterMeasure_apply, ← toOuterMeasure_apply, ← ha, ← hb]
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      rw [tsub_le_iff_right]
      calc P x * a⁻¹ ≤ ((P x - Q x) + Q x) * a⁻¹ := by gcongr; exact le_tsub_add
        _ = (P x - Q x) * a⁻¹ + Q x * a⁻¹ := add_mul _ _ _
        _ ≤ (P x - Q x) * a⁻¹ + Q x * ((a⁻¹ - b⁻¹) + b⁻¹) := by gcongr; exact le_tsub_add
        _ = _ := by ring
    · simp [Set.indicator_of_notMem hx]
  have hsum : tv (P.filter s hP) (Q.filter s hQ) ≤ tv P Q * a⁻¹ + b * (a⁻¹ - b⁻¹) := by
    calc tv (P.filter s hP) (Q.filter s hQ)
        ≤ ∑' x, ((P x - Q x) * a⁻¹ + s.indicator Q x * (a⁻¹ - b⁻¹)) :=
          tsum_le_tsum hpt
      _ = tv P Q * a⁻¹ + b * (a⁻¹ - b⁻¹) := by
          rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hb,
            toOuterMeasure_apply]; rfl
  have hba : b - a ≤ tv P Q := by
    rw [tsub_le_iff_left, tv_comm]; exact toOuterMeasure_le_add_tv Q P s
  have hsec : b * (a⁻¹ - b⁻¹) ≤ tv P Q * a⁻¹ := by
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul]; exact bot_le
    rw [ENNReal.mul_sub (fun _ _ => hb1), ENNReal.mul_inv_cancel hb0 hb1, tsub_le_iff_right]
    calc b * a⁻¹ ≤ ((b - a) + a) * a⁻¹ := by gcongr; exact le_tsub_add
      _ = (b - a) * a⁻¹ + 1 := by
          rw [add_mul, ENNReal.mul_inv_cancel ha0 (toOuterMeasure_ne_top P s)]
      _ ≤ tv P Q * a⁻¹ + 1 := by gcongr
  calc tv (P.filter s hP) (Q.filter s hQ) ≤ tv P Q * a⁻¹ + tv P Q * a⁻¹ :=
        hsum.trans (add_le_add le_rfl hsec)
    _ = 2 * tv P Q / a := by rw [div_eq_mul_inv, two_mul, add_mul]

/-- **Lemma** (restart loops): `d(P|s, Q|s) ≤ 2·d(P, Q)/P(s)` for `condOr`, provided
`P(s) ≠ 0`. -/
theorem tv_condOr_le (P Q : PMF α) (s : Set α) (ha : P.toOuterMeasure s ≠ 0) :
    tv (condOr P s) (condOr Q s) ≤ 2 * tv P Q / P.toOuterMeasure s := by
  have hP := exists_of_toOuterMeasure_ne_zero ha
  by_cases hQ : ∃ a ∈ s, a ∈ Q.support
  · unfold condOr; rw [dif_pos hP, dif_pos hQ]; exact tv_filter_le P Q s hP hQ
  · refine (tv_le_one _ _).trans ?_
    have hb := toOuterMeasure_eq_zero_of_not_exists hQ
    have hle : P.toOuterMeasure s ≤ tv P Q := by
      simpa [hb] using toOuterMeasure_le_add_tv P Q s
    rw [ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inl (toOuterMeasure_ne_top P s)), one_mul]
    exact hle.trans (by rw [two_mul]; exact le_add_self)

/-- **Lemma** (hybrid argument): `d(Pⁿ, Qⁿ) ≤ n·d(P, Q)`. -/
theorem tv_iid_le (P Q : PMF α) : ∀ n : ℕ, tv (iid P n) (iid Q n) ≤ n * tv P Q
  | 0 => by simp [iid, tv_self]
  | n + 1 => by
    have eP : iid P (n + 1) = P.bind fun x => (iid P n).bind fun xs => PMF.pure (Fin.cons x xs) :=
      rfl
    have eQ : iid Q (n + 1) = Q.bind fun x => (iid Q n).bind fun xs => PMF.pure (Fin.cons x xs) :=
      rfl
    set F : α → PMF (Fin (n + 1) → α) := fun x => (iid P n).bind fun xs => PMF.pure (Fin.cons x xs)
    set F' : α → PMF (Fin (n + 1) → α) := fun x =>
      (iid Q n).bind fun xs => PMF.pure (Fin.cons x xs)
    have h1 : tv (P.bind F) (Q.bind F) ≤ tv P Q := tv_bind_left _ _ _
    have h2 : tv (Q.bind F) (Q.bind F') ≤ n * tv P Q :=
      tv_bind_right Q _ _ fun x _ => (tv_bind_left _ _ _).trans (tv_iid_le P Q n)
    rw [eP, eQ]
    calc tv (P.bind F) (Q.bind F') ≤ tv (P.bind F) (Q.bind F) + tv (Q.bind F) (Q.bind F') :=
          tv_triangle _ _ _
      _ ≤ tv P Q + n * tv P Q := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ENNReal) * tv P Q := by push_cast; ring

/-- **Lemma.** Permuting the indices of independent samples does not change their law. -/
theorem iid_map_perm (D : PMF α) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (iid D n).map (fun c => c ∘ σ) = iid D n := by
  ext y
  rw [map_apply, tsum_eq_single (y ∘ σ.symm)]
  · rw [if_pos (by funext i; simp), iid_apply, iid_apply]
    exact Equiv.prod_comp σ.symm fun i => D (y i)
  · intro x hx
    rw [if_neg]
    rintro rfl
    exact hx (by funext i; simp)

/-- `n` independent samples of `f(x, d)` with `x ← P`, `d ← D`. -/
theorem iid_bind_map (P : PMF α) (D : PMF β) (f : α → β → γ) : ∀ n : ℕ,
    iid (P.bind fun x => D.map (f x)) n =
      (iid P n).bind fun xs => (iid D n).map fun ds i => f (xs i) (ds i)
  | 0 => by
    simp only [iid, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    congr 1; funext i; exact i.elim0
  | n + 1 => by
    show (P.bind fun x => D.map (f x)).bind
        (fun y => (iid (P.bind fun x => D.map (f x)) n).bind fun ys => PMF.pure (Fin.cons y ys)) =
      (P.bind fun x => (iid P n).bind fun xs => PMF.pure (Fin.cons x xs)).bind fun xs =>
        (D.bind fun d => (iid D n).bind fun ds => PMF.pure (Fin.cons d ds)).map
          fun ds i => f (xs i) (ds i)
    rw [iid_bind_map P D f n]
    simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    congr 1; funext x
    rw [PMF.bind_comm D (iid P n)]
    congr 1; funext d; congr 1; funext xs; congr 1; funext ds; congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A sample whose image under `φ` is constant. -/
lemma map_eq_pure_of (p : PMF β) (φ : β → α) (a : α) (h : ∀ b ∈ p.support, φ b = a) :
    p.map φ = PMF.pure a := by
  ext x
  rw [map_apply, pure_apply]
  split_ifs with hx
  · subst hx
    rw [← p.tsum_coe]
    refine tsum_congr fun b => ?_
    split_ifs with hb
    · rfl
    · by_cases hb' : b ∈ p.support
      · exact absurd (h b hb').symm hb
      · exact ((p.apply_eq_zero_iff b).mpr hb').symm
  · refine ENNReal.tsum_eq_zero.mpr fun b => ?_
    split_ifs with hb
    · by_cases hb' : b ∈ p.support
      · exact absurd (hb.trans (h b hb')) hx
      · exact (p.apply_eq_zero_iff b).mpr hb'
    · rfl

/-- **Lemma** (conditioning on the first stage): if every sample of `K a` records `a`
(`φ b = a`), then restarting `x ← P; b ← K x` unless `φ b ∈ G` is restarting `x ← P` unless
`x ∈ G`. -/
theorem condOr_bind (P : PMF α) (K : α → PMF β) (φ : β → α)
    (hK : ∀ a, ∀ b ∈ (K a).support, φ b = a) (G : Set α) :
    condOr (P.bind K) (φ ⁻¹' G) = (condOr P G).bind K := by
  have hiff : (∃ b ∈ φ ⁻¹' G, b ∈ (P.bind K).support) ↔ ∃ a ∈ G, a ∈ P.support := by
    constructor
    · rintro ⟨b, hbG, hb⟩
      obtain ⟨a, ha, hb⟩ := (mem_support_bind_iff _ _ _).mp hb
      exact ⟨a, by rw [← hK a b hb]; exact hbG, ha⟩
    · rintro ⟨a, haG, ha⟩
      obtain ⟨b, hb⟩ := (K a).support_nonempty
      exact ⟨b, by simp only [Set.mem_preimage, hK a b hb]; exact haG,
        (mem_support_bind_iff _ _ _).mpr ⟨a, ha, hb⟩⟩
  unfold condOr
  by_cases hP : ∃ a ∈ G, a ∈ P.support
  · rw [dif_pos (hiff.mpr hP), dif_pos hP]
    have hmap : (P.bind K).map φ = P := by
      rw [map_bind]
      conv_rhs => rw [← P.bind_pure]
      congr 1; funext a; exact map_eq_pure_of _ _ _ (hK a)
    have hnorm : ∑' b, (φ ⁻¹' G).indicator (P.bind K) b = ∑' a, G.indicator P a := by
      rw [← toOuterMeasure_apply, ← toOuterMeasure_apply, ← toOuterMeasure_map_apply, hmap]
    ext b
    rw [filter_apply, hnorm, bind_apply]
    simp only [filter_apply]
    have hc : ∀ a, G.indicator P a * (∑' a', G.indicator P a')⁻¹ * K a b =
        G.indicator P a * K a b * (∑' a', G.indicator P a')⁻¹ := fun a => by ring
    simp_rw [hc]
    rw [ENNReal.tsum_mul_right]
    congr 1
    by_cases hb : φ b ∈ G
    · rw [Set.indicator_of_mem (show b ∈ φ ⁻¹' G from hb), bind_apply]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ G
      · rw [Set.indicator_of_mem ha]
      · rw [Set.indicator_of_notMem ha]
        have : K a b = 0 := by
          by_contra hne
          exact ha (hK a b ((K a).mem_support_iff b |>.mpr hne) ▸ hb)
        rw [this]; simp
    · rw [Set.indicator_of_notMem (show b ∉ φ ⁻¹' G from hb)]
      refine (ENNReal.tsum_eq_zero.mpr fun a => ?_).symm
      by_cases ha : a ∈ G
      · have : K a b = 0 := by
          by_contra hne
          exact hb (hK a b ((K a).mem_support_iff b |>.mpr hne) ▸ ha)
        rw [this, mul_zero]
      · rw [Set.indicator_of_notMem ha, zero_mul]
  · rw [dif_neg (fun h => hP (hiff.mp h)), dif_neg hP]

end FheSchemes
