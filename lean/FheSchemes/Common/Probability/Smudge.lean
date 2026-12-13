/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.TvIid
import FheSchemes.Common.Probability.Amplify

/-!
# Smudging by uniform integer intervals

* `tv_map_le_prob_ne` (coupling): `Δ(f(x), g(x)) ⩽ Pr[f(x) ≠ g(x)]`.
* `tv_shift_le`: shifting `U([a, a+n))` by `z` moves it by at most `|z|/n` — the step "the
  statistical distance between `b'` and `b' − ⌊Π''^{−1}·u'⌉` is at most …" of [CLT13, App. B.3].
* `piDist`, `tv_piDist_le`: independent coordinates, `Δ(⊗P_j, ⊗Q_j) ⩽ Σ_j Δ(P_j, Q_j)`.
* `tv_shift_vec`: a vector of independent uniform intervals shifted by `z` moves by at most
  `Σ_j |z_j|/n`.
* `tsum_map_mul`, `tsum_mul_le_add_tv`: averages of `[0,1]`-valued functions under close
  distributions.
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

lemma iid_eq_piDist (P : PMF α) : ∀ n : ℕ, iid P n = piDist fun _ : Fin n => P
  | 0 => rfl
  | n + 1 => by simp only [iid, piDist, iid_eq_piDist P n]

/-- Coordinatewise images of independent samples. -/
theorem piDist_map (P : PMF α) (f : α → β) : ∀ n : ℕ,
    (piDist fun _ : Fin n => P).map (fun x i => f (x i)) = piDist fun _ : Fin n => P.map f
  | 0 => by
    simp only [piDist, PMF.pure_map]
    congr 1; funext i; exact i.elim0
  | n + 1 => by
    simp only [piDist]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    simp only [Function.comp_apply, PMF.map_bind, PMF.pure_map]
    rw [← piDist_map P f n, PMF.bind_map]
    congr 1; funext xs
    simp only [Function.comp_apply]
    congr 1; funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp


/-- Coordinatewise images of independent samples by index-dependent maps. -/
theorem piDist_map_dep (P : PMF α) : ∀ {n : ℕ} (f : Fin n → α → β),
    (piDist fun _ : Fin n => P).map (fun x i => f i (x i)) = piDist fun i => P.map (f i)
  | 0, f => by
    simp only [piDist, PMF.pure_map]
    congr 1; funext i; exact i.elim0
  | n + 1, f => by
    simp only [piDist]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    simp only [Function.comp_apply, PMF.map_bind, PMF.pure_map]
    rw [← piDist_map_dep P (fun i => f i.succ), PMF.bind_map]
    congr 1; funext xs
    simp only [Function.comp_apply]
    congr 1; funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- A vector of independent uniform intervals `[−c, n − c)` shifted by `z`:
`Δ ⩽ Σ_j |z_j|/n`. -/
theorem tv_shift_vec {ℓ : ℕ} (n : ℕ) [NeZero n] (c : ℤ) (z : Fin ℓ → ℤ) (F : (Fin ℓ → ℤ) → β) :
    tv ((uniform (Fin ℓ → Fin n)).map fun r => F fun j => ((r j : ℕ) : ℤ) - c + z j)
      ((uniform (Fin ℓ → Fin n)).map fun r => F fun j => ((r j : ℕ) : ℤ) - c) ≤
      ∑ j, ((z j).natAbs : ENNReal) / n := by
  rw [show (fun r : Fin ℓ → Fin n => F fun j => ((r j : ℕ) : ℤ) - c + z j) =
      F ∘ fun r j => (fun j (i : Fin n) => ((i : ℕ) : ℤ) - c + z j) j (r j) from rfl,
    show (fun r : Fin ℓ → Fin n => F fun j => ((r j : ℕ) : ℤ) - c) =
      F ∘ fun r j => (fun _ (i : Fin n) => ((i : ℕ) : ℤ) - c) j (r j) from rfl,
    ← PMF.map_comp, ← PMF.map_comp,
    uniform_map_pi (fun j (i : Fin n) => ((i : ℕ) : ℤ) - c + z j),
    uniform_map_pi (fun _ (i : Fin n) => ((i : ℕ) : ℤ) - c)]
  refine (tv_map _ _ F).trans ((tv_piDist_le _ _).trans (sum_le_sum fun j _ => ?_))
  have h := tv_shift_le n (-c) (z j)
  convert h using 3 <;> funext i <;> ring

/-- `E_{P.map f}[φ] = E_P[φ ∘ f]`. -/
lemma tsum_map_mul (P : PMF α) (f : α → β) (φ : β → ENNReal) :
    ∑' y, (P.map f) y * φ y = ∑' x, P x * φ (f x) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy; simp [hy]

/-- For `0 ⩽ φ ⩽ 1`: `E_P[φ] ⩽ E_Q[φ] + Δ(P, Q)`. -/
lemma tsum_mul_le_add_tv (P Q : PMF α) (φ : α → ENNReal) (hφ : ∀ x, φ x ≤ 1) :
    ∑' x, P x * φ x ≤ ∑' x, Q x * φ x + tv P Q := by
  unfold tv
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc P x * φ x ≤ (Q x + (P x - Q x)) * φ x := by gcongr; exact le_add_tsub
    _ = Q x * φ x + (P x - Q x) * φ x := add_mul _ _ _
    _ ≤ Q x * φ x + (P x - Q x) * 1 := by gcongr; exact hφ x
    _ = _ := by rw [mul_one]

/-- The mass of an independent vector is the product of the masses. -/
theorem piDist_apply : ∀ {n : ℕ} (P : Fin n → PMF α) (x : Fin n → α),
    piDist P x = ∏ i, P i (x i)
  | 0, P, x => by
    simp only [piDist, PMF.pure_apply, univ_eq_empty, prod_empty]
    rw [if_pos (funext fun i => i.elim0)]
  | n + 1, P, x => by
    classical
    simp only [piDist, PMF.bind_apply, PMF.pure_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (x 0)]
    · congr 1
      rw [tsum_eq_single (Fin.tail x)]
      · rw [if_pos (Fin.cons_self_tail x).symm, mul_one, piDist_apply]; rfl
      · intro xs hxs
        rw [if_neg, mul_zero]
        intro h; apply hxs; rw [h]; rfl
    · intro a ha
      rw [ENNReal.tsum_eq_zero.2, mul_zero]
      intro xs
      rw [if_neg, mul_zero]
      intro h; apply ha; rw [h]; rfl

/-- Independent blocks: `⊗(P ++ Q) = ⊗P ⊗ ⊗Q`. -/
theorem piDist_append {m n : ℕ} (P : Fin m → PMF α) (Q : Fin n → PMF α) :
    piDist (Fin.append P Q) = (piDist P).bind fun x => (piDist Q).map (Fin.append x) := by
  classical
  ext v
  rw [piDist_apply, PMF.bind_apply, tsum_eq_single (fun i => v (Fin.castAdd n i)),
    PMF.map_apply, tsum_eq_single (fun j => v (Fin.natAdd m j)), if_pos, piDist_apply,
    piDist_apply, Fin.prod_univ_add]
  · simp [Fin.append_left, Fin.append_right]
  · funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  · intro y hy
    rw [if_neg]
    intro h; apply hy; funext j; rw [h]; simp
  · intro x hx
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro y; rw [if_neg]
    intro h; apply hx; funext i; rw [h]; simp

/-- `piDist_append` for blocks given by a family `P`. -/
theorem piDist_comp_append {γ : Type*} {m n : ℕ} (P : γ → PMF α) (a : Fin m → γ) (b : Fin n → γ) :
    (piDist fun k => P (Fin.append a b k)) =
      (piDist fun i => P (a i)).bind fun x => (piDist fun j => P (b j)).map (Fin.append x) := by
  rw [show (fun k => P (Fin.append a b k)) = Fin.append (fun i => P (a i)) (fun j => P (b j)) by
    funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp]
  exact piDist_append _ _

/-- Averaging a per-point bound that holds outside an event. -/
theorem tv_bind_good {X β : Type*} (P : PMF X) (F G : X → PMF β) (good : X → Prop)
    [DecidablePred good] (ε : ENNReal) (h : ∀ x ∈ P.support, good x → tv (F x) (G x) ≤ ε) :
    tv (P.bind F) (P.bind G) ≤ ε + ∑' x, if good x then 0 else P x := by
  refine (tv_bind_right_le P F G).trans ?_
  calc ∑' x, P x * tv (F x) (G x) ≤ ∑' x, (P x * ε + if good x then 0 else P x) :=
        ENNReal.tsum_le_tsum fun x => by
          by_cases hx : x ∈ P.support
          · by_cases hg : good x
            · rw [if_pos hg, add_zero]; gcongr; exact h x hx hg
            · rw [if_neg hg]
              refine le_add_left ?_
              calc P x * tv (F x) (G x) ≤ P x * 1 := by gcongr; exact tv_le_one _ _
                _ = P x := mul_one _
          · rw [(PMF.apply_eq_zero_iff P x).2 hx]; simp
    _ = ε + ∑' x, if good x then 0 else P x := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A pointwise bound `P ≤ Q` on an event gives `Δ(P, Q) ⩽ P(¬event)`. -/
theorem tv_le_of_le_on {X : Type*} (P Q : PMF X) (good : X → Prop) [DecidablePred good]
    (h : ∀ x, good x → P x ≤ Q x) : tv P Q ≤ ∑' x, if good x then 0 else P x := by
  unfold tv
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hg : good x
  · rw [if_pos hg, tsub_eq_zero_of_le (h x hg)]
  · rw [if_neg hg]; exact tsub_le_self

/-- Independent samples of a two-stage experiment. -/
theorem piDist_bind {X : Type*} : ∀ {n : ℕ} (P : Fin n → PMF α) (F : Fin n → α → PMF X),
    piDist (fun k => (P k).bind (F k)) =
      (piDist P).bind fun a => piDist fun k => F k (a k)
  | 0, P, F => by simp [piDist]
  | n + 1, P, F => by
    simp only [piDist]
    rw [piDist_bind (fun j => P j.succ) (fun j => F j.succ)]
    simp only [PMF.bind_bind, PMF.pure_bind, Fin.cons_zero, Fin.cons_succ]
    congr 1; funext a0
    rw [PMF.bind_comm]

/-- `|Pr_P[1] − Pr_Q[1]| ⩽ Δ(P, Q)`. -/
lemma abs_probTrue_sub_le (P Q : PMF Bool) : |probTrue P - probTrue Q| ≤ (tv P Q).toReal := by
  have h1 := probTrue_bind_le_add_tv P Q PMF.pure
  have h2 := probTrue_bind_le_add_tv Q P PMF.pure
  simp only [PMF.bind_pure] at h1 h2
  rw [tv_comm] at h2
  rw [abs_le]; constructor <;> linarith

/-- `tv(P, Q) ⩽ ε` gives `|Pr_P[1] − Pr_Q[1]| ⩽ ε`. -/
lemma abs_probTrue_le_of_tv {P Q : PMF Bool} {ε : ENNReal} (hε : ε ≠ ⊤) (h : tv P Q ≤ ε) :
    |probTrue P - probTrue Q| ≤ ε.toReal :=
  (abs_probTrue_sub_le P Q).trans (ENNReal.toReal_mono hε h)

/-- The mass outside an event as an outer measure. -/
lemma tsum_ite_eq_toOuterMeasure {X : Type*} (P : PMF X) (good : X → Prop) [DecidablePred good] :
    (∑' x, if good x then 0 else P x) = P.toOuterMeasure {x | ¬good x} := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases h : good x <;> simp [h, Set.indicator]

/-- An event of probability `⩽ ε` under every kernel has probability `⩽ ε` after the bind. -/
lemma toOuterMeasure_bind_le {X Y : Type*} (P : PMF X) (K : X → PMF Y) (S : Set Y) {ε : ENNReal}
    (h : ∀ x ∈ P.support, (K x).toOuterMeasure S ≤ ε) : (P.bind K).toOuterMeasure S ≤ ε := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' x, P x * (K x).toOuterMeasure S ≤ ∑' x, P x * ε := ENNReal.tsum_le_tsum fun x => by
        by_cases hx : x ∈ P.support
        · gcongr; exact h x hx
        · rw [(PMF.apply_eq_zero_iff P x).2 hx]; simp
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end FheSchemes
