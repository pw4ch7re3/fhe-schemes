/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Algorithms
import FheSchemes.Common.Probability.LeftoverHash
import Mathlib.Data.Fintype.Powerset

/-!
# CS15 Theorem 3, statistical step ([CS15, §3.3])

In the proof of [CS15, Theorem 3] the samples `x_0, …, x_τ` are replaced by uniform integers
in `[0, X)`, still relabeled so that `x_0` is the largest and `⌊x_1/p⌉` is odd. The paper then
says that "the distribution of `(x_i)_{2 ≤ i ≤ τ}` is within exponentially small statistical
distance from `U((ℤ ∩ [0, x_0))^{τ−1})`" and applies Lemma 7 to `(x_2, …, x_τ)`.

That claim is not right as stated: the coins examined before `x_1` was found have even
`⌊x_i/p⌉`, so they are not close to uniform. We use the test form of the leftover hash lemma
([Reg05, Claim 5.3], `LeftoverHash.abs_avg_sub_le`) instead, over all `τ` coins other than
`x_0`: given `x_0 = M` and no ties, they are uniform in `[0, M)^τ`, the restart condition
and the relabeling go into the test, and the subset `S` is uniform whatever the relabeling.

* `gap d m o`: for a key `o = some pk`, the average of a `[0,1]`-valued test `d(pk, c)` over
  `c = Enc_pk(m)`, minus its average over a uniform residue `c` mod `x_0`.
* `abs_sum_gap_keyOf_le`: for fixed `x_0 = M`, summing over the other coins in `[0, M)^τ`
  gives at most `M^τ·½·√(M/2^τ)`.
* `abs_sum_gap_le`: over all coins in `[0, X)^{τ+1}`, at most
  `X^{τ+1}·(τ(τ+1)/X + ½·√(X/2^τ))`; the first term bounds the coins where the largest value
  is taken twice.
-/

namespace FheSchemes.CS15

open Finset
open scoped Classical

variable {τ : ℕ}

/-! ### The leftover hash lemma, rescaled -/

lemma lhl_sum (M l : ℕ) [NeZero M] (d : (Fin l → ZMod M) → ZMod M → ℝ)
    (h0 : ∀ g y, 0 ≤ d g y) (h1 : ∀ g y, d g y ≤ 1) :
    |∑ g, ((∑ b : Fin l → Bool, d g (LeftoverHash.subsetSum g b)) / 2 ^ l - (∑ y, d g y) / M)|
      ≤ (M : ℝ) ^ l * (√(M / 2 ^ l) / 2) := by
  have h := LeftoverHash.abs_avg_sub_le d h0 h1
  rw [ZMod.card] at h
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hMl : (0 : ℝ) < (M : ℝ) ^ l := by positivity
  have e : ∑ g, ((∑ b : Fin l → Bool, d g (LeftoverHash.subsetSum g b)) / 2 ^ l - (∑ y, d g y) / M)
      = (M : ℝ) ^ l * ((∑ g, ∑ b : Fin l → Bool, d g (LeftoverHash.subsetSum g b)) / ((M : ℝ) ^ l * 2 ^ l)
          - (∑ g, ∑ y, d g y) / ((M : ℝ) ^ l * M)) := by
    rw [sum_sub_distrib, ← sum_div, ← sum_div]; field_simp
  rw [e, abs_mul, abs_of_pos hMl]
  exact mul_le_mul_of_nonneg_left h hMl.le

/-- Subsets of `Fin l` as Boolean vectors. -/
def finsetEquivBool (l : ℕ) : Finset (Fin l) ≃ (Fin l → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := univ.filter fun i => b i = true
  left_inv S := by ext i; simp
  right_inv b := by funext i; simp

lemma sum_finset_eq_sum_bool {l : ℕ} {G : Type*} [AddCommGroup G] (g : Fin l → G)
    (F : G → ℝ) : ∑ S : Finset (Fin l), F (∑ i ∈ S, g i) = ∑ b : Fin l → Bool, F (LeftoverHash.subsetSum g b) := by
  refine Fintype.sum_equiv (finsetEquivBool l) _ _ fun S => ?_
  congr 1
  simp only [finsetEquivBool, Equiv.coe_fn_mk, LeftoverHash.subsetSum, decide_eq_true_eq]
  rw [Finset.sum_ite_mem, univ_inter]

lemma sum_finset_perm {l : ℕ} {G : Type*} [AddCommMonoid G] (σ : Equiv.Perm (Fin l)) (g : Fin l → G)
    (F : G → ℝ) : ∑ S : Finset (Fin l), F (∑ i ∈ S, g (σ i)) = ∑ S : Finset (Fin l), F (∑ i ∈ S, g i) := by
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S => ?_
  simp [Equiv.finsetCongr_apply, Finset.sum_map]

lemma sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    ∑ y, f y = ∑ y ∈ range M, f (y : ZMod M) := by
  refine Finset.sum_nbij' (fun y => y.val) (fun n => (n : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro y _; simpa using ZMod.val_lt y
  · intro _ _; exact mem_univ _
  · intro y _; simp
  · intro n hn; simp only [mem_range] at hn; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  · intro y _; simp

lemma sum_zmod_add (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (c : ZMod M) :
    ∑ y, f (y + c) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

/-! ### All coins -/

/-- `(x + 1)^{n+1} ≥ x^{n+1} + (n+1)·x^n`. -/
lemma pow_succ_ge (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ (n + 1) + (n + 1) * x ^ n ≤ (x + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ x ^ n := pow_nonneg hx n
    calc x ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * x ^ (n + 1)
        ≤ (x + 1) * (x ^ (n + 1) + (n + 1) * x ^ n) := by
          push_cast; rw [pow_succ x (n + 1), pow_succ x n]; nlinarith
      _ ≤ (x + 1) * (x + 1) ^ (n + 1) := by gcongr
      _ = (x + 1) ^ (n + 1 + 1) := by ring

/-- `(n+1)·Σ_{v<X} v^n ≤ X^{n+1}`. -/
lemma sum_pow_le (X n : ℕ) : (n + 1 : ℝ) * ∑ v ∈ range X, (v : ℝ) ^ n ≤ (X : ℝ) ^ (n + 1) := by
  rw [mul_sum]
  have : ∀ v ∈ range X, (n + 1 : ℝ) * (v : ℝ) ^ n ≤ ((v + 1 : ℕ) : ℝ) ^ (n + 1) - (v : ℝ) ^ (n + 1) := by
    intro v _; have := pow_succ_ge (v : ℝ) (Nat.cast_nonneg v) n; push_cast; linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_range_sub (fun v => ((v : ℕ) : ℝ) ^ (n + 1))]; simp

/-- The coins as integers. -/
def coinsZ {X : ℕ} (us : Fin (τ + 1) → Fin X) : Fin (τ + 1) → ℤ := fun i => ((us i : ℕ) : ℤ)

/-- Coin `a` is strictly larger than all others. -/
def UniqTop {X : ℕ} (a : Fin (τ + 1)) (us : Fin (τ + 1) → Fin X) : Prop := ∀ j, j ≠ a → us j < us a

lemma topIdx_eq {X : ℕ} {a : Fin (τ + 1)} {us : Fin (τ + 1) → Fin X} (h : UniqTop a us) :
    topIdx (coinsZ us) = a := by
  by_contra hne
  have h1 := h _ hne
  have h2 := le_topIdx (coinsZ us) a
  simp only [coinsZ] at h2
  have : (us a : ℕ) ≤ (us (topIdx (coinsZ us)) : ℕ) := by exact_mod_cast h2
  exact absurd h1 (not_lt.mpr (Fin.le_iff_val_le_val.mpr this))

lemma uniqTop_unique {X : ℕ} {a b : Fin (τ + 1)} {us : Fin (τ + 1) → Fin X}
    (ha : UniqTop a us) (hb : UniqTop b us) : a = b := by
  by_contra hne
  exact lt_asymm (ha b (Ne.symm hne)) (hb a hne)

lemma sum_split_top {X : ℕ} (F : (Fin (τ + 1) → Fin X) → ℝ) :
    ∑ us, F us = ∑ us, (if ∃ a, UniqTop a us then 0 else F us)
      + ∑ a, ∑ us, (if UniqTop a us then F us else 0) := by
  classical
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun us _ => ?_
  by_cases h : ∃ a, UniqTop a us
  · obtain ⟨a, ha⟩ := h
    rw [ite_eq_left ⟨a, ha⟩, zero_add, sum_eq_single a, ite_eq_left ha]
    · intro b _ hb; rw [ite_eq_right]; exact fun hb' => hb (uniqTop_unique hb' ha)
    · simp
  · rw [ite_eq_right h, sum_eq_zero, add_zero]
    intro a _; rw [ite_eq_right]; exact fun ha => h ⟨a, ha⟩

lemma card_tie_le (X : ℕ) :
    ((univ.filter fun us : Fin (τ + 1) → Fin X => ¬ ∃ a, UniqTop a us).card : ℝ)
      ≤ (τ + 1) * τ * (X : ℝ) ^ τ := by
  classical
  have hsub : (univ.filter fun us : Fin (τ + 1) → Fin X => ¬ ∃ a, UniqTop a us)
      ⊆ univ.biUnion fun i : Fin (τ + 1) => univ.biUnion fun k : Fin τ =>
          univ.filter fun us : Fin (τ + 1) → Fin X => us (i.succAbove k) = us i := by
    intro us hus
    simp only [mem_filter, mem_univ, true_and, not_exists] at hus
    obtain ⟨j, hj, hle⟩ : ∃ j, j ≠ topIdx (coinsZ us) ∧ ¬ us j < us (topIdx (coinsZ us)) := by
      have := hus (topIdx (coinsZ us)); simpa [UniqTop] using this
    have hle' : us j ≤ us (topIdx (coinsZ us)) := by
      have := le_topIdx (coinsZ us) j; simp only [coinsZ] at this
      exact Fin.le_iff_val_le_val.mpr (by exact_mod_cast this)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq_iff.mpr hj
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨_, k, by rw [hk]; exact le_antisymm hle' (not_lt.mp hle)⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  push_cast
  calc ∑ i : Fin (τ + 1), ((univ.biUnion fun k : Fin τ => univ.filter
          fun us : Fin (τ + 1) → Fin X => us (i.succAbove k) = us i).card : ℝ)
      ≤ ∑ _i : Fin (τ + 1), ∑ _k : Fin τ, (X : ℝ) ^ τ := by
        refine sum_le_sum fun i _ => (Nat.cast_le.mpr card_biUnion_le).trans ?_
        push_cast
        refine sum_le_sum fun k _ => ?_
        -- `us ↦ (us i, rest)`: the constrained coin is determined by the others
        have : (univ.filter fun us : Fin (τ + 1) → Fin X => us (i.succAbove k) = us i).card
            ≤ (univ : Finset (Fin τ → Fin X)).card := by
          refine card_le_card_of_injOn (fun us => fun l => us (i.succAbove l)) ?_ ?_
          · intro _ _; exact mem_univ _
          · intro u hu v hv huv
            simp only [coe_filter, Set.mem_ofPred_eq] at hu hv
            replace hu := hu.2; replace hv := hv.2
            have e := congrFun huv
            simp only at e
            funext j
            rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
            · rw [← hu, ← hv, e k]
            · exact e l
        refine (Nat.cast_le.mpr this).trans (le_of_eq ?_)
        simp
    _ = (τ + 1) * τ * (X : ℝ) ^ τ := by simp; ring

/-! ### The gap between `Enc_pk(m)` and a uniform residue -/

variable [NeZero τ]

/-- The average of a test over `c = Enc_pk(m)`, `S` uniform. -/
noncomputable def encAvg (d : PublicKey τ → ℤ → ℝ) (m : ZMod 2) (pk : PublicKey τ) : ℝ :=
  (∑ S : Finset (Fin τ), d pk (enc pk m S)) / 2 ^ τ

/-- The average of a test over `c = [y]_{x_0}`, `y` uniform in `ℤ ∩ [0, x_0)`. -/
noncomputable def idealAvg (d : PublicKey τ → ℤ → ℝ) (pk : PublicKey τ) : ℝ :=
  (∑ y ∈ range pk.x0.toNat, d pk (centered (y : ZMod pk.x0.toNat))) / pk.x0.toNat

/-- **Definition.** `gap d m (some pk) = encAvg − idealAvg`, and `0` on a restart. -/
noncomputable def gap (d : PublicKey τ → ℤ → ℝ) (m : ZMod 2) : Option (PublicKey τ) → ℝ
  | some pk => encAvg d m pk - idealAvg d pk
  | none => 0

section
variable {d : PublicKey τ → ℤ → ℝ} (hd0 : ∀ pk c, 0 ≤ d pk c) (hd1 : ∀ pk c, d pk c ≤ 1)
include hd0 hd1

lemma encAvg_mem (m : ZMod 2) (pk : PublicKey τ) : 0 ≤ encAvg d m pk ∧ encAvg d m pk ≤ 1 := by
  unfold encAvg
  have hc : ((Fintype.card (Finset (Fin τ)) : ℕ) : ℝ) = 2 ^ τ := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; ring
  refine ⟨div_nonneg (sum_nonneg fun _ _ => hd0 _ _) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  calc ∑ S : Finset (Fin τ), d pk (enc pk m S) ≤ ∑ _S : Finset (Fin τ), (1 : ℝ) :=
        sum_le_sum fun _ _ => hd1 _ _
    _ = 2 ^ τ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hc]

omit [NeZero τ] in
lemma idealAvg_mem (pk : PublicKey τ) : 0 ≤ idealAvg d pk ∧ idealAvg d pk ≤ 1 := by
  unfold idealAvg
  refine ⟨div_nonneg (sum_nonneg fun _ _ => hd0 _ _) (by positivity), ?_⟩
  rcases Nat.eq_zero_or_pos pk.x0.toNat with h | h
  · rw [h]; simp
  rw [div_le_one (by exact_mod_cast h)]
  calc ∑ y ∈ range pk.x0.toNat, d pk (centered (y : ZMod pk.x0.toNat))
      ≤ ∑ _y ∈ range pk.x0.toNat, (1 : ℝ) := sum_le_sum fun _ _ => hd1 _ _
    _ = pk.x0.toNat := by simp

lemma abs_gap_le (m : ZMod 2) (o : Option (PublicKey τ)) : |gap d m o| ≤ 1 := by
  cases o with
  | none => simp [gap]
  | some pk =>
    have := encAvg_mem hd0 hd1 m pk; have := idealAvg_mem hd0 hd1 pk
    simp only [gap]; rw [abs_le]; constructor <;> linarith

/-- **The LHL step** for fixed `x_0 = M`: the other coins `y_1, …, y_τ` uniform in `[0, M)`. -/
theorem abs_sum_gap_keyOf_le (p M : ℕ) [NeZero M] (m : ZMod 2) :
    |∑ g : Fin τ → ZMod M, gap d m (keyOf p M (fun i => ((g i).val : ℤ)))|
      ≤ (M : ℝ) ^ τ * (√(M / 2 ^ τ) / 2) := by
  let d' : (Fin τ → ZMod M) → ZMod M → ℝ := fun g y =>
    match keyOf p M (fun i => ((g i).val : ℤ)) with
    | some pk => d pk (centered (y + ((round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ) : ZMod M)))
    | none => 0
  have hd'0 : ∀ g y, 0 ≤ d' g y := by
    intro g y; simp only [d']; split
    · exact hd0 _ _
    · exact le_rfl
  have hd'1 : ∀ g y, d' g y ≤ 1 := by
    intro g y; simp only [d']; split
    · exact hd1 _ _
    · exact zero_le_one
  have key : ∀ g : Fin τ → ZMod M, gap d m (keyOf p M (fun i => ((g i).val : ℤ)))
      = (∑ b : Fin τ → Bool, d' g (LeftoverHash.subsetSum g b)) / 2 ^ τ
        - (∑ y, d' g y) / M := by
    intro g
    simp only [d']
    unfold keyOf
    split_ifs with h
    · set f := Fin.find _ h
      set pk : PublicKey τ := ⟨(M : ℤ), fun j => ((g (Equiv.swap 0 f j)).val : ℤ)⟩ with hpk
      set c : ZMod M := ((round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ) : ZMod M)
      simp only [gap]
      have henc : ∀ S, enc pk m S = centered ((∑ i ∈ S, g (Equiv.swap 0 f i)) + c) := by
        intro S
        unfold enc
        change centered (((∑ i ∈ S, ((g (Equiv.swap 0 f i)).val : ℤ))
          + round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ) : ZMod M) = _
        rw [Int.cast_add, Int.cast_sum]
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
      have h1 : encAvg d m pk = (∑ b : Fin τ → Bool, d pk (centered (LeftoverHash.subsetSum g b + c))) / 2 ^ τ := by
        unfold encAvg
        simp_rw [henc]
        rw [sum_finset_perm (Equiv.swap 0 f) g (fun z => d pk (centered (z + c))),
          sum_finset_eq_sum_bool g (fun z => d pk (centered (z + c)))]
      have h2 : idealAvg d pk = (∑ y : ZMod M, d pk (centered (y + c))) / M := by
        unfold idealAvg
        change (∑ y ∈ range M, d pk (centered (y : ZMod M))) / (M : ℕ) = _
        rw [sum_zmod_add M (fun y => d pk (centered y)) c, sum_zmod_eq_sum_range]
      rw [h1, h2]
    · simp [gap]
  rw [sum_congr rfl fun g _ => key g]
  exact lhl_sum M τ d' hd'0 hd'1

/-- **The statistical step of Theorem 3.** -/
theorem abs_sum_gap_le (p X : ℕ) (m : ZMod 2) :
    |∑ us : Fin (τ + 1) → Fin X, gap d m (keyGen p (coinsZ us))|
      ≤ (τ + 1) * τ * (X : ℝ) ^ τ + (X : ℝ) ^ (τ + 1) * (√(X / 2 ^ τ) / 2) := by
  classical
  rw [sum_split_top]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- coins with a tie for the largest value
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ us : Fin (τ + 1) → Fin X, |if ∃ a, UniqTop a us then 0 else gap d m (keyGen p (coinsZ us))|
        ≤ ∑ us : Fin (τ + 1) → Fin X, (if ∃ a, UniqTop a us then 0 else 1 : ℝ) := by
          refine sum_le_sum fun us _ => ?_
          split_ifs
          · simp
          · exact abs_gap_le hd0 hd1 m _
      _ = ((univ.filter fun us : Fin (τ + 1) → Fin X => ¬ ∃ a, UniqTop a us).card : ℝ) := by
          rw [card_filter]; push_cast; refine sum_congr rfl fun us _ => ?_; split_ifs <;> simp
      _ ≤ _ := card_tie_le X
  · -- coins with a unique largest value `a`
    have hA : ∀ a : Fin (τ + 1), |∑ us : Fin (τ + 1) → Fin X,
        (if UniqTop a us then gap d m (keyGen p (coinsZ us)) else 0)|
        ≤ (∑ v ∈ range X, (v : ℝ) ^ τ) * (√(X / 2 ^ τ) / 2) := by
      intro a
      have e1 : ∑ us : Fin (τ + 1) → Fin X, (if UniqTop a us then gap d m (keyGen p (coinsZ us)) else 0)
          = ∑ v : Fin X, ∑ w : Fin τ → Fin X,
              (if ∀ i, w i < v then gap d m (keyOf p ((v : ℕ) : ℤ) (fun i => ((w i : ℕ) : ℤ))) else 0) := by
        rw [← (Fin.insertNthEquiv (fun _ => Fin X) a).sum_comp, Fintype.sum_prod_type]
        refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        simp only [Fin.insertNthEquiv_apply]
        have hU : UniqTop a (Fin.insertNth a v w) ↔ ∀ i, w i < v := by
          simp only [UniqTop]
          constructor
          · intro h i
            have := h (a.succAbove i) (Fin.succAbove_ne a i)
            simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using this
          · intro h j hj
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hj
            simpa [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using h k
        simp only [hU]
        split_ifs with h
        · rw [keyGen, topIdx_eq (hU.mpr h)]
          simp [coinsZ, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        · rfl
      have e3 : ∑ v : Fin X, ∑ w : Fin τ → Fin X,
          (if ∀ i, w i < v then gap d m (keyOf p ((v : ℕ) : ℤ) (fun i => ((w i : ℕ) : ℤ))) else 0)
          = ∑ v ∈ range X, ∑ w : Fin τ → Fin X,
          (if ∀ i, (w i : ℕ) < v then gap d m (keyOf p (v : ℤ) (fun i => ((w i : ℕ) : ℤ))) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun v => ∑ w : Fin τ → Fin X,
          (if ∀ i, (w i : ℕ) < v then gap d m (keyOf p (v : ℤ) (fun i => ((w i : ℕ) : ℤ))) else 0)) X]
        rfl
      rw [e1, e3]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun v hv => ?_
      rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · have h0 : ∀ w : Fin τ → Fin X, ¬ ∀ i, (w i : ℕ) < 0 := fun w h => Nat.not_lt_zero _ (h 0)
        simp only [h0, ite_false, sum_const_zero, abs_zero]; positivity
      have : NeZero v := ⟨hvpos.ne'⟩
      have hvX : v < X := mem_range.mp hv
      have e2 : ∑ w : Fin τ → Fin X,
          (if ∀ i, (w i : ℕ) < v then gap d m (keyOf p (v : ℤ) (fun i => ((w i : ℕ) : ℤ))) else 0)
          = ∑ g : Fin τ → ZMod v, gap d m (keyOf p v (fun i => ((g i).val : ℤ))) := by
        rw [← sum_filter]
        refine Finset.sum_nbij' (fun w i => ((w i : ℕ) : ZMod v))
          (fun g i => ⟨(g i).val, (ZMod.val_lt (g i)).trans hvX⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro g _; simp only [mem_filter, mem_univ, true_and]; intro i; exact ZMod.val_lt (g i)
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          funext i; ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hw i)]
        · intro g _; funext i; simp
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          congr 2; funext i; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hw i)]
      rw [e2]
      refine (abs_sum_gap_keyOf_le hd0 hd1 p v m).trans ?_
      gcongr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => hA a).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := sum_pow_le X τ; push_cast at this ⊢; linarith

end

end FheSchemes.CS15
