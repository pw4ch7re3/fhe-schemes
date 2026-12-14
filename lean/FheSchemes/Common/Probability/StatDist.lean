/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.Advantage

/-!
# Statistical distance of `PMF`s

[CNT12, §3.3]: "`d(X, Y) := ½ Σ_s |Pr[X = s] − Pr[Y = s]|`". For probability distributions
this equals `Σ_s (Pr[X = s] − Pr[Y = s])⁺`, which we use as the definition (`tv`), computed in
`ENNReal` with truncated subtraction so that no summability side conditions arise.

* `tv_comm`, `tv_triangle`.
* `tv_bind_left` (same kernel; data processing), `tv_map`.
* `tv_bind_right`: same first sample, kernels `ε`-close for every value ⇒ `≤ ε`.
* `uniform_map_equiv`, `uniform_prod`: uniform samples and bijections/products.
* `icoU a n`: uniform on `ℤ ∩ [a, a+n)`; `tv_icoU_le` bounds two intervals inside a third.
* `tv_map_emb_uniform`: a uniform sample from a subset `A ⊆ B` is at distance
  `1 − |A|/|B|` from uniform on `B` ("`d(U_S, U_{S∪Δ}) = |Δ|/(|S| + |Δ|)`", [CNT12, §3.3]).
-/

namespace FheSchemes

open PMF

variable {α β γ : Type*}

/-- **Definition** (statistical distance, [CNT12, §3.3]). -/
noncomputable def tv (P Q : PMF α) : ENNReal := ∑' x, (P x - Q x)

lemma tv_self (P : PMF α) : tv P P = 0 := by simp [tv]

/-- `Σ (P − Q)⁺ = Σ (Q − P)⁺` for probability distributions. -/
theorem tv_comm (P Q : PMF α) : tv P Q = tv Q P := by
  have h1 : tv P Q + 1 = ∑' x, max (P x) (Q x) := by
    rw [tv, ← Q.tsum_coe, ← tsum_add]
    exact tsum_congr fun x => tsub_add_eq_max
  have h2 : tv Q P + 1 = ∑' x, max (P x) (Q x) := by
    rw [tv, ← P.tsum_coe, ← tsum_add]
    exact tsum_congr fun x => by rw [tsub_add_eq_max, max_comm]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (h1.trans h2.symm)

lemma tv_le_one (P Q : PMF α) : tv P Q ≤ 1 := by
  unfold tv
  calc ∑' x, (P x - Q x) ≤ ∑' x, P x := ENNReal.tsum_le_tsum fun x => tsub_le_self
    _ = 1 := P.tsum_coe

theorem tv_triangle (P Q R : PMF α) : tv P R ≤ tv P Q + tv Q R := by
  rw [tv, tv, tv, ← tsum_add]
  exact tsum_le_tsum fun x => tsub_le_tsub_add_tsub

/-- **Data processing**: post-processing both samples with the same kernel. -/
theorem tv_bind_left (P Q : PMF α) (K : α → PMF β) : tv (P.bind K) (Q.bind K) ≤ tv P Q := by
  have hpt : ∀ y, (P.bind K) y - (Q.bind K) y ≤ ∑' x, (P x - Q x) * K x y := fun y => by
    rw [bind_apply, bind_apply, tsub_le_iff_right, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_left le_tsub_add _
  calc tv (P.bind K) (Q.bind K) ≤ ∑' y, ∑' x, (P x - Q x) * K x y := tsum_le_tsum hpt
    _ = ∑' x, (P x - Q x) * ∑' y, K x y := by
        rw [tsum_comm]; exact tsum_congr fun x => ENNReal.tsum_mul_left
    _ = tv P Q := by simp [tv]

theorem tv_map (P Q : PMF α) (f : α → β) : tv (P.map f) (Q.map f) ≤ tv P Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact tv_bind_left P Q _

/-- A bijection preserves the distance. -/
theorem tv_map_equiv (P Q : PMF α) (e : α ≃ β) : tv (P.map e) (Q.map e) = tv P Q := by
  refine le_antisymm (tv_map _ _ _) ?_
  have := tv_map (P.map e) (Q.map e) e.symm
  rwa [PMF.map_comp, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id, PMF.map_id] at this

/-- Same first sample, different kernels: the distance is at most the average distance of the
kernels. -/
theorem tv_bind_right_le (P : PMF α) (K K' : α → PMF β) :
    tv (P.bind K) (P.bind K') ≤ ∑' x, P x * tv (K x) (K' x) := by
  have hpt : ∀ y, (P.bind K) y - (P.bind K') y ≤ ∑' x, P x * (K x y - K' x y) := fun y => by
    rw [bind_apply, bind_apply, tsub_le_iff_right, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    exact mul_le_mul_right le_tsub_add _
  calc tv (P.bind K) (P.bind K') ≤ ∑' y, ∑' x, P x * (K x y - K' x y) :=
        tsum_le_tsum hpt
    _ = ∑' x, P x * tv (K x) (K' x) := by
        rw [tsum_comm]; exact tsum_congr fun x => ENNReal.tsum_mul_left

theorem tv_bind_right {ε : ENNReal} (P : PMF α) (K K' : α → PMF β)
    (h : ∀ x ∈ P.support, tv (K x) (K' x) ≤ ε) : tv (P.bind K) (P.bind K') ≤ ε := by
  refine (tv_bind_right_le P K K').trans ?_
  calc ∑' x, P x * tv (K x) (K' x) ≤ ∑' x, P x * ε := tsum_le_tsum fun x => by
        by_cases hx : x ∈ P.support
        · exact mul_le_mul_right (h x hx) _
        · rw [(PMF.apply_eq_zero_iff P x).mpr hx]; simp
    _ = ε := by rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

/-- Pointwise form of a sample `(a, y)` with `y ← K a`. -/
lemma bind_map_pair_apply (P : PMF α) (K : α → PMF β) (a : α) (y : β) :
    (P.bind fun a => (K a).map (Prod.mk a)) (a, y) = P a * K a y := by
  rw [bind_apply, tsum_eq_single a]
  · congr 1
    rw [map_apply, tsum_eq_single y]
    · simp
    · intro y' hy; rw [if_neg]; intro h; exact hy (Prod.ext_iff.mp h).2.symm
  · intro a' ha
    rw [map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y'; rw [if_neg]; intro h; exact ha (Prod.ext_iff.mp h).1.symm

/-- **The distance of joint samples `(a, K a)` is the average distance of the kernels.** -/
theorem tv_bind_pair (P : PMF α) (K K' : α → PMF β) :
    tv (P.bind fun a => (K a).map (Prod.mk a)) (P.bind fun a => (K' a).map (Prod.mk a)) =
      ∑' a, P a * tv (K a) (K' a) := by
  unfold tv
  refine ENNReal.tsum_prod'.trans (tsum_congr fun a => ?_)
  simp only [bind_map_pair_apply]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => (ENNReal.mul_sub fun _ _ => PMF.apply_ne_top P a).symm

/-! ### Uniform samples -/

theorem uniform_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (uniform α).map e = uniform β := by
  ext b
  rw [map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    rw [if_neg]; intro h; exact ha (by rw [h]; simp)

theorem uniform_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    uniform (α × β) = (uniform α).bind fun a => (uniform β).map fun b => (a, b) := by
  ext ⟨a, b⟩
  rw [bind_apply, tsum_eq_single a]
  · rw [map_apply, tsum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' hb; rw [if_neg]; intro h; exact hb (Prod.ext_iff.mp h).2.symm
  · intro a' ha
    rw [map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro b'; rw [if_neg]; intro h; exact ha (Prod.ext_iff.mp h).1.symm

/-- A uniform sample from `A ↪ B` versus uniform on `B`: distance `1 − |A|/|B|`. -/
theorem tv_map_emb_uniform [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ↪ β) :
    tv ((uniform α).map e) (uniform β) ≤ 1 - Fintype.card α / Fintype.card β := by
  classical
  set c : ENNReal := (Fintype.card α : ENNReal)⁻¹ - (Fintype.card β : ENNReal)⁻¹
  have hpt : ∀ y, ((uniform α).map e) y - uniform β y ≤ ∑ x, if y = e x then c else 0 := by
    intro y
    by_cases hy : ∃ x, y = e x
    · obtain ⟨x, rfl⟩ := hy
      have hP : ((uniform α).map e) (e x) = (Fintype.card α : ENNReal)⁻¹ := by
        rw [map_apply, tsum_eq_single x]
        · simp
        · intro x' hx; rw [if_neg]; intro h; exact hx (e.injective h).symm
      rw [hP, uniform_apply, Finset.sum_eq_single x]
      · simp [c]
      · intro x' _ hx; rw [if_neg]; intro h; exact hx (e.injective h).symm
      · simp
    · push Not at hy
      have hP : ((uniform α).map e) y = 0 := by
        rw [map_apply]; exact tsum_eq_zero_iff.mpr fun x => by rw [if_neg (hy x)]
      rw [hP, zero_tsub]; exact bot_le
  calc tv ((uniform α).map e) (uniform β) ≤ ∑' y, ∑ x, if y = e x then c else 0 :=
        tsum_le_tsum hpt
    _ = ∑ x : α, c := by
        rw [tsum_fintype, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by simp
    _ = 1 - Fintype.card α / Fintype.card β := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_sub (fun _ _ => by simp),
          ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), div_eq_mul_inv]

/-! ### Uniform samples from integer intervals -/

/-- **Definition** (`U_{ℤ ∩ [a, a+n)}`). -/
noncomputable def icoU (a : ℤ) (n : ℕ) [NeZero n] : PMF ℤ :=
  (uniform (Fin n)).map fun i : Fin n => a + ((i : ℕ) : ℤ)

/-- `[c, c + m·n)` is sampled as `c + (b + n·a)` with `a ← [0, m)`, `b ← [0, n)`. -/
theorem icoU_mul (c : ℤ) (m n : ℕ) [NeZero m] [NeZero n] :
    icoU c (m * n) = (uniform (Fin m)).bind fun a : Fin m =>
      (uniform (Fin n)).map fun b : Fin n => c + (((b : ℕ) : ℤ) + n * ((a : ℕ) : ℤ)) := by
  rw [icoU, ← uniform_map_equiv finProdFinEquiv, map_comp, uniform_prod, map_bind]
  congr 1; funext a
  rw [map_comp]
  congr 1

/-- `U_A` versus `U_S` for intervals `A = [a, a+n) ⊆ S = [c, c+k)`: `1 − n/k`. -/
theorem tv_icoU_sub {a c : ℤ} {n k : ℕ} [NeZero n] [NeZero k] (h1 : c ≤ a)
    (h2 : a + n ≤ c + k) : tv (icoU a n) (icoU c k) ≤ 1 - (n : ENNReal) / k := by
  let e : Fin n ↪ Fin k := ⟨fun i => ⟨i + (a - c).toNat, by have := i.isLt; omega⟩,
    fun i j h => by simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  have he : icoU a n = ((uniform (Fin n)).map e).map fun j : Fin k => c + ((j : ℕ) : ℤ) := by
    rw [map_comp, icoU]; congr 1; funext i
    have hd : (((a - c).toNat : ℕ) : ℤ) = a - c := Int.toNat_of_nonneg (by omega)
    show a + ((i : ℕ) : ℤ) = c + (((i : ℕ) + (a - c).toNat : ℕ) : ℤ)
    push_cast; omega
  rw [he, icoU]
  exact (tv_map _ _ _).trans (by simpa using tv_map_emb_uniform e)

theorem one_sub_div_natCast (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    1 - (n : ENNReal) / k = ((k - n : ℕ) : ENNReal) / k := by
  rw [ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => by simpa using hk),
    ENNReal.div_self (by simpa using hk) (by simp)]

/-- Two intervals inside a common interval `[c, c+k)`. -/
theorem tv_icoU_le {a b c : ℤ} {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k] (ha1 : c ≤ a)
    (ha2 : a + n ≤ c + k) (hb1 : c ≤ b) (hb2 : b + m ≤ c + k) :
    tv (icoU a n) (icoU b m) ≤ ((k - n + (k - m) : ℕ) : ENNReal) / k := by
  calc tv (icoU a n) (icoU b m) ≤ tv (icoU a n) (icoU c k) + tv (icoU c k) (icoU b m) :=
        tv_triangle _ _ _
    _ ≤ (1 - (n : ENNReal) / k) + (1 - (m : ENNReal) / k) :=
        add_le_add (tv_icoU_sub ha1 ha2) (by rw [tv_comm]; exact tv_icoU_sub hb1 hb2)
    _ = _ := by
        rw [one_sub_div_natCast n (NeZero.ne k), one_sub_div_natCast m (NeZero.ne k),
          ENNReal.div_add_div_same, Nat.cast_add]

/-- A prefix `[0, t)` of `[0, N)` with `N ≤ t + d`: distance `≤ d/N`. -/
theorem tv_icoU_prefix {N t d : ℕ} [NeZero N] [NeZero t] (h1 : t ≤ N) (h2 : N ≤ t + d) :
    tv (icoU 0 N) (icoU 0 t) ≤ (d : ENNReal) / N := by
  refine (tv_icoU_le (c := 0) (k := N) le_rfl (by simp) le_rfl (by simpa using h1)).trans ?_
  exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : N - N + (N - t) ≤ d)) _

/-- Shifting `[0, n)` down by `0 ≤ s ≤ X`, versus `[0, m)` with `n ≤ m ≤ n + 1`:
distance `≤ (2X + 1)/m`. -/
theorem tv_icoU_shift_down {s : ℤ} {n m X : ℕ} [NeZero n] [NeZero m] (hs0 : 0 ≤ s)
    (hs : s ≤ X) (h1 : n ≤ m) (h2 : m ≤ n + 1) :
    tv (icoU (-s) n) (icoU 0 m) ≤ ((2 * X + 1 : ℕ) : ENNReal) / m := by
  haveI : NeZero (m + X) := ⟨by have := NeZero.ne m; omega⟩
  refine (tv_icoU_le (c := -(X : ℤ)) (k := m + X) (by omega) (by push_cast; omega) (by omega)
    (by push_cast; omega)).trans ?_
  exact ENNReal.div_le_div (by exact_mod_cast (by omega : m + X - n + (m + X - m) ≤ 2 * X + 1))
    (by exact_mod_cast (by omega : m ≤ m + X))

/-- Shifting `[0, n)` by `|s| ≤ R`, versus `[0, m)` with `m ≤ n ≤ m + d`:
distance `≤ (4R + d)/m`. -/
theorem tv_icoU_shift {s : ℤ} {n m R d : ℕ} [NeZero n] [NeZero m] (hs : |s| ≤ R)
    (h1 : m ≤ n) (h2 : n ≤ m + d) :
    tv (icoU (-s) n) (icoU 0 m) ≤ ((4 * R + d : ℕ) : ENNReal) / m := by
  rw [abs_le] at hs
  haveI : NeZero (n + 2 * R) := ⟨by have := NeZero.ne n; omega⟩
  refine (tv_icoU_le (c := -(R : ℤ)) (k := n + 2 * R) (by omega) (by push_cast; omega)
    (by omega) (by push_cast; omega)).trans ?_
  exact ENNReal.div_le_div
    (by exact_mod_cast (by omega : n + 2 * R - n + (n + 2 * R - m) ≤ 4 * R + d))
    (by exact_mod_cast (by omega : m ≤ n + 2 * R))

/-- Translating `[a, a+n)` by `t`: distance `≤ 4|t|/n`. -/
theorem tv_icoU_translate (a t : ℤ) (n : ℕ) [NeZero n] :
    tv (icoU (a + t) n) (icoU a n) ≤ ((4 * t.natAbs : ℕ) : ENNReal) / n := by
  haveI : NeZero (n + 2 * t.natAbs) := ⟨by have := NeZero.ne n; omega⟩
  have ht : ((t.natAbs : ℕ) : ℤ) = |t| := Int.natCast_natAbs t
  have h1 := abs_nonneg t
  have h2 := le_abs_self t
  have h3 := neg_abs_le t
  refine (tv_icoU_le (c := a - t.natAbs) (k := n + 2 * t.natAbs) (by omega) (by push_cast; omega)
    (by omega) (by push_cast; omega)).trans ?_
  exact ENNReal.div_le_div
    (by exact_mod_cast (by omega : n + 2 * t.natAbs - n + (n + 2 * t.natAbs - n) ≤ 4 * t.natAbs))
    (by exact_mod_cast (by omega : n ≤ n + 2 * t.natAbs))

/-- Shifting a sample by `t` is a translation of the interval. -/
theorem icoU_map_add (a t : ℤ) (n : ℕ) [NeZero n] :
    (icoU a n).map (· + t) = icoU (a + t) n := by
  rw [icoU, icoU, map_comp]; congr 1; funext i; simp only [Function.comp_apply]; ring

/-- `U_{ℤ_Q}` read through `val` is `U_{[0, Q)}`. -/
theorem uniform_zmod_map_val (Q : ℕ) [NeZero Q] :
    (uniform (ZMod Q)).map (fun z => ((z.val : ℕ) : ℤ)) = icoU 0 Q := by
  rw [← uniform_map_equiv (ZMod.finEquiv Q).toEquiv, map_comp, icoU]
  congr 1; funext i
  simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, zero_add]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by have := NeZero.ne Q; omega⟩
  rfl

/-- Post-composing with a bijection of a uniform target: `d(P∘e, U) = d(P, U)`-bound. -/
theorem tv_map_equiv_uniform [Fintype β] [Nonempty β] (P : PMF β) (e : β ≃ β) :
    tv (P.map e) (uniform β) ≤ tv P (uniform β) := by
  conv_lhs => rw [← uniform_map_equiv e]
  exact tv_map _ _ _

end FheSchemes
