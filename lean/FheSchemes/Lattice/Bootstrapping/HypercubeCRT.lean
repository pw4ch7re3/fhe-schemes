/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CosetReps

/-!
# The hypercube structure for a factorization of `m` ([GV23, §5.1, Lemma 1])

[GV23, §5.1, Lemma 1] (quoting [HS15, Lemma 4.1] (Bootstrapping for HElib, J. Cryptology 2021; GV23 ref. [30])): "Consider the integers `p` and
`m = m₁ ⋯ m_t` as before [pairwise coprime]. Let `d_i` be the order of `p^{d₁⋯d_{i−1}}` modulo
`m_i`. Then the order of `p` modulo `m` is `d = d₁ ⋯ d_t` … Moreover, suppose that
`S₁, …, S_t ⊆ ℤ` are such that each `S_i` forms a complete system of representatives for
`ℤ*_{m_i}/⟨p^{d₁⋯d_{i−1}}⟩`. Then the set `S = CRT(S₁, …, S_t)` forms a complete system of
representatives for `ℤ*_m/⟨p⟩`."

We take the factors `m₀, m₁, …` as a sequence, `M t = m₀ ⋯ m_{t−1}`, and work with the unit `p`
modulo `M T`. Residues are taken with `ZMod.unitsMap`; `CRT(S₀, …, S_{t−1})` is the set of units
modulo `M t` whose reduction modulo each `m_i` lies in `S_i`.

* `lemma1_two`: the case of two coprime factors (the induction step).
* `lemma1_order`, `lemma1_reps`: the statement for `t` factors.
-/

namespace FheSchemes

namespace Bootstrapping

open Subgroup ZMod

/-- Transport of `IsReps` along a group isomorphism. -/
theorem IsReps.of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') {p : G}
    {T : Set G'} (h : IsReps (zpowers (e p)) T) : IsReps (zpowers p) (e ⁻¹' T) := by
  have hmem : ∀ y : G, y ∈ zpowers p ↔ e y ∈ zpowers (e p) := fun y => by
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, e.injective ?_⟩
      simpa using hn
  intro x
  obtain ⟨s', ⟨hs', hx⟩, hu⟩ := h (e x)
  refine ⟨e.symm s', ⟨by simpa using hs', ?_⟩, fun s ⟨hs, hsx⟩ => ?_⟩
  · rw [hmem]; simpa using hx
  · have := hu (e s) ⟨hs, by rw [hmem] at hsx; simpa using hsx⟩
    rw [← this]; simp

/-- The isomorphism `ℤ*_{m₁m₂} ≃ ℤ*_{m₁} × ℤ*_{m₂}` given by reduction. -/
noncomputable def unitsCRT {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂) :
    (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  MulEquiv.ofBijective _ (unitsCRT_bijective h)

@[simp] lemma unitsCRT_apply {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂)
    (x : (ZMod (m₁ * m₂))ˣ) :
    unitsCRT h x = (unitsMap (dvd_mul_right m₁ m₂) x, unitsMap (dvd_mul_left m₂ m₁) x) := rfl

/-- **[GV23, Lemma 1]** for two coprime factors: `ord_m(p) = d₁ · d₂` with `d₁ = ord_{m₁}(p)`,
`d₂ = ord_{m₂}(p^{d₁})`, and `CRT(S₁, S₂)` represents `ℤ*_m/⟨p⟩`. -/
theorem lemma1_two {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂)
    (p : (ZMod (m₁ * m₂))ˣ) :
    orderOf p = orderOf (unitsMap (dvd_mul_right m₁ m₂) p) *
        orderOf (unitsMap (dvd_mul_left m₂ m₁) p ^ orderOf (unitsMap (dvd_mul_right m₁ m₂) p)) ∧
      ∀ (S₁ : Set (ZMod m₁)ˣ) (S₂ : Set (ZMod m₂)ˣ),
        IsReps (zpowers (unitsMap (dvd_mul_right m₁ m₂) p)) S₁ →
        IsReps (zpowers (unitsMap (dvd_mul_left m₂ m₁) p ^
          orderOf (unitsMap (dvd_mul_right m₁ m₂) p))) S₂ →
        IsReps (zpowers p)
          {x | unitsMap (dvd_mul_right m₁ m₂) x ∈ S₁ ∧ unitsMap (dvd_mul_left m₂ m₁) x ∈ S₂} := by
  refine ⟨?_, fun S₁ S₂ h₁ h₂ => ?_⟩
  · rw [← MulEquiv.orderOf_eq (unitsCRT h) p, unitsCRT_apply, orderOf_prod_mk]
  · have := IsReps.of_mulEquiv (unitsCRT h) (T := S₁ ×ˢ S₂) (by
      rw [unitsCRT_apply]; exact isReps_prod h₁ h₂)
    exact this

/-! ### `t` factors -/

variable (m : ℕ → ℕ)

/-- `M t = m₀ ⋯ m_{t−1}`. -/
def prodM (t : ℕ) : ℕ := ∏ i ∈ Finset.range t, m i

lemma prodM_succ (t : ℕ) : prodM m (t + 1) = prodM m t * m t := Finset.prod_range_succ _ _

variable {m}

lemma prodM_dvd {s t : ℕ} (h : s ≤ t) : prodM m s ∣ prodM m t :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)

lemma m_dvd_prodM {i t : ℕ} (h : i < t) : m i ∣ prodM m t :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

instance prodM_neZero [hm : ∀ i, NeZero (m i)] (t : ℕ) : NeZero (prodM m t) :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ => (hm i).ne⟩

lemma coprime_prodM (hcop : Pairwise fun i j => (m i).Coprime (m j)) (t : ℕ) :
    (prodM m t).Coprime (m t) :=
  Nat.Coprime.prod_left fun _ hi => hcop (Finset.mem_range.1 hi).ne

/-- The induction step of [GV23, Lemma 1], for a unit `p` modulo a multiple `N` of `n = a·b`. -/
theorem lemma1_step {N n a b : ℕ} [NeZero a] [NeZero b] (hn : n = a * b) (hcop : a.Coprime b)
    (p : (ZMod N)ˣ) (hnN : n ∣ N) (haN : a ∣ N) (hbN : b ∣ N) (ha : a ∣ n) (hb : b ∣ n) :
    orderOf (unitsMap hnN p) =
        orderOf (unitsMap haN p) * orderOf (unitsMap hbN p ^ orderOf (unitsMap haN p)) ∧
      ∀ (S₁ : Set (ZMod a)ˣ) (S₂ : Set (ZMod b)ˣ),
        IsReps (zpowers (unitsMap haN p)) S₁ →
        IsReps (zpowers (unitsMap hbN p ^ orderOf (unitsMap haN p))) S₂ →
        IsReps (zpowers (unitsMap hnN p)) {x | unitsMap ha x ∈ S₁ ∧ unitsMap hb x ∈ S₂} := by
  subst hn
  have e1 : unitsMap (dvd_mul_right a b) (unitsMap hnN p) = unitsMap haN p := by
    rw [← MonoidHom.comp_apply, unitsMap_comp]
  have e2 : unitsMap (dvd_mul_left b a) (unitsMap hnN p) = unitsMap hbN p := by
    rw [← MonoidHom.comp_apply, unitsMap_comp]
  have := lemma1_two hcop (unitsMap hnN p)
  rw [e1, e2] at this
  exact this

/-- `D t = d₀ ⋯ d_{t−1}` with `d_i = ord_{m_i}(p^{d₀⋯d_{i−1}})` ([GV23, Lemma 1]). -/
noncomputable def prefixOrd {T : ℕ} (p : (ZMod (prodM m T))ˣ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => prefixOrd p t *
      if h : t < T then orderOf (unitsMap (m_dvd_prodM h) p ^ prefixOrd p t) else 1

/-- `CRT(S₀, …, S_{t−1})`: units modulo `M t` whose residue modulo each `m_i` lies in `S_i`. -/
def crtSet (S : (i : ℕ) → Set (ZMod (m i))ˣ) (t : ℕ) : Set (ZMod (prodM m t))ˣ :=
  {x | ∀ i (hi : i < t), unitsMap (m_dvd_prodM hi) x ∈ S i}

variable [∀ i, NeZero (m i)]

/-- **[GV23, Lemma 1]** (order part): `ord_{M t}(p) = d₀ ⋯ d_{t−1}` for every `t ≤ T`; in
particular `ord_m(p) = d₀ ⋯ d_{T−1}`. -/
theorem lemma1_order (hcop : Pairwise fun i j => (m i).Coprime (m j)) {T : ℕ}
    (p : (ZMod (prodM m T))ˣ) : ∀ t (ht : t ≤ T),
      orderOf (unitsMap (prodM_dvd ht) p) = prefixOrd p t
  | 0, _ => by
    rw [prefixOrd, orderOf_eq_one_iff]
    apply Units.ext
    simp only [Units.val_one]
    exact Subsingleton.elim (h := by
      rw [prodM, Finset.range_zero, Finset.prod_empty]; infer_instance) _ _
  | t + 1, ht => by
    have hlt : t < T := ht
    simp only [prefixOrd, hlt, ↓reduceDIte]
    rw [← lemma1_order hcop p t hlt.le]
    exact (lemma1_step (prodM_succ m t) (coprime_prodM hcop t) p (prodM_dvd ht)
      (prodM_dvd hlt.le) (m_dvd_prodM hlt) (prodM_dvd (Nat.le_succ t))
      (m_dvd_prodM (Nat.lt_succ_self t))).1

theorem lemma1_order_full (hcop : Pairwise fun i j => (m i).Coprime (m j)) {T : ℕ}
    (p : (ZMod (prodM m T))ˣ) : orderOf p = prefixOrd p T := by
  rw [← lemma1_order hcop p T le_rfl, unitsMap_self, MonoidHom.id_apply]

/-- **[GV23, Lemma 1]** (representatives): if each `S_i` (`i < T`) is a complete system of
representatives of `ℤ*_{m_i}/⟨p^{d₀⋯d_{i−1}}⟩`, then `CRT(S₀, …, S_{T−1})` is one of
`ℤ*_m/⟨p⟩`. -/
theorem lemma1_reps (hcop : Pairwise fun i j => (m i).Coprime (m j)) {T : ℕ}
    (p : (ZMod (prodM m T))ˣ) (S : (i : ℕ) → Set (ZMod (m i))ˣ)
    (hS : ∀ i (hi : i < T), IsReps (zpowers (unitsMap (m_dvd_prodM hi) p ^ prefixOrd p i)) (S i)) :
    IsReps (zpowers p) (crtSet S T) := by
  suffices h : ∀ t (ht : t ≤ T), IsReps (zpowers (unitsMap (prodM_dvd ht) p)) (crtSet S t) by
    have := h T le_rfl
    rwa [unitsMap_self, MonoidHom.id_apply] at this
  intro t
  induction t with
  | zero =>
    intro ht x
    have : Subsingleton (ZMod (prodM m 0))ˣ := by
      have : prodM m 0 = 1 := by simp [prodM]
      rw [this]; infer_instance
    refine ⟨1, ⟨fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩, fun y _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (1⁻¹ * x) 1]
    exact one_mem _
  | succ t ih =>
    intro ht
    have hlt : t < T := ht
    have step := (lemma1_step (prodM_succ m t) (coprime_prodM hcop t) p (prodM_dvd ht)
      (prodM_dvd hlt.le) (m_dvd_prodM hlt) (prodM_dvd (Nat.le_succ t))
      (m_dvd_prodM (Nat.lt_succ_self t))).2 (crtSet S t) (S t) (ih hlt.le)
      (by rw [lemma1_order hcop p t hlt.le]; exact hS t hlt)
    convert step using 1
    ext x
    simp only [crtSet, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨fun i hi => ?_, hx t (Nat.lt_succ_self t)⟩
      have := hx i (Nat.lt_succ_of_lt hi)
      rwa [← MonoidHom.comp_apply, unitsMap_comp]
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have := h1 i hi
        rwa [← MonoidHom.comp_apply, unitsMap_comp] at this
      · exact h2

end Bootstrapping

end FheSchemes
