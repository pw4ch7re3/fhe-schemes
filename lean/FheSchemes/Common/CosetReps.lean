/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Coset representatives and the Chinese remainder theorem for unit groups

Group-theoretic core of [GV23, §5.1, Lemma 1] (= [HS15, Lemma 4.1] (Bootstrapping for HElib, J. Cryptology 2021; GV23 ref. [30])):

* `IsReps H S`: `S` is a complete system of representatives of `G/H` (every `x` lies in
  `sH` for exactly one `s ∈ S`).
* `orderOf_prod_mk`: in `A × B`, `ord(a, b) = ord(a) · ord(b^{ord a})`.
* `isReps_prod`: if `S_A` represents `A/⟨a⟩` and `S_B` represents `B/⟨b^{ord a}⟩`, then
  `S_A × S_B` represents `(A × B)/⟨(a, b)⟩`.
* `unitsCRT`: `ℤ*_{m₁m₂} → ℤ*_{m₁} × ℤ*_{m₂}` (reduction modulo both factors) is bijective for
  coprime `m₁, m₂`.
-/

namespace FheSchemes

open Subgroup

/-- **Definition.** `S` is a complete system of representatives of `G/H`. -/
def IsReps {G : Type*} [Group G] (H : Subgroup G) (S : Set G) : Prop :=
  ∀ x : G, ∃! s, s ∈ S ∧ s⁻¹ * x ∈ H

variable {A B : Type*} [Group A] [Group B]

/-- `ord(a, b) = ord(a) · ord(b^{ord a})` in a product of finite groups. -/
theorem orderOf_prod_mk [Finite A] [Finite B] (a : A) (b : B) :
    orderOf (a, b) = orderOf a * orderOf (b ^ orderOf a) := by
  rw [Prod.orderOf_mk, orderOf_pow' b (orderOf_pos a).ne', Nat.lcm, Nat.gcd_comm,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]

/-- **Lemma.** If `S_A` represents `A/⟨a⟩` and `S_B` represents `B/⟨b^{ord a}⟩`, then
`S_A × S_B` represents `(A × B)/⟨(a, b)⟩`. -/
theorem isReps_prod [Finite A] {a : A} {b : B} {SA : Set A} {SB : Set B}
    (hA : IsReps (zpowers a) SA) (hB : IsReps (zpowers (b ^ orderOf a)) SB) :
    IsReps (zpowers (a, b)) (SA ×ˢ SB) := by
  intro x
  obtain ⟨sa, ⟨hsa, hia⟩, husa⟩ := hA x.1
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hia
  obtain ⟨sb, ⟨hsb, hjb⟩, husb⟩ := hB (x.2 * b ^ (-i))
  obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hjb
  set D := orderOf a
  refine ⟨(sa, sb), ⟨⟨hsa, hsb⟩, ?_⟩, ?_⟩
  · refine mem_zpowers_iff.2 ⟨i + D * j, ?_⟩
    ext
    · simp only [Prod.pow_fst, Prod.fst_mul, Prod.fst_inv]
      rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one, hi]
    · simp only [Prod.pow_snd, Prod.snd_mul, Prod.snd_inv]
      rw [← zpow_natCast, ← zpow_mul] at hj
      have : sb⁻¹ * x.2 = sb⁻¹ * (x.2 * b ^ (-i)) * b ^ i := by
        rw [mul_assoc, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      rw [this, ← hj, ← zpow_add, add_comm]
  · rintro ⟨sa', sb'⟩ ⟨⟨hsa', hsb'⟩, hmem⟩
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hmem
    have h1 : sa'⁻¹ * x.1 = a ^ n := by
      have := congrArg Prod.fst hn
      simpa using this.symm
    have h2 : sb'⁻¹ * x.2 = b ^ n := by
      have := congrArg Prod.snd hn
      simpa using this.symm
    have hsa'eq : sa' = sa := husa sa' ⟨hsa', h1 ▸ zpow_mem (mem_zpowers a) n⟩
    subst hsa'eq
    -- `a^{n − i} = 1`, so `D ∣ n − i`.
    have hD : (D : ℤ) ∣ n - i := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, ← h1, hi, mul_inv_cancel]
    obtain ⟨c, hc⟩ := hD
    have hsb'eq : sb' = sb := by
      refine husb sb' ⟨hsb', mem_zpowers_iff.2 ⟨c, ?_⟩⟩
      rw [← mul_assoc, h2, ← zpow_natCast, ← zpow_mul, ← hc, ← zpow_add, sub_eq_add_neg]
    rw [hsb'eq]

/-- **Lemma** (Chinese remainder theorem for units). For coprime `m₁, m₂`, reduction
`ℤ*_{m₁m₂} → ℤ*_{m₁} × ℤ*_{m₂}` is bijective. -/
theorem unitsCRT_bijective {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂) :
    Function.Bijective
      ((ZMod.unitsMap (dvd_mul_right m₁ m₂)).prod (ZMod.unitsMap (dvd_mul_left m₂ m₁))) := by
  have hinj : Function.Injective
      ((ZMod.unitsMap (dvd_mul_right m₁ m₂)).prod (ZMod.unitsMap (dvd_mul_left m₂ m₁))) := by
    intro x y hxy
    have h1 := congrArg (fun z => ((z.1 : (ZMod m₁)ˣ) : ZMod m₁)) hxy
    have h2 := congrArg (fun z => ((z.2 : (ZMod m₂)ˣ) : ZMod m₂)) hxy
    simp only [MonoidHom.prod_apply, ZMod.unitsMap_val, ZMod.cast_eq_val] at h1 h2
    rw [ZMod.natCast_eq_natCast_iff] at h1 h2
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩
    apply Units.ext
    have : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    rw [← ZMod.natCast_zmod_val (x : ZMod (m₁ * m₂)), ← ZMod.natCast_zmod_val (y : ZMod (m₁ * m₂)),
      ZMod.natCast_eq_natCast_iff]
    exact hmod
  refine ⟨hinj, ?_⟩
  have : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩ |>.2
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, Nat.totient_mul h]

end FheSchemes
