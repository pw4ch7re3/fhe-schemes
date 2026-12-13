/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Centered
import Mathlib

/-!
# RNS representation and fast basis conversion ([CHKKS19, §2.2, §2.3])

[CHKKS19, §2.2]: for a basis `C = {q₀, …, q_{ℓ−1}}` with product `Q`, `[a]_C = ([a]_{q_j})_j`
is the RNS representation of `a ∈ ℤ_Q` (a ring isomorphism by the CRT, `ZMod.prodEquivPi` in
Mathlib).

[CHKKS19, §2.3] (fast basis conversion, after Bajard et al.):
`Conv_{C→B}([a]_C) = (Σ_j [a^{(j)}·q̂_j⁻¹]_{q_j}·q̂_j (mod p_i))_i` with `q̂_j = ∏_{j'≠j} q_{j'}`,
and "`Σ_j [a^{(j)}·q̂_j⁻¹]_{q_j}·q̂_j = a + Q·e` for some small `e ∈ ℤ` satisfying
`|a + Q·e| ≤ (ℓ/2)·Q`". This is `convZ_spec`, with `[·]_{q_j}` the centered representative.
-/

namespace FheSchemes.RNS

open Finset Function

variable {ℓ k : ℕ}

/-- `q̂_j = ∏_{j' ≠ j} q_{j'}`. -/
def qHat (q : Fin ℓ → ℕ) (j : Fin ℓ) : ℕ := ∏ j' ∈ univ.erase j, q j'

/-- **Definition** (RNS representation `[a]_C`, [CHKKS19, §2.2]). -/
def toRNS (q : Fin ℓ → ℕ) (a : ℤ) : ∀ j, ZMod (q j) := fun j => (a : ZMod (q j))

/-- **Algorithm** (the integer `Σ_j [a^{(j)}·q̂_j⁻¹]_{q_j}·q̂_j` of [CHKKS19, §2.3]). -/
def convZ (q : Fin ℓ → ℕ) (r : ∀ j, ZMod (q j)) : ℤ :=
  ∑ j, centered (r j * ((qHat q j : ZMod (q j)))⁻¹) * (qHat q j : ℤ)

/-- **Algorithm** (fast basis conversion `Conv_{C→B}`, [CHKKS19, §2.3]). -/
def conv (q : Fin ℓ → ℕ) (p : Fin k → ℕ) (r : ∀ j, ZMod (q j)) : ∀ i, ZMod (p i) :=
  toRNS p (convZ q r)

lemma mul_qHat (q : Fin ℓ → ℕ) (j : Fin ℓ) : q j * qHat q j = ∏ j, q j :=
  Finset.mul_prod_erase _ _ (mem_univ j)

lemma coprime_qHat {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on q)) (j : Fin ℓ) :
    Nat.Coprime (qHat q j) (q j) :=
  Nat.Coprime.prod_left fun _ hj' => hcop (mem_erase.1 hj').1

/-- **Theorem** ([CHKKS19, §2.3]). `convZ q [a]_C = a + Q·e` with `|a + Q·e| ≤ (ℓ/2)·Q`. -/
theorem convZ_spec {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ j, 0 < q j)
    (a : ℤ) :
    ((∏ j, q j : ℕ) : ℤ) ∣ convZ q (toRNS q a) - a ∧
      2 * |convZ q (toRNS q a)| ≤ ℓ * ((∏ j, q j : ℕ) : ℤ) := by
  constructor
  · push_cast
    refine Finset.prod_dvd_of_coprime (fun j _ j' _ hjj' => ?_) fun j _ => ?_
    · exact Nat.isCoprime_iff_coprime.2 (hcop hjj')
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, convZ]
    push_cast
    rw [Finset.sum_eq_single j]
    · have hu := ZMod.coe_mul_inv_eq_one _ (coprime_qHat hcop j)
      rw [centered_cast, toRNS, mul_assoc, mul_comm _ ((qHat q j : ℕ) : ZMod (q j)), hu,
        mul_one, sub_self]
    · intro j' _ hj'
      have : ((qHat q j' : ℕ) : ZMod (q j)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨Ne.symm hj', mem_univ _⟩)
      rw [this, mul_zero]
    · exact fun h => absurd (mem_univ j) h
  · have hterm : ∀ j, 2 * |centered (toRNS q a j * ((qHat q j : ZMod (q j)))⁻¹) *
        (qHat q j : ℤ)| ≤ ((∏ j, q j : ℕ) : ℤ) := fun j => by
      have : NeZero (q j) := ⟨(hq j).ne'⟩
      have h1 := natAbs_centered_le (toRNS q a j * ((qHat q j : ZMod (q j)))⁻¹)
      rw [abs_mul, Nat.abs_cast, ← mul_assoc, ← mul_qHat q j]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Int.abs_eq_natAbs]; omega
    calc 2 * |convZ q (toRNS q a)|
        ≤ 2 * ∑ j, |centered (toRNS q a j * ((qHat q j : ZMod (q j)))⁻¹) * (qHat q j : ℤ)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ j, 2 * |centered (toRNS q a j * ((qHat q j : ZMod (q j)))⁻¹) * (qHat q j : ℤ)| :=
          mul_sum _ _ _
      _ ≤ ∑ _j : Fin ℓ, ((∏ j, q j : ℕ) : ℤ) := sum_le_sum fun j _ => hterm j
      _ = ℓ * ((∏ j, q j : ℕ) : ℤ) := by simp

/-- **Theorem** ([CHKKS19, §2.3]). `Conv` is exact modulo each `q_j`: for any residue vector
`r`, `convZ q r ≡ r_j (mod q_j)`. -/
theorem convZ_cast {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on q)) (r : ∀ j, ZMod (q j))
    (j : Fin ℓ) : (convZ q r : ZMod (q j)) = r j := by
  rw [convZ]
  push_cast
  rw [Finset.sum_eq_single j]
  · have hu := ZMod.coe_mul_inv_eq_one _ (coprime_qHat hcop j)
    rw [centered_cast, mul_assoc, mul_comm _ ((qHat q j : ℕ) : ZMod (q j)), hu, mul_one]
  · intro j' _ hj'
    have : ((qHat q j' : ℕ) : ZMod (q j)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨Ne.symm hj', mem_univ _⟩)
    rw [this, mul_zero]
  · exact fun h => absurd (mem_univ j) h

/-- **Theorem** ([CHKKS19, §2.3]). For any residue vector `r`, `|convZ q r| ≤ (ℓ/2)·Q`. -/
theorem two_mul_abs_convZ_le {q : Fin ℓ → ℕ} (hq : ∀ j, 0 < q j) (r : ∀ j, ZMod (q j)) :
    2 * |convZ q r| ≤ ℓ * ((∏ j, q j : ℕ) : ℤ) := by
  have hterm : ∀ j, 2 * |centered (r j * ((qHat q j : ZMod (q j)))⁻¹) *
      (qHat q j : ℤ)| ≤ ((∏ j, q j : ℕ) : ℤ) := fun j => by
    have : NeZero (q j) := ⟨(hq j).ne'⟩
    have h1 := natAbs_centered_le (r j * ((qHat q j : ZMod (q j)))⁻¹)
    rw [abs_mul, Nat.abs_cast, ← mul_assoc, ← mul_qHat q j]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Int.abs_eq_natAbs]; omega
  calc 2 * |convZ q r|
      ≤ 2 * ∑ j, |centered (r j * ((qHat q j : ZMod (q j)))⁻¹) * (qHat q j : ℤ)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ j, 2 * |centered (r j * ((qHat q j : ZMod (q j)))⁻¹) * (qHat q j : ℤ)| :=
        mul_sum _ _ _
    _ ≤ ∑ _j : Fin ℓ, ((∏ j, q j : ℕ) : ℤ) := sum_le_sum fun j _ => hterm j
    _ = ℓ * ((∏ j, q j : ℕ) : ℤ) := by simp

/-- `[a]_C` depends only on `a` modulo `Q`. -/
lemma toRNS_eq_of_dvd {q : Fin ℓ → ℕ} {a b : ℤ} (h : ((∏ j, q j : ℕ) : ℤ) ∣ a - b) :
    toRNS q a = toRNS q b := by
  funext j
  rw [toRNS, toRNS, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (by exact_mod_cast Finset.dvd_prod_of_mem q (mem_univ j) : (q j : ℤ) ∣ _).trans h

end FheSchemes.RNS
