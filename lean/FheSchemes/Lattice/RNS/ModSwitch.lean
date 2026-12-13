/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.RNS

/-!
# Approximate modulus raising and reduction ([CHKKS19, §3.2, Algorithms 1, 2])

Bases `B = {p₀, …, p_{k−1}}` (product `P`) and `C = {q₀, …, q_{ℓ−1}}` (product `Q`); an RNS
representation with respect to `D = B ∪ C` is a pair (`B`-part, `C`-part).

* `modUp` ([CHKKS19, Algorithm 1]): `ModUp_{C→D}([a]_C) = (Conv_{C→B}([a]_C), [a]_C)`, "the RNS
  representation of `ã := a + Q·e` with respect to the basis `D`" with `|ã| ≤ (ℓ/2)·Q`
  (`modUp_spec`).
* `modDown` ([CHKKS19, Algorithm 2]): `b^{(j)} = P⁻¹·(b̃^{(k+j)} − ã^{(j)}) (mod q_j)` with
  `[ã]_C = Conv_{B→C}([b̃]_B)`; the output is `[b]_C` for `b = P⁻¹·(b̃ − ã)`, where
  `ã ≡ b̃ (mod P)` and `|ã| ≤ (k/2)·P`, so `b ≈ P⁻¹·b̃` (`modDown_spec`).
-/

namespace FheSchemes.RNS

open Finset Function

variable {k ℓ : ℕ}

/-- **Algorithm** (approximate modulus raising `ModUp_{C→D}`, [CHKKS19, Algorithm 1]). -/
def modUp (q : Fin ℓ → ℕ) (p : Fin k → ℕ) (r : ∀ j, ZMod (q j)) :
    (∀ i, ZMod (p i)) × (∀ j, ZMod (q j)) :=
  (conv q p r, r)

/-- **Theorem** ([CHKKS19, §3.2], correctness of `ModUp`). -/
theorem modUp_spec {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on q)) (hq : ∀ j, 0 < q j)
    (p : Fin k → ℕ) (a : ℤ) :
    ∃ e : ℤ, modUp q p (toRNS q a)
        = (toRNS p (a + (∏ j, q j : ℕ) * e), toRNS q (a + (∏ j, q j : ℕ) * e)) ∧
      2 * |a + (∏ j, q j : ℕ) * e| ≤ ℓ * ((∏ j, q j : ℕ) : ℤ) := by
  obtain ⟨⟨e, he⟩, hb⟩ := convZ_spec hcop hq a
  have hs : convZ q (toRNS q a) = a + (∏ j, q j : ℕ) * e := by linear_combination he
  refine ⟨e, ?_, hs ▸ hb⟩
  rw [modUp, conv, hs, toRNS_eq_of_dvd (q := q) (a := a + _) (b := a) ⟨e, by ring⟩]

/-- **Algorithm** (approximate modulus reduction `ModDown_{D→C}`, [CHKKS19, Algorithm 2]). -/
def modDown (p : Fin k → ℕ) (q : Fin ℓ → ℕ) (r : (∀ i, ZMod (p i)) × (∀ j, ZMod (q j))) :
    ∀ j, ZMod (q j) :=
  fun j => ((∏ i, p i : ℕ) : ZMod (q j))⁻¹ * (r.2 j - (convZ p r.1 : ZMod (q j)))

/-- **Theorem** ([CHKKS19, §3.2], correctness of `ModDown`). -/
theorem modDown_spec {p : Fin k → ℕ} {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on p))
    (hp : ∀ i, 0 < p i) (hpq : ∀ i j, Nat.Coprime (p i) (q j)) (b : ℤ) :
    ∃ a : ℤ, ((∏ i, p i : ℕ) : ℤ) ∣ b - a ∧ 2 * |a| ≤ k * ((∏ i, p i : ℕ) : ℤ) ∧
      modDown p q (toRNS p b, toRNS q b) = toRNS q ((b - a) / (∏ i, p i : ℕ)) := by
  obtain ⟨hdvd, hb⟩ := convZ_spec hcop hp b
  set a := convZ p (toRNS p b)
  have hdvd' : ((∏ i, p i : ℕ) : ℤ) ∣ b - a := by
    rw [← dvd_neg, neg_sub]; exact hdvd
  refine ⟨a, hdvd', hb, funext fun j => ?_⟩
  obtain ⟨c, hc⟩ := hdvd'
  have hP0 : ((∏ i, p i : ℕ) : ℤ) ≠ 0 := by
    have : 0 < ∏ i, p i := Finset.prod_pos fun i _ => hp i
    exact_mod_cast this.ne'
  have hu := ZMod.coe_mul_inv_eq_one (n := q j) (∏ i, p i)
    (Nat.Coprime.prod_left fun i _ => hpq i j)
  simp only [modDown, toRNS]
  rw [← Int.cast_sub, hc, Int.mul_ediv_cancel_left _ hP0]
  push_cast
  rw [mul_comm ((∏ i, p i : ℕ) : ZMod (q j)) _] at hu
  push_cast at hu
  rw [← mul_assoc, hu, one_mul]

/-- **Definition** (the integer that `ModDown` computes, [CHKKS19, Algorithm 2]):
`b ↦ P⁻¹·(b − ã)` with `ã = Conv_{B→C}([b]_B)` taken as the integer `convZ p [b]_B`. -/
def modDownZ (p : Fin k → ℕ) (b : ℤ) : ℤ := (b - convZ p (toRNS p b)) / (∏ i, p i : ℕ)

/-- **Theorem** ([CHKKS19, §3.2]). `P·modDownZ(b) = b − ã` exactly, with `|ã| ≤ (k/2)·P`. -/
theorem modDownZ_spec {p : Fin k → ℕ} (hcop : Pairwise (Nat.Coprime on p)) (hp : ∀ i, 0 < p i)
    (b : ℤ) :
    ((∏ i, p i : ℕ) : ℤ) * modDownZ p b = b - convZ p (toRNS p b) ∧
      2 * |convZ p (toRNS p b)| ≤ k * ((∏ i, p i : ℕ) : ℤ) := by
  obtain ⟨hdvd, hb⟩ := convZ_spec hcop hp b
  refine ⟨?_, hb⟩
  rw [modDownZ, Int.mul_ediv_cancel']
  rw [← dvd_neg, neg_sub]; exact hdvd

/-- **Theorem** ([CHKKS19, Algorithm 2]). The RNS algorithm `ModDown` outputs the residues of
the integer `modDownZ p b`. -/
theorem modDown_eq_toRNS {p : Fin k → ℕ} {q : Fin ℓ → ℕ} (hcop : Pairwise (Nat.Coprime on p))
    (hp : ∀ i, 0 < p i) (hpq : ∀ i j, Nat.Coprime (p i) (q j)) (b : ℤ) :
    modDown p q (toRNS p b, toRNS q b) = toRNS q (modDownZ p b) := by
  have hP := (modDownZ_spec hcop hp b).1
  funext j
  have hu := ZMod.coe_mul_inv_eq_one (n := q j) (∏ i, p i)
    (Nat.Coprime.prod_left fun i _ => hpq i j)
  have hc := congrArg (fun z : ℤ => (z : ZMod (q j))) hP
  push_cast at hc hu
  simp only [modDown, toRNS]
  rw [← hc, ← mul_assoc]
  push_cast
  rw [mul_comm _ (∏ i, (p i : ZMod (q j))), hu, one_mul]

end FheSchemes.RNS
