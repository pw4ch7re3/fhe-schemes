/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Bootstrapping.CoeffSelect
import FheSchemes.Lattice.Bootstrapping.PowTwoHypercube

/-!
# The optimized coefficient-to-slot map for power-of-two cyclotomics ([GV23, §5.2, Eq. (22)])

After coefficient selection the plaintext is `α = Σ_{j<ℓ} α_{dj} x^{dj}` (`n = ℓ·d`). [GV23,
§5.2] maps it back to the slots as

  `α ↦ Σ_{h ∈ S} κ_h · τ_h(α)`                                                   (22)

with constants `κ_h` "computed by solving a system of linear equations based on `ℓ` independent
input-output pairs"; Lemma 2 says that system is consistent.

A slot of `R_{p^e} = ℤ_{p^e}[x]/(x^n+1)` is a ring map `ev : R_{p^e} → E` with `ev(x) = ω`, a
primitive `m`-th root of unity in the slot ring `E` (`ev = lift φ ω`, `φ : ℤ_{p^e} → E`). Then
`ev(τ_t(α)) = α(ω^t)` (`ev_autR_ofCoeffs`), and with the slot values `κ_h ↦ c_h ∈ E` from
`lemma2_consistent` (for the right-hand side `b`):

* `eq22_slot` (**[GV23, Eq. (22), Lemma 2]**): `Σ_h c_h · ev(τ_h(α)) = Σ_j φ(α_{dj}) b_j`.
  For `b = (1, 0, …, 0)` the slot holds `α_0`; in general the unit vector `b = e_i` puts
  `α_{di}` in the slot, which is the functionality of the inverse of Eq. (20).
-/

open Polynomial

namespace FheSchemes

namespace Bootstrapping

open NegacyclicRing ZMod

variable {R E : Type*} [CommRing R] [CommRing E] {N : ℕ}

/-- `ev(τ_t(α)) = α(ω^t)` for the slot map `ev = lift φ ω`. -/
theorem ev_autR_ofCoeffs (φ : R →+* E) (ω : E)
    (hω : eval₂ φ ω (negacyclicPoly R N) = 0) (t : ℕ) (ht : Odd t) (v : Fin N → R) :
    AdjoinRoot.lift φ ω hω (autR t ht (ofCoeffs v)) = ∑ m : Fin N, φ (v m) * (ω ^ t) ^ (m : ℕ) := by
  rw [ofCoeffs_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, autR_of, map_pow, autR_root, map_mul, map_pow, map_pow, AdjoinRoot.lift_of,
    AdjoinRoot.lift_root, ← pow_mul]

variable {k : ℕ}

/-- The representative `h_i ∈ {0, …, m−1}` of the `i`-th element of `S`; it is odd. -/
def slotExp (g1 g2 : (ZMod (2 ^ k))ˣ) (ℓ : ℕ) (i : Fin (2 * (ℓ / 2))) : ℕ :=
  (hyp g1 g2 (hypIdx ℓ i) : ZMod (2 ^ k)).val

lemma slotExp_odd (hk : 1 ≤ k) (g1 g2 : (ZMod (2 ^ k))ˣ) (ℓ : ℕ) (i : Fin (2 * (ℓ / 2))) :
    Odd (slotExp g1 g2 ℓ i) := by
  have h := val_coe_unit_coprime (hyp g1 g2 (hypIdx ℓ i))
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have : 2 ∣ Nat.gcd (slotExp g1 g2 ℓ i) (2 ^ k) :=
    Nat.dvd_gcd h2 (dvd_pow_self 2 (by omega))
  rw [slotExp, h] at this
  omega

/-- `d = ord_m(p)` is a power of two dividing `2^{k−1}`. -/
lemma IsHypercube.orderOf_eq {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) : ∃ j, orderOf p = 2 ^ j := by
  have hd : orderOf p ∣ 2 ^ (k - 1) := ⟨ℓ, by rw [← hH.card, mul_comm]⟩
  obtain ⟨j, -, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨j, h⟩

/-- With at least two slots, `ℓ` is even (`ℓ·d = 2^{k−1}`), so `S` has `2·(ℓ/2) = ℓ` elements. -/
lemma IsHypercube.two_mul_half {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (hℓ : 2 ≤ ℓ) : 2 * (ℓ / 2) = ℓ := by
  obtain ⟨j, hdj⟩ := hH.orderOf_eq
  have h1 := hH.card
  rw [hdj] at h1
  have hj : j + 1 ≤ k - 1 := by
    have : 2 ^ (j + 1) ≤ 2 ^ (k - 1) := by
      rw [← h1, pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ hℓ
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2 - j) * 2 ^ j := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [h2] at h1
  have := Nat.eq_of_mul_eq_mul_right (by positivity) h1
  omega

/-- The index `m/d` of a coefficient `α_m` with `m < N = ℓ·d` lies below `2·(ℓ/2) = ℓ`. -/
lemma IsHypercube.div_lt {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (hℓ : 2 ≤ ℓ) {N : ℕ} (hN : N = 2 ^ (k - 1)) (m : Fin N) :
    (m : ℕ) / orderOf p < 2 * (ℓ / 2) := by
  obtain ⟨j, hdj⟩ := hH.orderOf_eq
  rw [hH.two_mul_half hℓ, Nat.div_lt_iff_lt_mul (by rw [hdj]; positivity), hH.card, ← hN]
  exact m.2

/-- **Theorem** ([GV23, §5.2, Eq. (22) and Lemma 2]). Let `α = Σ_j α_{dj} x^{dj}` (only the
coefficients with `d ∣ j` are non-zero, `d = ord_m(p)`, `n = N = ℓ·d`), let `ev = lift φ ω` be
a slot, and let `c` solve the system of `lemma2_consistent` for `ω` and the right-hand side `b`.
Then the slot of `Σ_h κ_h τ_h(α)` is `Σ_j φ(α_{dj}) b_j`. -/
theorem eq22_slot {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (hℓ : 2 ≤ ℓ) (hN : N = 2 ^ (k - 1))
    (φ : R →+* E) (ω : E) (hω : eval₂ φ ω (negacyclicPoly R N) = 0)
    (b c : Fin (2 * (ℓ / 2)) → E)
    (hc : ∀ j : Fin (2 * (ℓ / 2)), ∑ i, c i * nodes ω p g1 g2 ℓ i ^ (j : ℕ) = b j)
    (v : Fin N → R) (hv : ∀ m : Fin N, ¬ orderOf p ∣ (m : ℕ) → v m = 0) :
    ∑ i, c i * AdjoinRoot.lift φ ω hω
        (autR (slotExp g1 g2 ℓ i) (slotExp_odd (by omega) g1 g2 ℓ i) (ofCoeffs v)) =
      ∑ m : Fin N, if orderOf p ∣ (m : ℕ) then
        φ (v m) * b ⟨(m : ℕ) / orderOf p, hH.div_lt hℓ hN m⟩ else 0 := by
  simp_rw [ev_autR_ofCoeffs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hdm
  · obtain ⟨q, hq⟩ := hdm
    rw [← hc ⟨(m : ℕ) / orderOf p, hH.div_lt hℓ hN m⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : 0 < orderOf p := by obtain ⟨j, hdj⟩ := hH.orderOf_eq; rw [hdj]; positivity
    simp only [nodes, slotExp]
    rw [hq, Nat.mul_div_cancel_left _ hd, ← pow_mul, ← mul_assoc]
    ring
  · rw [hv m hdm, map_zero]
    simp

end Bootstrapping

end FheSchemes
