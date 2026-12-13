/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Multiples of `p` that are close to multiples of `p'`

How many `q ∈ [0, N)` make `q·p` lie within `B` of a multiple of `p'`? Write `g = gcd(p, p')`,
`p = g·a`, `p' = g·m` with `gcd(a, m) = 1`. Then `|q·p − t·p'| = g·|q·a − t·m|`, so `q·a` is
congruent mod `m` to one of the `≤ 2⌊B/g⌋ + 1` integers `k` with `g·|k| < B`, and for each `k`
the solutions `q` form one residue class mod `m`.

* `card_pairwise_modEq_le`: `≤ (N − 1)/m + 1` elements of `[0, N)` in one residue class mod `m`;
* `card_near_le`: `#{q < N : ∃ t, |q·p − t·p'| < B} ≤ (2⌊B/g⌋ + 1)·((N − 1)/m + 1)`.
-/

namespace FheSchemes.NearMultiples

open Finset
open scoped Classical

/-- Elements of `[0, N)` that are pairwise congruent mod `m` number at most `(N − 1)/m + 1`. -/
lemma card_pairwise_modEq_le {N m : ℕ} (hm : 0 < m) (S : Finset (Fin N))
    (hS : ∀ x ∈ S, ∀ y ∈ S, (m : ℤ) ∣ (x : ℤ) - y) : S.card ≤ (N - 1) / m + 1 := by
  have hinj : Set.InjOn (fun x : Fin N => (x : ℕ) / m) S := by
    intro x hx y hy hxy
    simp only at hxy
    have hd := hS x hx y hy
    have hx' := Nat.div_add_mod (x : ℕ) m
    have hy' := Nat.div_add_mod (y : ℕ) m
    have hmod : (x : ℕ) % m = (y : ℕ) % m := by
      have : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD m] := (Int.ModEq.symm (Int.modEq_iff_dvd.mpr
        (by simpa using hd)))
      exact Int.natCast_modEq_iff.mp this
    apply Fin.ext
    rw [← hx', ← hy', hxy, hmod]
  have himg : S.image (fun x : Fin N => (x : ℕ) / m) ⊆ range ((N - 1) / m + 1) := by
    intro k hk
    simp only [mem_image] at hk
    obtain ⟨x, -, rfl⟩ := hk
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  calc S.card = (S.image _).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := (card_le_card himg).trans (by simp)

/-- **Counting near-multiples**: with `g = gcd(p, p')` and `m = p'/g`,
`#{q < N : ∃ t, |q·p − t·p'| < B} ≤ (2⌊B/g⌋ + 1)·((N − 1)/m + 1)`. -/
theorem card_near_le {N p p' : ℕ} (B : ℕ) (hp : 0 < p) (hp' : 0 < p') :
    (univ.filter fun q : Fin N => ∃ t : ℤ, |(q : ℤ) * p - t * p'| < B).card ≤
      (2 * (B / Nat.gcd p p') + 1) * ((N - 1) / (p' / Nat.gcd p p') + 1) := by
  set g := Nat.gcd p p' with hg
  set a := p / g
  set m := p' / g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have hpa : p = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p p')).symm
  have hpm : p' = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p p')).symm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hpm; omega
    · exact h
  have hcop : IsCoprime (m : ℤ) (a : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime a m := Nat.coprime_div_gcd_div_gcd hg0
    simpa [Int.gcd_natCast_natCast] using this.symm
  set K := B / g
  let Kset : Finset ℤ := Icc (-(K : ℤ)) K
  have hcardK : Kset.card = 2 * K + 1 := by
    simp only [Kset, Int.card_Icc]; omega
  have hsub : (univ.filter fun q : Fin N => ∃ t : ℤ, |(q : ℤ) * p - t * p'| < B) ⊆
      Kset.biUnion fun k => univ.filter fun q : Fin N => (m : ℤ) ∣ (q : ℤ) * a - k := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    obtain ⟨t, ht⟩ := hq
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨(q : ℤ) * a - t * m, ?_, ⟨t, by ring⟩⟩
    have he : (q : ℤ) * p - t * p' = g * ((q : ℤ) * a - t * m) := by
      rw [hpa, hpm]; push_cast; ring
    rw [he, abs_mul, Nat.abs_cast] at ht
    have hK : |(q : ℤ) * a - t * m| ≤ K := by
      have : |(q : ℤ) * a - t * m| * g ≤ B := by linarith
      have h2 := (Int.le_ediv_iff_mul_le (by exact_mod_cast hg0)).mpr this
      simpa [K] using h2
    simp only [Kset, mem_Icc]
    exact abs_le.mp hK
  have hclass : ∀ k : ℤ, (univ.filter fun q : Fin N => (m : ℤ) ∣ (q : ℤ) * a - k).card ≤
      (N - 1) / m + 1 := by
    intro k
    refine card_pairwise_modEq_le hm0 _ fun x hx y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hx hy
    have : (m : ℤ) ∣ ((x : ℤ) - y) * a := by
      have := dvd_sub hx hy; rw [show (x : ℤ) * a - k - ((y : ℤ) * a - k) = ((x : ℤ) - y) * a
        by ring] at this; exact this
    exact hcop.dvd_of_dvd_mul_right this
  calc _ ≤ (Kset.biUnion fun k => univ.filter fun q : Fin N => (m : ℤ) ∣ (q : ℤ) * a - k).card :=
        card_le_card hsub
    _ ≤ ∑ k ∈ Kset, (univ.filter fun q : Fin N => (m : ℤ) ∣ (q : ℤ) * a - k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ Kset, ((N - 1) / m + 1) := sum_le_sum fun k _ => hclass k
    _ = _ := by rw [sum_const, hcardK, smul_eq_mul]

end FheSchemes.NearMultiples
