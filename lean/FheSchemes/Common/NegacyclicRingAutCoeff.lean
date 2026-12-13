/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMul
import FheSchemes.Common.NegacyclicRingAut

/-!
# Coefficients of `κ_t : x ↦ x^t` on `R[X]/(X^N + 1)`, any coefficient ring

`x^{tj} = ±x^{tj mod N}` (`X^N = −1`), so `κ_t` permutes the coefficients up to sign when
`gcd(t, N) = 1`:

* `autR_ofCoeffs`: `κ_t(Σ_j v_j x^j) = Σ_j ε_j v_j x^{σ(j)}`, `σ(j) = tj mod N`,
  `ε_j = ±1`;
* `coeff_autR`: `coeff (κ_t x) (σ j) = ε_j · coeff x j`;
* `Rq.infNorm_autR_le`: `‖κ_t(x)‖_∞ ≤ ‖x‖_∞` in `R_q`.

These are the facts behind homomorphic automorphisms on BGV ciphertexts ([GV23, §2.4]).
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

/-- The sign `ε` with `x^k = ε · x^{k mod N}`. -/
def autSign (N k : ℕ) : ℤ := if k % (2 * N) < N then 1 else -1

/-- `x^k = ε_k · x^{k mod N}`. -/
lemma root_pow_eq_sign (k : ℕ) :
    AdjoinRoot.root (negacyclicPoly R N) ^ k =
      ((autSign N k : ℤ) : NegacyclicRing R N) * AdjoinRoot.root _ ^ (k % N) := by
  have hN := NeZero.pos N
  have h2N : AdjoinRoot.root (negacyclicPoly R N) ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul, root_pow_N]; simp
  conv_lhs => rw [← Nat.div_add_mod k (2 * N), pow_add, pow_mul, h2N, one_pow, one_mul]
  have hmod : k % N = k % (2 * N) % N := (Nat.mod_mod_of_dvd k (dvd_mul_left N 2)).symm
  rw [hmod, autSign]
  set r := k % (2 * N) with hr
  have hr2 : r < 2 * N := Nat.mod_lt _ (by omega)
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]; simp
  · have : r = N + r % N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    conv_lhs => rw [this, pow_add, root_pow_N]
    simp

/-- `σ_t(j) = tj mod N`. -/
def autIdx (N t : ℕ) [NeZero N] (j : Fin N) : Fin N := ⟨t * j % N, Nat.mod_lt _ (NeZero.pos N)⟩

lemma autIdx_injective {t : ℕ} (hcop : t.Coprime N) : Function.Injective (autIdx N t) := by
  intro i j h
  have h' : t * i % N = t * j % N := congrArg Fin.val h
  have : (i : ℕ) % N = (j : ℕ) % N := Nat.ModEq.cancel_left_of_coprime
    (by rw [Nat.gcd_comm]; exact hcop) h'
  rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact Fin.ext this

lemma autIdx_bijective {t : ℕ} (hcop : t.Coprime N) : Function.Bijective (autIdx N t) :=
  (Finite.injective_iff_bijective).1 (autIdx_injective hcop)

/-- `κ_t(Σ_j v_j x^j) = Σ_j ε_j v_j x^{σ(j)}`. -/
theorem autR_ofCoeffs (t : ℕ) (ht : Odd t) (v : Fin N → R) :
    autR t ht (ofCoeffs v) = ∑ j : Fin N, AdjoinRoot.of _ (v j) *
      (((autSign N (t * j) : ℤ) : NegacyclicRing R N) *
        AdjoinRoot.root _ ^ (autIdx N t j : ℕ)) := by
  rw [ofCoeffs_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, autR_of, map_pow, autR_root, ← pow_mul, root_pow_eq_sign]
  rfl

/-- **Lemma.** For `gcd(t, N) = 1`: `coeff (κ_t x) (σ j) = ε_j · coeff x j`. -/
theorem coeff_autR [Nontrivial R] {t : ℕ} (ht : Odd t) (hcop : t.Coprime N)
    (x : NegacyclicRing R N) (j : Fin N) :
    coeff (autR t ht x) (autIdx N t j) = (autSign N (t * j) : R) * coeff x j := by
  set v := coeff x
  have hx : x = ofCoeffs v := (ofCoeffs_coeff x).symm
  set w : Fin N → R := fun i => ∑ j' : Fin N,
    if autIdx N t j' = i then (autSign N (t * j') : R) * v j' else 0 with hw
  have heq : autR t ht (ofCoeffs v) = ofCoeffs w := by
    rw [autR_ofCoeffs, ofCoeffs_eq_sum]
    simp_rw [hw, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single (autIdx N t j')]
    · simp only [↓reduceIte, map_mul, map_intCast]
      ring
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  rw [hx, heq, coeff_ofCoeffs, hw]
  simp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have : autIdx N t j' ≠ autIdx N t j := fun h => hj' (autIdx_injective hcop h)
    simp only [this, ↓reduceIte]
  · simp

end NegacyclicRing

namespace Rq

open NegacyclicRing

variable {q N : ℕ} [NeZero N] [Fact (1 < q)]

/-- **Lemma.** `‖κ_t(x)‖_∞ ≤ ‖x‖_∞` in `R_q` for odd `t` with `gcd(t, N) = 1`. -/
theorem infNorm_autR_le {t : ℕ} (ht : Odd t) (hcop : t.Coprime N) (x : Rq q N) :
    infNorm (autR t ht x) ≤ infNorm x := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < q).ne'
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, rfl⟩ := (autIdx_bijective hcop).2 i
  rw [coeff_autR ht hcop]
  refine le_trans (le_of_eq ?_) (natAbs_centered_coeff_le_infNorm x j)
  unfold autSign
  split_ifs
  · simp
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, centered]
    exact ZMod.natAbs_valMinAbs_neg _

end Rq

end FheSchemes
