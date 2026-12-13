/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMap
import FheSchemes.Common.CanonicalEmbeddingReal
import FheSchemes.Common.CanonicalEmbeddingInverse
import FheSchemes.Common.NegacyclicAut

/-!
# The automorphisms `X ↦ X^t` of `R[X]/(X^N+1)` and their action on the canonical embedding

[CHKKS18, §4.1] and [CKKS17, §3.4, "Permutations over the Plaintext Slots"]: for `t` odd, `κ_t : m(X) ↦ m(X^t)` is a ring automorphism of
`R[X]/(X^N+1)` (since `(X^t)^N = (X^N)^t = (−1)^t = −1`), and on the canonical embedding it
permutes the roots: `κ_t(m)(ζ_j) = m(ζ_j^t)`, with `ζ_j^t = ζ_{j'}` for
`2j' + 1 ≡ t(2j + 1) (mod 2N)`. With `t = 5^k` this is the slot rotation used by the
homomorphic linear transforms of CKKS bootstrapping.

`Common.NegacyclicAut` defines the same map on coefficient vectors `A_N[X]` (for TFHE,
[LMKCDEY23, §2.1]); here it is the ring homomorphism `autR t` on the quotient ring
`NegacyclicRing R N` (`AdjoinRoot (X^N + 1)`), which the RLWE schemes use. A lemma identifying the
coefficients of `autR t x` with `NegacyclicPoly.aut N t` of the coefficients of `x` is not
proved yet.

## Main results

* `autR` : `κ_t`, a ring homomorphism for odd `t`; `map_autR` : it commutes with any change of
  coefficient ring (reduction mod `q`, `ℤ → ℝ`).
* `root_pow` : `ζ_j^t = ζ_{rootIdx t j}`.
* `embedR_autR`, `embed_autR` : `σ_j(κ_t(m)) = σ_{rootIdx t j}(m)`.
* `canNormR_autR_le`, `canNorm_autR_le` : `κ_t` does not increase `‖·‖^can_∞`.
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

variable {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}

/-- **Definition** (`κ_t : m(X) ↦ m(X^t)`, [CHKKS18, §4.1]), for odd `t`. -/
noncomputable def autR (t : ℕ) (ht : Odd t) : NegacyclicRing R N →+* NegacyclicRing R N :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ ^ t) (by
    show eval₂ _ _ (X ^ N + C 1) = 0
    rw [eval₂_add, eval₂_X_pow, eval₂_C, ← pow_mul, mul_comm, pow_mul, root_pow_N,
      ht.neg_one_pow]
    simp)

@[simp] lemma autR_of (t : ℕ) (ht : Odd t) (r : R) :
    autR (N := N) t ht (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := by
  simp [autR]

@[simp] lemma autR_root (t : ℕ) (ht : Odd t) :
    autR (R := R) (N := N) t ht (AdjoinRoot.root _) = AdjoinRoot.root _ ^ t := by
  simp [autR]

/-- **Theorem.** `κ_t` commutes with every change of coefficient ring `f : R → S`. -/
theorem map_autR (f : R →+* S) (t : ℕ) (ht : Odd t) (x : NegacyclicRing R N) :
    map f (autR t ht x) = autR t ht (map f x) := by
  have : (map (N := N) f).comp (autR t ht) = (autR t ht).comp (map f) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r; simp [map, autR]
    · simp [map, autR]
  exact congrArg (fun g => g x) this

/-- `κ_t` is multiplicative. -/
lemma autR_mul (t : ℕ) (ht : Odd t) (x y : NegacyclicRing R N) :
    autR t ht (x * y) = autR t ht x * autR t ht y := map_mul _ _ _

lemma autR_congr {t t' : ℕ} (h : t = t') (ht : Odd t) (ht' : Odd t') (x : NegacyclicRing R N) :
    autR t ht x = autR t' ht' x := by subst h; rfl

/-- **Theorem** (`κ_s ∘ κ_t = κ_{st}`). -/
theorem autR_autR (s t : ℕ) (hs : Odd s) (ht : Odd t) (x : NegacyclicRing R N) :
    autR s hs (autR t ht x) = autR (s * t) (hs.mul ht) x := by
  have : (autR (R := R) (N := N) s hs).comp (autR t ht) = autR (s * t) (hs.mul ht) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r; simp
    · simp [map_pow, ← pow_mul]
  exact congrArg (fun g => g x) this

/-- **Theorem** (`κ_t = id` for `t ≡ 1 (mod 2N)`, since `X^{2N} = 1`). -/
theorem autR_eq_self_of_mod {t : ℕ} (ht : Odd t) (h : t % (2 * N) = 1) (x : NegacyclicRing R N) :
    autR t ht x = x := by
  have : autR (R := R) (N := N) t ht = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r; simp
    · rw [autR_root, RingHom.id_apply, ← Nat.div_add_mod t (2 * N), h, pow_add, pow_one,
        pow_mul, mul_comm 2 N, pow_mul, root_pow_N]
      simp
  rw [this, RingHom.id_apply]

end NegacyclicRing

namespace Canonical

open NegacyclicRing Complex

variable {N : ℕ} [NeZero N]

/-- **Definition.** The index `j'` with `2j' + 1 ≡ t(2j + 1) (mod 2N)`. -/
def rootIdx (t : ℕ) (j : Fin N) : Fin N :=
  ⟨((2 * j + 1) * t) % (2 * N) / 2, by
    have h := Nat.mod_lt ((2 * (j : ℕ) + 1) * t) (by have := NeZero.pos N; omega : 0 < 2 * N)
    omega⟩

lemma two_mul_rootIdx_add_one {t : ℕ} (ht : Odd t) (j : Fin N) :
    2 * (rootIdx t j : ℕ) + 1 = ((2 * j + 1) * t) % (2 * N) := by
  have hodd : Odd ((2 * (j : ℕ) + 1) * t) := (odd_two_mul_add_one _).mul ht
  have h2 : ((2 * (j : ℕ) + 1) * t) % (2 * N) % 2 = 1 := by
    rw [Nat.mod_mul_right_mod]; exact Nat.odd_iff.1 hodd
  simp only [rootIdx]
  omega

/-- **Theorem.** `ζ_j^t = ζ_{rootIdx t j}` for odd `t`. -/
theorem root_pow {t : ℕ} (ht : Odd t) (j : Fin N) : root N j ^ t = root N (rootIdx t j) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set m := (2 * (j : ℕ) + 1) * t / (2 * N)
  have hdiv := Nat.mod_add_div ((2 * (j : ℕ) + 1) * t) (2 * N)
  have hidx := two_mul_rootIdx_add_one ht j
  rw [root, root, ← exp_nat_mul]
  have : (t : ℂ) * (((Real.pi * (2 * j + 1) / N : ℝ) : ℂ) * I)
      = ((Real.pi * (2 * (rootIdx t j : ℕ) + 1) / N : ℝ) : ℂ) * I + m * (2 * Real.pi * I) := by
    have hr : ((2 * (rootIdx t j : ℕ) + 1 : ℕ) : ℝ) + 2 * N * m = (2 * j + 1) * t := by
      rw [hidx]; exact_mod_cast hdiv
    have hr2 : (((2 * (rootIdx t j : ℕ) + 1 : ℕ) : ℂ)) + 2 * (N : ℂ) * (m : ℂ)
        = (2 * ((j : ℕ) : ℂ) + 1) * (t : ℂ) := by
      exact_mod_cast hr
    push_cast at hr2
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * hr2
  rw [this]
  exact (exp_periodic.nat_mul m) _

/-- `rootIdx t j` depends only on `(2j + 1)·t mod 2N`. -/
lemma rootIdx_eq_of_mod {t t' : ℕ} {j j' : Fin N}
    (h : (2 * (j : ℕ) + 1) * t % (2 * N) = (2 * (j' : ℕ) + 1) * t' % (2 * N)) :
    rootIdx t j = rootIdx t' j' := by
  ext; simp only [rootIdx, h]

/-- **Theorem.** `κ_t ∘ κ_s` acts on root indices as `κ_{s·t}`. -/
theorem rootIdx_rootIdx {s t : ℕ} (hs : Odd s) (j : Fin N) :
    rootIdx t (rootIdx s j) = rootIdx (s * t) j := by
  refine rootIdx_eq_of_mod ?_
  rw [two_mul_rootIdx_add_one hs, Nat.mod_mul_mod, mul_assoc]

/-- **Theorem** ([CHKKS18, §4.1]). `σ_j(κ_t(m)) = σ_{rootIdx t j}(m)` on `ℝ[X]/(X^N+1)`. -/
theorem embedR_autR {t : ℕ} (ht : Odd t) (j : Fin N) (x : NegacyclicRing ℝ N) :
    embedR j (autR t ht x) = embedR (rootIdx t j) x := by
  have : (embedR j).comp (autR t ht) = embedR (rootIdx t j) := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext r; simp [embedR, autR]
    · simp [embedR, autR, root_pow ht]
  exact congrArg (fun g => g x) this

/-- **Theorem.** `κ_t` does not increase `‖·‖^can_∞`. -/
theorem canNormR_autR_le {t : ℕ} (ht : Odd t) (x : NegacyclicRing ℝ N) :
    canNormR (autR t ht x) ≤ canNormR x :=
  (canNormR_le_iff _ _).mpr fun j => by rw [embedR_autR ht]; exact norm_embedR_le _ _

theorem canNorm_autR_le {t : ℕ} (ht : Odd t) (x : NegacyclicRing ℤ N) :
    canNorm (autR t ht x) ≤ canNorm x := by
  rw [← canNormR_map, ← canNormR_map, map_autR]
  exact canNormR_autR_le ht _

lemma odd_two_mul_sub_one : Odd (2 * N - 1) := ⟨N - 1, by have := NeZero.pos N; omega⟩

/-- **Theorem.** `κ_{−1} = κ_{2N−1}` sends `ζ_j` to `ζ_{N−1−j} = conj(ζ_j)`. -/
theorem rootIdx_conj (j : Fin N) : rootIdx (2 * N - 1) j = j.rev := by
  have hN := NeZero.pos N
  have hj := j.isLt
  ext
  simp only [rootIdx, Fin.val_rev]
  have h1 : (2 * (j : ℕ) + 1) * (2 * N - 1) = (2 * N - (2 * j + 1)) + 2 * N * (2 * j) := by
    zify [show 1 ≤ 2 * N by omega, show 2 * (j : ℕ) + 1 ≤ 2 * N by omega]
    ring
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `σ_{N−1−j}(m) = conj(σ_j(m))` for real `m`. -/
lemma embedR_rev (j : Fin N) (x : NegacyclicRing ℝ N) :
    embedR j.rev x = (starRingEnd ℂ) (embedR j x) := by
  rw [← ofCoeffs_coeff x, embedR_ofCoeffs, embedR_ofCoeffs, map_sum, ← conj_root]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal]

/-- **Theorem** (conjugation, [CHKKS18, §4.2] `Conj`). `σ_j(κ_{2N−1}(m)) = conj(σ_j(m))`. -/
theorem embedR_autR_conj (j : Fin N) (x : NegacyclicRing ℝ N) :
    embedR j (autR (2 * N - 1) odd_two_mul_sub_one x) = (starRingEnd ℂ) (embedR j x) := by
  rw [embedR_autR, rootIdx_conj, embedR_rev]

end Canonical

end FheSchemes
