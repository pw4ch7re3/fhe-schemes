/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Decomp.Defs
import FheSchemes.Common.NegacyclicMul

/-!
# Correctness of base-`B` decomposition ([BGV12, Lemma 2])

* `sum_digits_mul_powers` : `Σ_j u_j · B^j s = x · s` if `q ≤ B^ℓ` ([BGV12, Lemma 2],
  `⟨BitDecomp(c, q), Powersof2(s, q)⟩ = ⟨c, s⟩ mod q`, one ring element, base `B`).
* `sum_sum_digitsVec_mul_powersVec` : the same for vectors (the inner product of [BGV12,
  Lemma 2]).
* `infNorm_digits_le` : every digit polynomial has `‖u_j‖_∞ ≤ B - 1` ("the vectors `u_j` are
  in `R_2^n`" for `B = 2`).
-/

namespace FheSchemes.Decomp

open NegacyclicRing

/-- `Σ_{j<ℓ} digit_j(v)·B^j = v mod B^ℓ`. -/
lemma sum_digitNat_mul_pow (B v : ℕ) : ∀ ℓ : ℕ,
    ∑ j : Fin ℓ, digitNat B v j * B ^ (j : ℕ) = v % B ^ ℓ
  | 0 => by simp [Nat.mod_one]
  | ℓ + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_digitNat_mul_pow B v ℓ, Nat.mod_pow_succ, digitNat]
    ring

lemma digitNat_lt {B : ℕ} (hB : 0 < B) (v j : ℕ) : digitNat B v j < B := Nat.mod_lt _ hB

variable {Q N : ℕ} [Fact (1 < Q)] [NeZero N]

/-- **Theorem** ([BGV12, Lemma 2], base `B`, one ring element). If `q ≤ B^ℓ`,
`Σ_j u_j · (B^j·s) = x·s`. -/
theorem sum_digits_mul_powers {B ℓ : ℕ} (hB : Q ≤ B ^ ℓ) (x s : Rq Q N) :
    ∑ j, digits B ℓ x j * powers B ℓ s j = x * s := by
  have hrecomp : ∑ j : Fin ℓ, (B : Rq Q N) ^ (j : ℕ) * digits B ℓ x j = x := by
    have hof : ∀ j : Fin ℓ, (B : Rq Q N) ^ (j : ℕ) * digits B ℓ x j
        = ofCoeffs (((B : ZMod Q) ^ (j : ℕ)) • fun i =>
            ((digitNat B (coeff x i).val j : ℕ) : ZMod Q)) := by
      intro j
      rw [ofCoeffs_smul, digits, map_pow, map_natCast]
    rw [Finset.sum_congr rfl fun j _ => hof j, ← ofCoeffs_sum]
    conv_rhs => rw [← ofCoeffs_coeff x]
    congr 1
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hv : (coeff x i).val < B ^ ℓ := lt_of_lt_of_le (ZMod.val_lt _) hB
    have := sum_digitNat_mul_pow B (coeff x i).val ℓ
    rw [Nat.mod_eq_of_lt hv] at this
    conv_rhs => rw [← ZMod.natCast_zmod_val (coeff x i), ← this]
    push_cast
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc ∑ j, digits B ℓ x j * powers B ℓ s j
      = (∑ j : Fin ℓ, (B : Rq Q N) ^ (j : ℕ) * digits B ℓ x j) * s := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [powers]; ring
    _ = x * s := by rw [hrecomp]

/-- **Theorem** ([BGV12, Lemma 2], base `B`).
`⟨BitDecomp_B(c), Powersof_B(s)⟩ = ⟨c, s⟩` for `c, s ∈ R_q^k`, if `q ≤ B^ℓ`. -/
theorem sum_sum_digitsVec_mul_powersVec {k B ℓ : ℕ} (hB : Q ≤ B ^ ℓ) (c s : Fin k → Rq Q N) :
    ∑ i, ∑ j, digitsVec B ℓ c i j * powersVec B ℓ s i j = ∑ i, c i * s i :=
  Finset.sum_congr rfl fun i _ => sum_digits_mul_powers hB (c i) (s i)

omit [Fact (1 < Q)] in
lemma natAbs_centered_le_val [NeZero Q] (x : ZMod Q) : (centered x).natAbs ≤ x.val := by
  unfold centered
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact min_le_left _ _

/-- **Theorem.** Digit polynomials are small: `‖u_j‖_∞ ≤ B - 1`. -/
theorem infNorm_digits_le {B : ℕ} (hB : 0 < B) (ℓ : ℕ) (x : Rq Q N) (j : Fin ℓ) :
    Rq.infNorm (digits B ℓ x j) ≤ B - 1 := by
  unfold Rq.infNorm
  refine Finset.sup_le fun i _ => ?_
  rw [digits, coeff_ofCoeffs]
  refine (natAbs_centered_le_val _).trans ?_
  rw [ZMod.val_natCast]
  have := digitNat_lt hB (coeff x i).val j
  have := Nat.mod_le (digitNat B (coeff x i).val j) Q
  omega

end FheSchemes.Decomp
