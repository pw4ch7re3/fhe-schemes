/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMul
import FheSchemes.Common.NegacyclicRingAut

/-!
# Coefficient selection for power-of-two cyclotomics ([GV23, §5.2, "The inverse map"])

In thin bootstrapping for power-of-two cyclotomics the inner product leaves noise in every
coefficient, and the inverse evaluation map first removes the coefficients whose exponent is
not divisible by `d` ([GV23, §5.2]):

  `Σ_{j<n} α_j x^j ↦ Σ_{j<ℓ} α_{dj} x^{dj}`.

[GV23, §5.2] (after [CH18]) uses the automorphism `τ_{n/2^i+1} : x^{2^i} ↦ −x^{2^i}`: "on input
a plaintext `α_0`, we compute `α_{i+1} = α_i + τ_{n/2^i+1}(α_i)` for `i < log₂ d` until we end
up with `d·α = α_{log₂ d}`". Here `n = N` is the ring degree (`m = 2N`), and `τ_t = autR t`.

* `selStep i`: one step `α ↦ α + τ_{N/2^i+1}(α)`, defined when `2^{i+1} ∣ N` (then
  `N/2^i + 1` is odd).
* `coeffSelect r`: the loop for `i = 0, …, r−1`, with `d = 2^r ∣ N`.
* `selStep_ofCoeffs`: if only the coefficients with `2^i ∣ j` are non-zero, one step doubles
  those with `2^{i+1} ∣ j` and kills the others (`τ_{N/2^i+1}` multiplies `x^{2^i k}` by
  `(−1)^k`).
* `coeffSelect_ofCoeffs` (**[GV23, §5.2]**): `coeffSelect r α = d · Σ_{d ∣ j} α_j x^j`.

The factor `d` "can be compensated by folding an additional factor of `d⁻¹ (mod p^e)` in the
subsequent linear transformation" ([GV23, §5.2]): `coeffSelect_smul_inv` shows that, when `d`
is a unit, `d⁻¹ · coeffSelect r α` is exactly the selected element.
-/

open Polynomial

namespace FheSchemes

namespace Bootstrapping

open NegacyclicRing

variable {R : Type*} [CommRing R] {N : ℕ}

/-- `ofCoeffs v = Σ_j v_j x^j`. -/
lemma ofCoeffs_eq_sum (v : Fin N → R) :
    ofCoeffs (N := N) v =
      ∑ j : Fin N, AdjoinRoot.of _ (v j) * AdjoinRoot.root (negacyclicPoly R N) ^ (j : ℕ) := by
  simp only [ofCoeffs, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X]

/-- The exponent `N/2^i + 1` of [GV23, §5.2]. -/
def selExp (N i : ℕ) : ℕ := N / 2 ^ i + 1

lemma selExp_odd {i : ℕ} (h : 2 ^ (i + 1) ∣ N) : Odd (selExp N i) := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c, ?_⟩
  rw [selExp, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]

/-- `τ_{N/2^i+1}(x^{2^i k}) = (−1)^k x^{2^i k}` ([GV23, §5.2]: `x^{2^i} ↦ −x^{2^i}`). -/
lemma autR_root_pow {i : ℕ} (h : 2 ^ (i + 1) ∣ N) (k : ℕ) :
    autR (R := R) (N := N) (selExp N i) (selExp_odd h)
        (AdjoinRoot.root _ ^ (2 ^ i * k)) =
      (-1) ^ k * AdjoinRoot.root _ ^ (2 ^ i * k) := by
  have hN : 2 ^ i * (N / 2 ^ i) = N :=
    Nat.mul_div_cancel' (dvd_trans (pow_dvd_pow 2 (Nat.le_succ i)) h)
  rw [map_pow, autR_root, ← pow_mul, selExp,
    show (N / 2 ^ i + 1) * (2 ^ i * k) = N * k + 2 ^ i * k by
      rw [add_mul, one_mul, ← mul_assoc, mul_comm (N / 2 ^ i), hN],
    pow_add, pow_mul, root_pow_N]

/-- **Algorithm** ([GV23, §5.2]). One step `α_{i+1} = α_i + τ_{N/2^i+1}(α_i)`. -/
noncomputable def selStep (i : ℕ) (h : 2 ^ (i + 1) ∣ N) (x : NegacyclicRing R N) :
    NegacyclicRing R N :=
  x + autR (selExp N i) (selExp_odd h) x

/-- **Algorithm** ([GV23, §5.2]). Coefficient selection: `α_0 = α`, `α_{i+1} = α_i +
τ_{N/2^i+1}(α_i)` for `i < r = log₂ d`. -/
noncomputable def coeffSelect : (r : ℕ) → 2 ^ r ∣ N → NegacyclicRing R N → NegacyclicRing R N
  | 0, _, x => x
  | r + 1, h, x => selStep r h (coeffSelect r (dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) h) x)

/-- **Lemma** (one step of [GV23, §5.2]). If `α_j = 0` unless `2^i ∣ j`, then
`α + τ_{N/2^i+1}(α)` has coefficient `2α_j` when `2^{i+1} ∣ j` and `0` otherwise. -/
theorem selStep_ofCoeffs {i : ℕ} (h : 2 ^ (i + 1) ∣ N) (v : Fin N → R)
    (hv : ∀ j : Fin N, ¬ 2 ^ i ∣ (j : ℕ) → v j = 0) :
    selStep i h (ofCoeffs v) =
      ofCoeffs (fun j => if 2 ^ (i + 1) ∣ (j : ℕ) then 2 * v j else 0) := by
  rw [selStep, ofCoeffs_eq_sum, ofCoeffs_eq_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 2 ^ i ∣ (j : ℕ)
  · obtain ⟨k, hk⟩ := hj
    rw [map_mul, autR_of, hk, autR_root_pow h]
    rcases Nat.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have : 2 ^ (i + 1) ∣ 2 ^ i * (c + c) := ⟨c, by ring⟩
      simp only [this, ↓reduceIte]
      rw [Even.neg_one_pow ⟨c, rfl⟩, map_mul, map_ofNat]
      ring
    · have : ¬ 2 ^ (i + 1) ∣ 2 ^ i * (2 * c + 1) := by
        rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
        omega
      simp only [this, ↓reduceIte]
      rw [Odd.neg_one_pow ⟨c, rfl⟩]
      simp
  · have h2 : ¬ 2 ^ (i + 1) ∣ (j : ℕ) := fun h' =>
      hj (dvd_trans (pow_dvd_pow 2 (Nat.le_succ i)) h')
    simp [hv j hj, h2]

/-- **Theorem** ([GV23, §5.2]). `α_{log₂ d} = d · Σ_{d ∣ j} α_j x^j` for `d = 2^r ∣ N`. -/
theorem coeffSelect_ofCoeffs (r : ℕ) (h : 2 ^ r ∣ N) (v : Fin N → R) :
    coeffSelect r h (ofCoeffs v) =
      ofCoeffs (fun j => if 2 ^ r ∣ (j : ℕ) then (2 ^ r : R) * v j else 0) := by
  induction r with
  | zero => simp [coeffSelect]
  | succ r ih =>
    rw [coeffSelect, ih, selStep_ofCoeffs]
    · congr 1
      funext j
      by_cases hj : 2 ^ (r + 1) ∣ (j : ℕ)
      · have hj' : 2 ^ r ∣ (j : ℕ) := dvd_trans (pow_dvd_pow 2 (Nat.le_succ r)) hj
        simp only [hj, hj', ↓reduceIte]
        ring
      · simp only [hj, ↓reduceIte]
    · intro j hj
      simp only [hj, ↓reduceIte]

/-- The selected element `Σ_{d ∣ j} α_j x^j` (`d = 2^r`) of [GV23, §5.2]. -/
noncomputable def selected (r : ℕ) (v : Fin N → R) : NegacyclicRing R N :=
  ofCoeffs (fun j => if 2 ^ r ∣ (j : ℕ) then v j else 0)

/-- `coeffSelect r α = d · Σ_{d ∣ j} α_j x^j`. -/
theorem coeffSelect_eq_smul (r : ℕ) (h : 2 ^ r ∣ N) (v : Fin N → R) :
    coeffSelect r h (ofCoeffs v) = AdjoinRoot.of _ (2 ^ r) * selected r v := by
  rw [coeffSelect_ofCoeffs, selected, ofCoeffs_eq_sum, ofCoeffs_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [map_mul, mul_assoc]

/-- **Theorem** ([GV23, §5.2], "folding an additional factor of `d⁻¹ (mod p^e)`"). If `d = 2^r`
is invertible in `R` (as in `ℤ_{p^e}` for odd `p`), multiplying by `d⁻¹` recovers exactly the
selected element. -/
theorem coeffSelect_smul_inv (r : ℕ) (h : 2 ^ r ∣ N) (v : Fin N → R) (u : R)
    (hu : u * 2 ^ r = 1) :
    AdjoinRoot.of _ u * coeffSelect r h (ofCoeffs v) = selected r v := by
  rw [coeffSelect_eq_smul, ← mul_assoc, ← map_mul, hu, map_one, one_mul]

end Bootstrapping

end FheSchemes
