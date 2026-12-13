/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.Bootstrap

/-!
# NTRU-ν-um: the rotation polynomial ([Klu22, §4 "Setting up the Rotation Polynomial"])

For `F : ℤ_{t₁} → ℤ_{t₂}` with `t₁ = 2h` even and `F(x + h) = -F(x)` ([Klu22, §4]: "we can
compute functions `F` such that `F(x + t₁/2) = -F(x)`"), the rotation polynomial is

  `a_rot[0] = F(0)`,  `a_rot[N - y] = -F(⌊t₁·y/(2N)⌉)` for `1 ≤ y < N`.

* `testPoly_spec` : `(X^y·a_rot)[0] = F(⌊t₁ y/(2N)⌉)` for every `0 ≤ y < 2N`, the property that
  [Klu22, Theorem 1] assumes of `a_rot`.
* `dec_bootstrap_testPoly` : with this `a_rot`, the constant coefficient of
  `Bootstrap(c, …)` decrypts to `F(m)` whenever the noise of `c_in` satisfies
  `2(t₁ E_in + r_{t₁}(2N)·U) < 2N` (so that `⌊t₁ y/(2N)⌉ = m`), proving the functional part of
  [Klu22, Theorem 1] for `Bootstrap`.

The paper's text writes `a_rot[N - y] = -F(⌊t₁/(2N)·y⌉) mod P` "for all `y ∈ [1, N]`" and
`a_rot[1] = F(0)` with 1-based indices; index `N - N = 0` is the constant coefficient, which it
sets separately, so we take `1 ≤ y < N`. Coefficients are the centered lifts of the values in
`ℤ_{t₂}` (bounded by `t₂/2`); the encoding `Δ_P·a_rot` is that of the accumulator.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {N : ℕ} [NeZero N]

/-- **Definition** ([Klu22, §4], rotation polynomial `a_rot`). -/
noncomputable def testPoly (N t₁ t₂ : ℕ) [NeZero N] (F : ZMod t₁ → ZMod t₂) : Rz N :=
  ofCoeffs fun i => if (i : ℕ) = 0 then centered (F 0)
    else -centered (F ((round ((t₁ : ℚ) * ((N - i : ℕ) : ℚ) / (2 * N)) : ℤ) : ZMod t₁))

lemma abs_coeff_testPoly_le {t₁ t₂ : ℕ} [NeZero t₂] (F : ZMod t₁ → ZMod t₂) (i : Fin N) :
    |coeff (testPoly N t₁ t₂ F) i| ≤ ((t₂ / 2 : ℕ) : ℤ) := by
  rw [testPoly, coeff_ofCoeffs]
  split_ifs
  · rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _
  · rw [abs_neg, Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _

/-- `(X^y·a)[0] = -a[N - y]` for `0 < y < N`. -/
lemma coeff_zero_mono_mul (a : Rz N) {y : ℕ} (hy0 : 0 < y) (hy : y < N) :
    coeff (mono N y * a) 0 = -coeff a ⟨N - y, by omega⟩ := by
  rw [coeff_mono_mul, negShift_iterate_apply_nat _ 0 y hy]
  have hs : negSign (0 : Fin N) ⟨y, hy⟩ = -1 := by
    unfold negSign
    have : ¬ ((⟨y, hy⟩ : Fin N) : ℕ) ≤ ((0 : Fin N) : ℕ) := by simp; omega
    simp only [this, ite_false]
  have hi : ((0 : Fin N) - ⟨y, hy⟩ : Fin N) = ⟨N - y, by omega⟩ := by
    ext; simp only [Fin.sub_def, Fin.val_zero, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  rw [hs, hi]; simp

omit [NeZero N] in
lemma mono_N : mono N N = -1 := root_pow_N

/-- **Theorem** ([Klu22, §4 and Theorem 1]). For `y < 2N`,
`(X^y·a_rot)[0] ≡ F(⌊t₁ y/(2N)⌉) (mod t₂)`. -/
theorem testPoly_spec {t₁ t₂ h : ℕ} (ht : t₁ = 2 * h) (F : ZMod t₁ → ZMod t₂)
    (hF : ∀ x, F (x + (h : ZMod t₁)) = -F x) {y : ℕ} (hy : y < 2 * N) :
    ((coeff (mono N y * testPoly N t₁ t₂ F) 0 : ℤ) : ZMod t₂)
      = F ((round ((t₁ : ℚ) * (y : ℚ) / (2 * N)) : ℤ) : ZMod t₁) := by
  have hN : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_neZero N
  -- the case `y < N`
  have small : ∀ r, r < N → ((coeff (mono N r * testPoly N t₁ t₂ F) 0 : ℤ) : ZMod t₂)
      = F ((round ((t₁ : ℚ) * (r : ℚ) / (2 * N)) : ℤ) : ZMod t₁) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp [mono, testPoly]
    · rw [coeff_zero_mono_mul _ h0 hr, testPoly, coeff_ofCoeffs]
      simp only [show N - r ≠ 0 by omega, ite_false, neg_neg, centered_cast]
      have : N - (N - r) = r := by omega
      rw [this]
  rcases lt_or_ge y N with hyN | hyN
  · exact small y hyN
  · obtain ⟨r, rfl⟩ : ∃ r, y = N + r := ⟨y - N, by omega⟩
    have hr : r < N := by omega
    rw [mono_add, mono_N, neg_one_mul, neg_mul, map_neg, Pi.neg_apply, Int.cast_neg, small r hr]
    have hround : round ((t₁ : ℚ) * ((N + r : ℕ) : ℚ) / (2 * N))
        = round ((t₁ : ℚ) * (r : ℚ) / (2 * N)) + h := by
      rw [← round_add_natCast]
      congr 1
      rw [ht]; push_cast; field_simp; ring
    rw [hround, Int.cast_add, Int.cast_natCast, hF]

/-- `⌊t·y.val/q⌉ ≡ ⌊t·[y]_q/q⌉ (mod t)`: decoding through the non-negative representative. -/
lemma round_val_eq_decodeMSB {q t : ℕ} [NeZero q] (y : ZMod q) :
    ((round ((t : ℚ) * (y.val : ℚ) / q) : ℤ) : ZMod t) = decodeMSB q t y := by
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := q) (y.val : ℤ)
  have hy : ((y.val : ℤ) : ZMod q) = y := by simp
  rw [hy] at hk
  unfold decodeMSB
  rw [hk]
  have : (t : ℚ) * (((y.val : ℤ) + k * q : ℤ) : ℚ) / q = (t : ℚ) * (y.val : ℚ) / q + ((t * k : ℤ) : ℚ) := by
    push_cast; field_simp
  rw [this, round_add_intCast, Int.cast_add]
  simp

/-- **Theorem** ([Klu22, Theorem 1], `Bootstrap` computes `F`). With the rotation polynomial
of [Klu22, §4] for a negacyclic `F` and an input noise small enough for the phase to round to
the message (`2(t₁ E_in + r_{t₁}(2N)·U) < 2N`), the constant coefficient of the bootstrapped
ciphertext decrypts to `F(m)`, `m = u_d mod t₁`. -/
theorem dec_bootstrap_testPoly {Q P n : ℕ} [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)]
    {t₁ t₂ h : ℕ} [NeZero t₁] [NeZero t₂] (ht : t₁ = 2 * h) (F : ZMod t₁ → ZMod t₂)
    (hF : ∀ x, F (x + (h : ZMod t₁)) = -F x) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E U EK EG Eacc Bf Ein Eout : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t₁ : ℤ) : Rz N) * u)) E) (hu : |coeff u d| ≤ U)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hacc : IsNtru f acc (red P (((scale P t₂ : ℤ) : Rz N) * testPoly N t₁ t₂ F)) Eacc)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * U ≤ 2 * Q * Ein)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((t₂ / 2 : ℕ) : ℤ) ≤ 2 * P * Eout)
    (hround : 2 * ((t₁ : ℤ) * Ein + scaleRem (2 * N) t₁ * U) < (2 * N : ℕ))
    (hdec : 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ)) < Q) :
    dec t₂ f (bootstrap Lk Lb ksk bk acc c d) 0 = F ((coeff u d : ℤ) : ZMod t₁) := by
  refine dec_bootstrap hQP hNQ hLk hQk hLb hPb hc hu hk hbk hacc (abs_coeff_testPoly_le F) hf
    hEin hEout (F ((coeff u d : ℤ) : ZMod t₁)) 0 (fun η hη => ?_) hdec
  set y : ZMod (2 * N) := ((scale (2 * N) t₁ * coeff u d + η : ℤ) : ZMod (2 * N))
  rw [testPoly_spec ht F hF (ZMod.val_lt y)]
  congr 1
  have h2N : ((2 * N : ℕ) : ℚ) = 2 * N := by push_cast; ring
  rw [← h2N, round_val_eq_decodeMSB]
  apply decodeMSB_correct _ (coeff u d) rfl η
  have hr : (0 : ℤ) ≤ scaleRem (2 * N) t₁ := by positivity
  have := abs_sub ((t₁ : ℤ) * η) (scaleRem (2 * N) t₁ * coeff u d)
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hr] at this
  have h1 : (t₁ : ℤ) * |η| ≤ t₁ * Ein := mul_le_mul_of_nonneg_left hη (by positivity)
  have h2 : (scaleRem (2 * N) t₁ : ℤ) * |coeff u d| ≤ scaleRem (2 * N) t₁ * U :=
    mul_le_mul_of_nonneg_left hu hr
  linarith

end FheSchemes.NTRU.NTRUnu
