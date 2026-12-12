/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.InfNorm
import FheSchemes.Common.NegacyclicMap
import FheSchemes.Common.Rounding

/-!
# The last step of simplified decryption ([GV23, §3.2, Eqs. (8), (9)])

[GV23, §3.2]: both for BGV and BFV the simplified decryption ends with
`w ← [c'₀ + c'₁·s]_{p^e}` and `m ← [⌊w/p^{e-r}⌉]_{p^r}`; "the last two steps are identical to
the BGV case". [GV23, §3.3]: `[⌊w/p^{e-r}⌉]_{p^r} = [m + ⌊k/p^{e-r}⌉]_{p^r} = m` "if the
coefficients of `k` are upper bounded as `‖k‖_∞ < p^{e-r}/2`" (the paper calls this `r`).

We state it for any `a`, `t` and `P = a·t` (`a = p^{e-r}`, `t = p^r`, `P = p^e`):
`roundDown_eq` : if `w ≡ a·[m]_t + k (mod P)` with `2|k_i| < a`, then `[⌊w/a⌉]_t = m`.
The representative of `w` modulo `P` does not matter.
-/

namespace FheSchemes

open NegacyclicRing

variable {N : ℕ} [NeZero N]

/-- **Algorithm** (one coefficient: `z ↦ ⌊z/a⌉`). -/
def roundDivInt (a : ℕ) (z : ℤ) : ℤ := round ((z : ℚ) / a)

/-- **Theorem** (scalar form of [GV23, §3.3]). If `w = a·M + k + P·j` with `P = a·t` and
`2|k| < a`, then `⌊w/a⌉ ≡ M (mod t)`. -/
theorem roundDivInt_cast {a t : ℕ} (ha : 0 < a) {w M k j : ℤ}
    (hw : w = a * M + k + (a * t : ℕ) * j) (hk : 2 * |k| < a) :
    ((roundDivInt a w : ℤ) : ZMod t) = (M : ZMod t) := by
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hdiv : (w : ℚ) / a = ((M + t * j : ℤ) : ℚ) + (k : ℚ) / a := by
    rw [hw]; push_cast; field_simp; ring
  have hk0 : round ((k : ℚ) / a) = 0 := by
    rw [round_eq_zero_iff]
    have hka : 2 * |(k : ℚ)| < a := by exact_mod_cast hk
    have hapos : (0 : ℚ) < a := by positivity
    constructor
    · rw [le_div_iff₀ hapos]; linarith [neg_abs_le (k : ℚ)]
    · rw [div_lt_iff₀ hapos]; linarith [le_abs_self (k : ℚ)]
  rw [roundDivInt, hdiv, round_intCast_add, hk0, add_zero]
  push_cast
  simp

/-- **Algorithm** (`w ↦ [⌊w/a⌉]_t` coefficientwise, on the centered lift of `w ∈ R_P`). -/
noncomputable def roundDown (a t : ℕ) {P : ℕ} (w : Rq P N) : Rq t N :=
  ofCoeffs fun i => ((roundDivInt a (centered (coeff w i)) : ℤ) : ZMod t)

/-- **Theorem** ([GV23, §3.3]). If `w = π_P(a·[m]_t + k)` for an integer polynomial `k` with
`2‖k‖_∞ < a`, and `P = a·t`, then `[⌊w/a⌉]_t = m`. -/
theorem roundDown_eq {a t P : ℕ} [Fact (1 < P)] [Fact (1 < t)] (ha : 0 < a) (hP : P = a * t)
    (m : Rq t N) (k : NegacyclicRing ℤ N) (hk : ∀ i, 2 * |coeff k i| < a) :
    roundDown a t (NegacyclicRing.map (Int.castRingHom (ZMod P))
      ((a : NegacyclicRing ℤ N) * ofCoeffs (fun i => centered (coeff m i)) + k)) = m := by
  refine ext_coeff fun i => ?_
  rw [roundDown, coeff_ofCoeffs, coeff_map, eq_intCast]
  set z : ℤ := coeff ((a : NegacyclicRing ℤ N) * ofCoeffs (fun i => centered (coeff m i)) + k) i
    with hz
  have hz' : z = a * centered (coeff m i) + coeff k i := by
    rw [hz, map_add, Pi.add_apply, NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs]
  -- `centered (z mod P) = z + P·j`
  have hcz : (P : ℤ) ∣ centered ((z : ZMod P)) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨j, hj⟩ := hcz
  have hw : centered ((z : ZMod P)) = a * centered (coeff m i) + coeff k i + (a * t : ℕ) * j := by
    rw [← hP]; linear_combination hj + hz'
  rw [roundDivInt_cast ha hw (hk i), centered_cast]
end FheSchemes
