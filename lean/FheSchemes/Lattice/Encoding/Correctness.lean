/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Encoding.Defs
import FheSchemes.Common.Rounding

/-!
# Correctness of the scalar decoders

* `decodeMSB_correct` : if `x = Δ·m' + v (mod q)` for an integer lift `m'` of `m` and
  `2·|t·v - r_t(q)·m'| < q`, then `decodeMSB x = m`.

  This is exactly the condition in the proof of [FV12, Lemma 1]: writing
  `c₀ + c₁·s = Δ·m + v + q·r`, one gets `t/q·(c₀ + c₁·s) = m + (t/q)·(v - ε·m) + t·r` with
  `ε = r_t(q)/t`, and rounding is correct iff `(t/q)·|v - ε·m| < 1/2`, i.e.
  `2·|t·v - r_t(q)·m| < q`.

  *Remark.* [FV12, Lemma 1] then states that `‖v‖ < Δ/2` suffices. That simplification
  ignores the `ε·m` term and is not true for all parameters: `examples_FV12_Lemma1_tight`
  below has `q = 11, t = 4, m = 2, v = 0` (so `‖v‖ < Δ/2 = 1`) and decryption returns `1`.
  It is harmless when `t·r_t(q) ≪ q`, which is the regime the paper uses.
  `decodeMSB_correct_of_bound` gives a sufficient infinity-norm condition that is always
  valid.
* `decodeLSB_correct` : if `x = t·e + m' (mod q)`, `m' ≡ m (mod t)` and `2·|t·e + m'| < q`,
  then `decodeLSB x = m` (correctness of `E.Dec`, [BGV12, §3.1], which the paper leaves
  as "easy to see").
-/

namespace FheSchemes

variable {q t : ℕ}

/-- **Theorem** (MSB decoding is correct, condition from the proof of [FV12, Lemma 1]). -/
theorem decodeMSB_correct [NeZero q] (m : ZMod t) (m' : ℤ) (hm' : (m' : ZMod t) = m) (v : ℤ)
    (hv : 2 * |(t : ℤ) * v - scaleRem q t * m'| < q) :
    decodeMSB q t ((scale q t * m' + v : ℤ) : ZMod q) = m := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := q) (scale q t * m' + v)
  have hqt : ((t : ℤ) * scale q t + scaleRem q t) = q := by
    exact_mod_cast scale_mul_add_scaleRem q t
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  -- `t·[x]_q / q = (m' + t·k) + (t·v - r·m')/q`
  have key : (t : ℚ) * (centered ((scale q t * m' + v : ℤ) : ZMod q) : ℚ) / q
      = ((m' + t * k : ℤ) : ℚ) + (((t : ℤ) * v - scaleRem q t * m' : ℤ) : ℚ) / q := by
    rw [hk]
    have hqt' : ((t : ℚ) * scale q t + scaleRem q t) = q := by exact_mod_cast hqt
    field_simp
    push_cast
    rw [← hqt']
    ring
  unfold decodeMSB
  rw [key, round_intCast_add_of_abs_lt]
  · push_cast
    simp [hm']
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < q), div_lt_iff₀ (by positivity)]
    have : (2 * |((t : ℤ) * v - scaleRem q t * m' : ℤ)| : ℚ) < q := by exact_mod_cast hv
    push_cast at this ⊢
    linarith

/-- **Theorem** (MSB decoding, infinity-norm form). With `m'` the centered lift
(`|m'| ≤ t/2`), `2·(t·|v| + r_t(q)·⌊t/2⌋) < q` suffices. -/
theorem decodeMSB_correct_of_bound [NeZero q] [NeZero t] (m : ZMod t) (v : ℤ)
    (hv : 2 * ((t : ℤ) * |v| + scaleRem q t * (t / 2 : ℕ)) < q) :
    decodeMSB q t ((scale q t * centered m + v : ℤ) : ZMod q) = m := by
  apply decodeMSB_correct m _ (centered_cast m)
  have hm : |centered m| ≤ (t / 2 : ℕ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le m
  have hr : (0 : ℤ) ≤ scaleRem q t := by positivity
  have h1 : |(t : ℤ) * v - scaleRem q t * centered m| ≤ t * |v| + scaleRem q t * (t / 2 : ℕ) := by
    calc |(t : ℤ) * v - scaleRem q t * centered m|
        ≤ |(t : ℤ) * v| + |(scaleRem q t : ℤ) * centered m| := abs_sub _ _
      _ = t * |v| + scaleRem q t * |centered m| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ t), abs_of_nonneg hr]
      _ ≤ t * |v| + scaleRem q t * (t / 2 : ℕ) := by gcongr
  linarith

/-- The simplified bound `‖v‖ < Δ/2` stated in [FV12, Lemma 1] is not sufficient in general:
for `q = 11`, `t = 4` (`Δ = 2`, `r_t(q) = 3`), `m = 2 ∈ (-2, 2]` and `v = 0`,
decryption of `Δ·m + v = 4` gives `⌊4·4/11⌉ = 1 ≠ 2`. -/
theorem examples_FV12_Lemma1_tight :
    decodeMSB 11 4 ((scale 11 4 * 2 + 0 : ℤ) : ZMod 11) = 1 ∧ (1 : ZMod 4) ≠ 2 := by
  refine ⟨?_, by decide⟩
  have hs : ((scale 11 4 : ℤ) * 2 + 0) = 4 := by norm_num [scale]
  have hc : centered ((4 : ℤ) : ZMod 11) = 4 := centered_intCast_of_small (by norm_num)
  have hr : round ((4 : ℚ) * (4 : ℤ) / 11) = 1 := by
    rw [round_eq, Int.floor_eq_iff]; norm_num
  unfold decodeMSB
  rw [hs, hc]
  push_cast at hr ⊢
  rw [hr]; rfl

/-- **Theorem** (LSB decoding is correct; correctness of `E.Dec`, [BGV12, §3.1]). -/
theorem decodeLSB_correct [NeZero q] (m : ZMod t) (m' : ℤ) (hm' : (m' : ZMod t) = m) (e : ℤ)
    (he : 2 * |(t : ℤ) * e + m'| < q) :
    decodeLSB q t ((t * e + m' : ℤ) : ZMod q) = m := by
  unfold decodeLSB
  rw [centered_intCast_of_small he]
  push_cast
  simp [hm']

end FheSchemes
