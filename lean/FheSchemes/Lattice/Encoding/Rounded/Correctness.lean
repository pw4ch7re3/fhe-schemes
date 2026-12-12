/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Encoding.Rounded.Defs
import FheSchemes.Lattice.Encoding.Correctness

/-!
# Correctness of the rounded MSD encoding

* `decodeMSB_encodeRound` ([KPZ21, §3.1, Eq. (8)]): if `2t·|v| + t < Q`, i.e.
  `|v| < Q/(2t) - 1/2`, then `⌊Q·[m]_t/t⌉ + v` decodes to `m`. The paper's argument:
  `(t/Q)·[c₀ + c₁·s]_Q = [m]_t + (t/Q)(v + ε) + t·k` with `|ε| ≤ 1/2`, so decryption is
  correct as long as `(t/Q)·|v + ε| < 1/2`.
* `encodeRoundInt_add` (the carry in [KPZ21, §3.1, Eq. (9)]): encodings of `m₁`, `m₂` add up
  to the encoding of `m₁ + m₂` plus a multiple of `Q` plus an integer of absolute value
  `≤ 1`. In the paper this integer appears as `ε + ε'`, the rounding errors; the paper
  bounds it by `1` without spelling out the third rounding error `ε''` of the encoding of
  `[m + m']_t`. The exact statement is: the total `ε + ε' - ε''` has absolute value
  `≤ 3/2` and is an integer, hence `≤ 1`.
* `encodeRoundInt_sub_scale` (link to [FV12, §3.2]): `⌊Q·[m]_t/t⌉ - Δ·[m]_t` is the integer
  `⌊r_t(Q)·[m]_t / t⌉`, of absolute value `≤ (r_t(Q) + 1)/2`. So an FV12 ciphertext is a
  KPZ21 ciphertext whose noise is larger by at most `(r_t(Q)+1)/2`.
-/

namespace FheSchemes

variable {Q t : ℕ}

/-- The rounding error `ε = ⌊Q·[m]_t/t⌉ - Q·[m]_t/t` satisfies `|ε| ≤ 1/2`. -/
lemma abs_encodeRoundInt_sub_le (Q t : ℕ) (m : ZMod t) :
    |(encodeRoundInt Q t m : ℚ) - Q * centered m / t| ≤ 1 / 2 := by
  rw [abs_sub_comm]; exact abs_sub_round _

/-- **Theorem** ([KPZ21, §3.1, Eq. (8)]). If `2t·|v| + t < Q` then
`decodeMSB (⌊Q·[m]_t/t⌉ + v) = m`. -/
theorem decodeMSB_encodeRound [NeZero Q] [NeZero t] (m : ZMod t) (v : ℤ)
    (hv : 2 * t * |v| + t < Q) :
    decodeMSB Q t ((encodeRoundInt Q t m + v : ℤ) : ZMod Q) = m := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := Q) (encodeRoundInt Q t m + v)
  set w := encodeRoundInt Q t m with hw
  set ε : ℚ := (w : ℚ) - Q * centered m / t with hε_def
  have hε : |ε| ≤ 1 / 2 := abs_encodeRoundInt_sub_le Q t m
  have hQ : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have ht : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne t)
  have hwε : (w : ℚ) = Q * centered m / t + ε := by rw [hε_def]; ring
  have key : (t : ℚ) * (centered ((w + v : ℤ) : ZMod Q) : ℚ) / Q
      = ((centered m + t * k : ℤ) : ℚ) + (t * (ε + v)) / Q := by
    rw [hk]; push_cast; rw [hwε]; field_simp; ring
  unfold decodeMSB
  rw [key, round_intCast_add_of_abs_lt]
  · push_cast; simp
  · have htpos : (0 : ℚ) < t := by positivity
    have hQpos : (0 : ℚ) < Q := by positivity
    rw [abs_div, abs_mul, abs_of_pos htpos, abs_of_pos hQpos, div_lt_iff₀ hQpos]
    have h1 : |ε + v| ≤ 1 / 2 + |(v : ℚ)| := (abs_add_le _ _).trans (by linarith)
    have h2 : (t : ℚ) * |ε + v| ≤ t * (1 / 2 + |(v : ℚ)|) := mul_le_mul_of_nonneg_left h1 htpos.le
    have hv' : (2 * t * |v| + t : ℚ) < Q := by exact_mod_cast hv
    push_cast at hv'
    linarith

/-- **Lemma** (the addition carry of [KPZ21, §3.1]). -/
theorem encodeRoundInt_add [NeZero t] (m₁ m₂ : ZMod t) :
    ∃ u e : ℤ, encodeRoundInt Q t m₁ + encodeRoundInt Q t m₂
      = encodeRoundInt Q t (m₁ + m₂) + Q * u + e ∧ |e| ≤ 1 := by
  have h0 : ((centered m₁ + centered m₂ - centered (m₁ + m₂) : ℤ) : ZMod t) = 0 := by
    push_cast; simp
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).1 h0
  set e := encodeRoundInt Q t m₁ + encodeRoundInt Q t m₂ - encodeRoundInt Q t (m₁ + m₂) - Q * u
  refine ⟨u, e, by ring, ?_⟩
  have ht : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne t)
  have hu' : ((centered m₁ : ℚ) + centered m₂ - centered (m₁ + m₂)) = t * u := by
    exact_mod_cast hu
  have he : (e : ℚ) = ((encodeRoundInt Q t m₁ : ℚ) - Q * centered m₁ / t)
      + ((encodeRoundInt Q t m₂ : ℚ) - Q * centered m₂ / t)
      - ((encodeRoundInt Q t (m₁ + m₂) : ℚ) - Q * centered (m₁ + m₂) / t) := by
    have : (Q : ℚ) * u = Q * (centered m₁ + centered m₂ - centered (m₁ + m₂)) / t := by
      rw [hu']; field_simp
    simp only [e]; push_cast; rw [this]; ring
  have h1 := abs_encodeRoundInt_sub_le Q t m₁
  have h2 := abs_encodeRoundInt_sub_le Q t m₂
  have h3 := abs_encodeRoundInt_sub_le Q t (m₁ + m₂)
  have hbound : |(e : ℚ)| ≤ 3 / 2 := by
    rw [he]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le ((encodeRoundInt Q t m₁ : ℚ) - Q * centered m₁ / t)
      ((encodeRoundInt Q t m₂ : ℚ) - Q * centered m₂ / t)]
  by_contra hcon
  have : (2 : ℤ) ≤ |e| := by omega
  have : (2 : ℚ) ≤ |(e : ℚ)| := by exact_mod_cast this
  linarith

/-- **Lemma** (rounded encoding vs. the FV12 encoding `Δ·[m]_t`). With `Q = Δ·t + r_t(Q)`,
`⌊Q·[m]_t/t⌉ = Δ·[m]_t + ⌊r_t(Q)·[m]_t/t⌉`, and the correction has absolute value at most
`(r_t(Q) + 1)/2`. -/
theorem encodeRoundInt_sub_scale [NeZero t] (m : ZMod t) :
    ∃ d : ℤ, encodeRoundInt Q t m = scale Q t * centered m + d ∧
      2 * |d| ≤ scaleRem Q t + 1 := by
  have ht : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne t)
  have htpos : (0 : ℚ) < t := by positivity
  set y : ℚ := (scaleRem Q t : ℚ) * centered m / t
  have hQ : ((t : ℚ) * scale Q t + scaleRem Q t) = Q := by
    exact_mod_cast scale_mul_add_scaleRem Q t
  have hsplit : (Q : ℚ) * centered m / t = ((scale Q t * centered m : ℤ) : ℚ) + y := by
    rw [← hQ]; simp only [y]; push_cast; field_simp
  refine ⟨round y, ?_, ?_⟩
  · rw [encodeRoundInt, hsplit, round_intCast_add, add_comm]
  · have hm : |(centered m : ℚ)| ≤ t / 2 := by
      have h := natAbs_centered_le m
      have h2 : 2 * (centered m).natAbs ≤ t := by omega
      have : (2 : ℚ) * |(centered m : ℚ)| ≤ t := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
      linarith
    have hy : |y| ≤ (scaleRem Q t : ℚ) / 2 := by
      simp only [y, abs_div, abs_mul, Nat.abs_cast, abs_of_pos htpos]
      rw [div_le_iff₀ htpos]
      have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (scaleRem Q t) : (0 : ℚ) ≤ _)
      calc (scaleRem Q t : ℚ) * |(centered m : ℚ)| ≤ scaleRem Q t * (t / 2) := this
        _ = scaleRem Q t / 2 * t := by ring
    have hr : |(round y : ℚ) - y| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round y
    have : 2 * |(round y : ℚ)| ≤ scaleRem Q t + 1 := by
      have := abs_add_le ((round y : ℚ) - y) y
      simp only [sub_add_cancel] at this
      linarith
    exact_mod_cast this

end FheSchemes
