/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.Basic
import FheSchemes.Schemes.NTRU.YASHE.Mult

/-!
# NTRU-ν-um: modulus switching of NTRU ciphertexts ([Klu22, Lemma 6])

`ModSwitch(c, q) = ⌊(q/Q)·c⌉` maps a key-dependent encryption of `m` modulo `Q`
(`f·c = Δ_Q m + e`) to one modulo `q` (`f·c' = Δ_q m + e'`). Writing `C`, `C'` for the integer
lifts and `K` for the multiple of `Q` with `f C = Δ_Q m + e + Q K`, the new noise satisfies
the exact identity

  `Q·e' = f·(Q C' - q C) + q·e + (q Δ_Q - Q Δ_q)·m`,

hence (`|Q C'_i - q C_i| ≤ Q/2`, `|q Δ_Q - Q Δ_q| ≤ Q` for `q ≤ Q`, `|m_i| ≤ t/2`)

  `2Q‖e'‖_∞ ≤ Q·N·‖f‖_∞ + 2q‖e‖_∞ + Q·t`,

i.e. `‖e'‖_∞ ≤ (q/Q)‖e‖_∞ + N‖f‖_∞/2 + t/2`. [Klu22, Lemma 6] states the variance `(q/Q)²σ²`
and `U(c') ≤ (q/Q)U(c) + 1` for the rounding part; its worst-case counterpart is the term
`N‖f‖_∞/2` (the rounding error `r'` of `c'` is multiplied by `f` at decryption). The term `t/2`
comes from `Δ_q ≠ (q/Q)Δ_Q` when `t ∤ Q` or `t ∤ q`, which the paper's `(Q/t)·m` notation hides;
it vanishes when `t` divides both moduli.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q q N t : ℕ} [NeZero N]

/-- `|q Δ_Q − Q Δ_q| ≤ Q` for `q ≤ Q`. -/
lemma abs_scale_diff_le (hQ : 0 < Q) (hqQ : q ≤ Q) (ht : 0 < t) :
    |(q : ℤ) * scale Q t - Q * scale q t| ≤ Q := by
  have h1 : (t : ℤ) * scale Q t + scaleRem Q t = Q := by exact_mod_cast scale_mul_add_scaleRem Q t
  have h2 : (t : ℤ) * scale q t + scaleRem q t = q := by exact_mod_cast scale_mul_add_scaleRem q t
  have r1 : (scaleRem Q t : ℤ) < t := by exact_mod_cast Nat.mod_lt Q ht
  have r2 : (scaleRem q t : ℤ) < t := by exact_mod_cast Nat.mod_lt q ht
  have r1' : (0 : ℤ) ≤ scaleRem Q t := by positivity
  have r2' : (0 : ℤ) ≤ scaleRem q t := by positivity
  have hq : (q : ℤ) ≤ Q := by exact_mod_cast hqQ
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have key : (t : ℤ) * ((q : ℤ) * scale Q t - Q * scale q t)
      = Q * scaleRem q t - q * scaleRem Q t := by linear_combination (q : ℤ) * h1 - (Q : ℤ) * h2
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have p1 : (q : ℤ) * scaleRem Q t ≤ Q * scaleRem Q t := mul_le_mul_of_nonneg_right hq r1'
  have p2 : (Q : ℤ) * scaleRem Q t < Q * t := mul_lt_mul_of_pos_left r1 hQ'
  have p3 : (0 : ℤ) ≤ Q * scaleRem q t := mul_nonneg hQ'.le r2'
  have p4 : (Q : ℤ) * scaleRem q t < Q * t := mul_lt_mul_of_pos_left r2 hQ'
  have p5 : (0 : ℤ) ≤ q * scaleRem Q t := mul_nonneg hq0 r1'
  have lo : -((Q : ℤ) * t) < (t : ℤ) * ((q : ℤ) * scale Q t - Q * scale q t) := by
    rw [key]; linarith
  have hi : (t : ℤ) * ((q : ℤ) * scale Q t - Q * scale q t) < Q * t := by
    rw [key]; linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **Theorem** ([Klu22, Lemma 6], worst case, any integer message lift). If `f·c = Δ_Q u + e`
modulo `Q` with `‖u‖_∞ ≤ U`, `‖e‖_∞ ≤ E`, `‖f‖_∞ ≤ B_f` and `q ≤ Q`, then
`f·ModSwitch(c, q) = Δ_q u + e'` modulo `q` with `‖e'‖_∞ ≤ E'` for any `E'` with
`Q N B_f + 2qE + 2QU ≤ 2Q E'`. -/
theorem IsNtru.modSwitch_lift [NeZero Q] [Fact (1 < Q)] [Fact (1 < q)] [NeZero t] (hqQ : q ≤ Q)
    {f u : Rz N} {c : Rq Q N} {E Bf U E' : ℤ}
    (h : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hu : ∀ i, |coeff u i| ≤ U)
    (hE' : (Q : ℤ) * (N * Bf) + 2 * q * E + 2 * Q * U ≤ 2 * Q * E') :
    IsNtru f (NTRUnu.modSwitch Q q c) (red q (((scale q t : ℤ) : Rz N) * u)) E' := by
  obtain ⟨e, hc, hb⟩ := h
  set C : Rz N := liftC c
  set C' : Rz N := ofCoeffs fun i => round ((q : ℚ) * (centered (coeff c i) : ℚ) / Q)
  set M : Rz N := u
  have hC' : red q C' = NTRUnu.modSwitch Q q c := by
    rw [red_ofCoeffs]; rfl
  have hred : red Q (f * C - ((scale Q t : ℤ) : Rz N) * M - e) = 0 := by
    rw [map_sub, map_sub, map_mul, red_liftC, hc]; ring
  obtain ⟨K, hK⟩ := exists_eq_qCast_mul hred
  set e' : Rz N := f * C' - ((scale q t : ℤ) : Rz N) * M - ((q : ℤ) : Rz N) * K
  refine ⟨e', ?_, fun i => ?_⟩
  · rw [← hC', ← map_mul]
    have : f * C' = ((scale q t : ℤ) : Rz N) * M + e' + ((q : ℤ) : Rz N) * K := by
      simp only [e']; ring
    rw [this, map_add, red_qCast, add_zero, map_add]
  · set D : Rz N := ((Q : ℤ) : Rz N) * C' - ((q : ℤ) : Rz N) * C
    have hid : ((Q : ℤ) : Rz N) * e' = f * D + ((q : ℤ) : Rz N) * e
        + (((q : ℤ) * scale Q t - Q * scale q t : ℤ) : Rz N) * M := by
      simp only [e', D]; push_cast at hK ⊢
      linear_combination (↑q : Rz N) * hK
    -- bound on `D`
    have hD : ∀ j, |coeff (2 * D) j| ≤ (Q : ℤ) := by
      intro j
      have hQ0 : (0 : ℚ) < Q := by exact_mod_cast Nat.pos_of_neZero Q
      have hr := abs_sub_round ((q : ℚ) * (centered (coeff c j) : ℚ) / Q)
      have hcoef : coeff (2 * D) j = 2 * ((Q : ℤ) * round ((q : ℚ) * (centered (coeff c j) : ℚ) / Q)
          - q * centered (coeff c j)) := by
        simp only [D, C', C, liftC, LTV.coeff_two_mul, map_sub, Pi.sub_apply,
          LTV.coeff_intCast_mul, coeff_ofCoeffs]
      rw [hcoef]
      have : |((2 * ((Q : ℤ) * round ((q : ℚ) * (centered (coeff c j) : ℚ) / Q)
          - q * centered (coeff c j)) : ℤ) : ℚ)| ≤ Q := by
        push_cast
        rw [abs_mul, abs_two]
        have e1 : (Q : ℚ) * (round ((q : ℚ) * (centered (coeff c j) : ℚ) / Q) : ℚ)
            - q * (centered (coeff c j) : ℚ)
            = Q * ((round ((q : ℚ) * (centered (coeff c j) : ℚ) / Q) : ℚ)
              - (q : ℚ) * (centered (coeff c j) : ℚ) / Q) := by
          field_simp
        rw [e1, abs_mul, abs_of_pos hQ0, abs_sub_comm]
        nlinarith
      exact_mod_cast this
    have t1 : |coeff (f * (2 * D)) i| ≤ N * Bf * Q := abs_coeff_mul_le hf hD i
    have t1' : coeff (f * (2 * D)) i = 2 * coeff (f * D) i := by
      rw [mul_left_comm, LTV.coeff_two_mul]
    have t2 : |coeff (((q : ℤ) : Rz N) * e) i| ≤ q * E := by
      rw [LTV.coeff_intCast_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
      exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
    have t3 : 2 * |coeff ((((q : ℤ) * scale Q t - Q * scale q t : ℤ) : Rz N) * M) i| ≤ 2 * Q * U := by
      rw [LTV.coeff_intCast_mul, abs_mul]
      have a1 := abs_scale_diff_le (t := t) (Nat.pos_of_neZero Q) hqQ (Nat.pos_of_neZero t)
      have a2 := hu i
      have hU : 0 ≤ U := le_trans (abs_nonneg _) a2
      calc 2 * (|(q : ℤ) * scale Q t - Q * scale q t| * |coeff M i|)
          ≤ 2 * ((Q : ℤ) * U) := by gcongr
      _ = 2 * Q * U := by ring
    have hcoeff : (Q : ℤ) * coeff e' i = coeff (f * D) i + coeff (((q : ℤ) : Rz N) * e) i
        + coeff ((((q : ℤ) * scale Q t - Q * scale q t : ℤ) : Rz N) * M) i := by
      rw [← LTV.coeff_intCast_mul, hid, map_add, map_add, Pi.add_apply, Pi.add_apply]
    have hQ0 : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_neZero Q
    have : 2 * Q * |coeff e' i| ≤ 2 * Q * E' := by
      have hab : (Q : ℤ) * |coeff e' i| = |(Q : ℤ) * coeff e' i| := by
        rw [abs_mul, abs_of_pos hQ0]
      have := abs_add_le (coeff (f * D) i + coeff (((q : ℤ) : Rz N) * e) i)
        (coeff ((((q : ℤ) * scale Q t - Q * scale q t : ℤ) : Rz N) * M) i)
      have := abs_add_le (coeff (f * D) i) (coeff (((q : ℤ) : Rz N) * e) i)
      rw [hcoeff] at hab
      rw [t1', abs_mul, abs_two] at t1
      linarith
    exact le_of_mul_le_mul_left this (by positivity)

/-- **Theorem** ([Klu22, Lemma 6], worst case). If `c` encrypts `m` key-dependently modulo `Q`
with noise at most `E`, `‖f‖_∞ ≤ B_f` and `q ≤ Q`, then `ModSwitch(c, q)` encrypts `m`
modulo `q` with noise at most any `E'` with `Q N B_f + 2qE + Q t ≤ 2Q E'`. -/
theorem IsNtru.modSwitch [NeZero Q] [Fact (1 < Q)] [Fact (1 < q)] [NeZero t] (hqQ : q ≤ Q)
    {f : Rz N} {c : Rq Q N} {m : Fin N → ZMod t} {E Bf E' : ℤ}
    (h : IsNtru f c (encodeMSBPoly (q := Q) t m) E) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hE' : (Q : ℤ) * (N * Bf) + 2 * q * E + Q * t ≤ 2 * Q * E') :
    IsNtru f (NTRUnu.modSwitch Q q c) (encodeMSBPoly (q := q) t m) E' := by
  rw [encodeMSBPoly_eq_red] at h ⊢
  refine h.modSwitch_lift hqQ hf (abs_coeff_liftMsg_le m) ?_
  have a3 : 2 * ((t / 2 : ℕ) : ℤ) ≤ t := by
    have := Nat.mul_div_le t 2; omega
  have hQ0 : (0 : ℤ) ≤ Q := by positivity
  nlinarith

end FheSchemes.NTRU.NTRUnu
