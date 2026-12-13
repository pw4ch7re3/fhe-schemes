/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Mult.Correctness
import FheSchemes.Lattice.Bootstrapping.RoundDown

/-!
# BFV simplified decryption ([GV23, §3.2, Eq. (9); §3.3, Eq. (12)])

[GV23, §3.2]: "If we start from a ciphertext with respect to a modulus `q`, then the BFV
ciphertext `(c₀, c₁)` can be decrypted via a standard scale-and-round procedure":
`c'_i ← [⌊(p^e/q)·c_i⌉]_{p^e}`, `w ← [c'₀ + c'₁·s]_{p^e}` and `m ← [⌊w/p^{e-r}⌉]_{p^r}`.
"The first step can be interpreted as modulus switching from `q` to `p^e`", and the last two
steps are the BGV ones (`FheSchemes.roundDown`).

[GV23, §3.3]: with the rounding errors `d_i = c'_i - (p^e/q)·c_i`,
`w = p^{e-r}m + (d₀ + d₁·s) + p^e e/q (mod p^e)`, and decryption is correct if
`‖d₀ + d₁·s‖_∞ + ‖p^e e/q‖_∞ < p^{e-r}/2` (Eq. (12)).

As for BGV we write `a = p^{e-r}`, `t = p^r`, `P = p^e = a·t`. The ciphertext is a [KPZ21] BFV
ciphertext (`BFV.Encrypts`, noise measured against `⌊Q·[m]_t/t⌉`, `Q` the ciphertext modulus).
Since that encoding differs from the paper's `(Q/t)·[m]_t` (Eq. (2)) by at most `1/2`, the noise
term of Eq. (12) becomes `(P/Q)·(B + 1/2)`. The rounding errors are taken on the centered lifts
`[c_i]_Q`, and the secret is an integer polynomial `S`.
-/

namespace FheSchemes.BFV

open NegacyclicRing PubKeyRLWE Rq

variable {N : ℕ} [NeZero N]

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Algorithm** (`⌊(P/Q)·[c]_Q⌉ ∈ R`, the integer part of the first step of [GV23, Eq. (9)]). -/
noncomputable def scaleDownZ {Q : ℕ} (P : ℕ) (c : Rq Q N) : NegacyclicRing ℤ N :=
  ofCoeffs fun i => scaleRoundInt Q P (coeff (liftZ c) i)

/-- **Algorithm** (`c'_i ← [⌊(p^e/q)·c_i⌉]_{p^e}`, [GV23, Eq. (9)]). -/
noncomputable def scaleDown {Q : ℕ} (P : ℕ) (ct : Ct Q N) : Ct P N :=
  ⟨(π P) (scaleDownZ P ct.c0), (π P) (scaleDownZ P ct.c1)⟩

/-- **Algorithm** (simplified decryption, [GV23, Eq. (9)]). `sP` is the secret modulo `P`. -/
noncomputable def simpDec {Q : ℕ} (a t P : ℕ) (sP : Rq P N) (ct : Ct Q N) : Rq t N :=
  roundDown a t (eval sP (scaleDown P ct))

/-- **Theorem** ([GV23, §3.3, Eq. (12)]). The hypothesis `hb` is Eq. (12) coefficientwise: the
first term is the `i`-th coefficient of `d₀ + d₁·S`, the second bounds `(P/Q)·e`. -/
theorem simpDec_correct {Q t a P : ℕ} [Fact (1 < Q)] [Fact (1 < t)] [Fact (1 < P)]
    (ha : 0 < a) (hP : P = a * t)
    {S : NegacyclicRing ℤ N} {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts ((π Q) S) m ct B)
    (hb : ∀ i, |((coeff (scaleDownZ P ct.c0 + scaleDownZ P ct.c1 * S) i : ℤ) : ℚ)
        - (P : ℚ) / Q * (coeff (liftZ ct.c0 + liftZ ct.c1 * S) i : ℤ)|
      + (P : ℚ) / Q * (B + 1 / 2) < a / 2) :
    simpDec a t P ((π P) S) ct = m := by
  set A := liftZ ct.c0 + liftZ ct.c1 * S with hA
  set D := scaleDownZ P ct.c0 + scaleDownZ P ct.c1 * S with hD
  set v := noise ((π Q) S) m ct with hv
  set Lm : NegacyclicRing ℤ N := ofCoeffs fun i => centered (coeff m i) with hLm
  -- `A = ⌊Q·[m]_t/t⌉ + [v]_Q + Q·K`
  have hR : (π Q) (encodeZ Q m + liftZ v) = eval ((π Q) S) ct := by
    rw [map_add, map_encodeZ, map_liftZ, hv, ← eval_eq_encode_add_noise]
  have hL : (π Q) A = eval ((π Q) S) ct := by
    rw [hA, map_add, map_mul, map_liftZ, map_liftZ]; rfl
  obtain ⟨K, hK⟩ := exists_eq_natCast_mul (n := Q) (A - (encodeZ Q m + liftZ v)) (by
    rw [map_sub, hL, hR, sub_self])
  set k := D - (a : NegacyclicRing ℤ N) * Lm - (P : NegacyclicRing ℤ N) * K with hk
  have hw : eval ((π P) S) (scaleDown P ct) = (π P) ((a : NegacyclicRing ℤ N) * Lm + k) := by
    have hPP : (π P) (P : NegacyclicRing ℤ N) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap (ZMod P) (Rq P N)), ZMod.natCast_self, map_zero]
    have : (a : NegacyclicRing ℤ N) * Lm + k = D - (P : NegacyclicRing ℤ N) * K := by
      rw [hk]; ring
    rw [this, map_sub, map_mul, hPP, zero_mul, sub_zero, hD, map_add, map_mul]
    rfl
  rw [simpDec, hw]
  refine roundDown_eq ha hP m k fun i => ?_
  -- coefficientwise bound
  have hki : coeff k i = coeff D i - a * coeff Lm i - P * coeff K i := by
    rw [hk]; simp only [map_sub, Pi.sub_apply, NegacyclicRing.coeff_natCast_mul]
  have hAi : coeff A i = encodeRoundInt Q t (coeff m i) + coeff (liftZ v) i + Q * coeff K i := by
    have := congrArg (fun x => coeff x i) hK
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, NegacyclicRing.coeff_natCast_mul,
      encodeZ, coeff_ofCoeffs] at this
    linear_combination this
  have hE := abs_encodeRoundInt_sub_le Q t (coeff m i)
  have hvB : infNorm v ≤ B := h
  have hvB' : ((infNorm v : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hvB
  have h4 : |coeff (liftZ v) i| ≤ (B : ℤ) := by
    rw [coeff_liftZ]; exact (abs_centered_coeff_le v i).trans hvB'
  have hvi : |((coeff (liftZ v) i : ℤ) : ℚ)| ≤ B := by
    have h5 : ((|coeff (liftZ v) i| : ℤ) : ℚ) ≤ ((B : ℤ) : ℚ) := Int.cast_le.2 h4
    rwa [Int.cast_abs, Int.cast_natCast] at h5
  have hLmi : coeff Lm i = centered (coeff m i) := by rw [hLm, coeff_ofCoeffs]
  have hbi := hb i
  have hQ0 : (0 : ℚ) < Q := by have := (Fact.out : 1 < Q); exact_mod_cast (by omega : 0 < Q)
  have ht0 : (0 : ℚ) < t := by have := (Fact.out : 1 < t); exact_mod_cast (by omega : 0 < t)
  have hPQ : (0 : ℚ) ≤ P / Q := by positivity
  -- `k_i = (D_i - (P/Q)A_i) + (P/Q)(E_i - Q[m]_t/t) + (P/Q)v_i`
  have hkq : ((coeff k i : ℤ) : ℚ) = (((coeff D i : ℤ) : ℚ) - P / Q * ((coeff A i : ℤ) : ℚ))
      + P / Q * ((encodeRoundInt Q t (coeff m i) : ℚ) - Q * centered (coeff m i) / t)
      + P / Q * ((coeff (liftZ v) i : ℤ) : ℚ) := by
    rw [hki, hAi, hLmi, hP]; push_cast; field_simp; ring
  have h1 : |((coeff k i : ℤ) : ℚ)| < a / 2 := by
    rw [hkq]
    calc _ ≤ |((coeff D i : ℤ) : ℚ) - P / Q * ((coeff A i : ℤ) : ℚ)|
          + |P / Q * ((encodeRoundInt Q t (coeff m i) : ℚ) - Q * centered (coeff m i) / t)|
          + |P / Q * ((coeff (liftZ v) i : ℤ) : ℚ)| := abs_add_three _ _ _
      _ ≤ |((coeff D i : ℤ) : ℚ) - P / Q * ((coeff A i : ℤ) : ℚ)| + P / Q * (B + 1 / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hPQ]; nlinarith
      _ < a / 2 := hbi
  have : (2 * |((coeff k i : ℤ) : ℚ)| : ℚ) < a := by linarith
  exact_mod_cast this

end FheSchemes.BFV
