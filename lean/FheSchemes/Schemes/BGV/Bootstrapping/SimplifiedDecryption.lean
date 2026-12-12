/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Correctness
import FheSchemes.Lattice.Bootstrapping.RoundDown
import FheSchemes.Lattice.IntLift

/-!
# BGV simplified decryption ([GV23, §3.2, Eq. (8); §3.3, Eqs. (10), (11)])

[GV23, §3.2]: "We start from a ciphertext encrypted with respect to a modulus
`q = 1 (mod p^e)` … the BGV ciphertext `(c₀, c₁)` can then be decrypted as
`c'_i ← [p^{e-r}c_i]_q`, `w ← [c'₀ + c'₁·s]_{p^e}` and `m ← [⌊w/p^{e-r}⌉]_{p^r}`."
This is the function that bootstrapping evaluates homomorphically.

[GV23, §3.3]: with `u = c'₀ + c'₁·s = p^{e-r}(m + p^r e) + q·k`, `w = [p^{e-r}m + k]_{p^e}`
(using `q ≡ 1 mod p^e`), and decryption is correct if `‖k‖_∞ < p^{e-r}/2`, which follows from
`‖(c'₀ + c'₁s)/q‖_∞ + ‖p^{e-r}m/q‖_∞ + ‖p^e e/q‖_∞ < p^{e-r}/2` (Eq. (11), before dropping the
"negligible" middle term).

We write `a = p^{e-r}`, `t = p^r`, `P = p^e = a·t` and keep them general. The secret is an
integer polynomial `S`, reduced modulo `q` for the ciphertext and modulo `P` for `w`.
`simpDec_correct` proves Eq. (8) correct under Eq. (11) multiplied by `2q`:
`2|u_i| + a·t + 2P·B < q·a`, where `u = [c'₀]_q + [c'₁]_q·S` and `B` bounds the BGV noise.
-/

namespace FheSchemes.BGV

open NegacyclicRing Canonical IntLift

variable {N : ℕ} [NeZero N]

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Algorithm** (`c'_i = [p^{e-r}c_i]_q`, [GV23, Eq. (8)]). -/
noncomputable def scaleUp {q : ℕ} (a : ℕ) (ct : Ct q N) : Ct q N :=
  ⟨(a : Rq q N) * ct.c0, (a : Rq q N) * ct.c1⟩

/-- **Algorithm** (simplified decryption, [GV23, Eq. (8)]). `sP` is the secret modulo `P`. -/
noncomputable def simpDec {q : ℕ} (a t P : ℕ) (sP : Rq P N) (ct : Ct q N) : Rq t N :=
  roundDown a t ((π P) (liftZ (scaleUp a ct).c0) + (π P) (liftZ (scaleUp a ct).c1) * sP)

/-- **Theorem** ([GV23, §3.3, Eqs. (10), (11)]). -/
theorem simpDec_correct {q t a P : ℕ} [Fact (1 < q)] [Fact (1 < t)] [Fact (1 < P)]
    (ha : 0 < a) (hP : P = a * t) (hq : ((q : ℤ) : ZMod P) = 1)
    {S : NegacyclicRing ℤ N} {m : Rq t N} {ct : Ct q N} {B : ℕ}
    (h : Encrypts t ((π q) S) m ct B)
    (hb : ∀ i, 2 * |coeff (liftZ (scaleUp a ct).c0 + liftZ (scaleUp a ct).c1 * S) i|
      + a * t + 2 * P * B < q * a) :
    simpDec a t P ((π P) S) ct = m := by
  obtain ⟨v, hv, hvB⟩ := h
  set u := liftZ (scaleUp a ct).c0 + liftZ (scaleUp a ct).c1 * S with hu
  set Lm : NegacyclicRing ℤ N := ofCoeffs fun i => centered (coeff m i) with hLm
  have hπLm : (π q) Lm = liftCentered q m := by
    rw [hLm, map_ofCoeffs]; rfl
  -- `u = a·([m]_t + t·[v]_q) + q·K`
  obtain ⟨K, hK⟩ := exists_eq_natCast_mul (q := q)
    (u - (a : NegacyclicRing ℤ N) * (Lm + (t : NegacyclicRing ℤ N) * liftZ v)) (by
      rw [map_sub, hu, map_add, map_mul, map_liftZ, map_liftZ, map_mul, map_add, map_mul,
        map_natCast, map_natCast, map_liftZ, hπLm, ← hv]
      simp only [scaleUp, PubKeyRLWE.eval]; ring)
  have hw : (π P) (liftZ (scaleUp a ct).c0) + (π P) (liftZ (scaleUp a ct).c1) * (π P) S
      = (π P) ((a : NegacyclicRing ℤ N) * Lm + K) := by
    have hqP : (π P) (q : NegacyclicRing ℤ N) = 1 := by
      rw [map_natCast]
      have : ((q : ℕ) : ZMod P) = 1 := by exact_mod_cast hq
      rw [← map_natCast (algebraMap (ZMod P) (Rq P N)), this, map_one]
    have hPP : (π P) ((a * t : ℕ) : NegacyclicRing ℤ N) = 0 := by
      rw [map_natCast, ← hP, ← map_natCast (algebraMap (ZMod P) (Rq P N)), ZMod.natCast_self,
        map_zero]
    have hu' : u = (a : NegacyclicRing ℤ N) * Lm + ((a * t : ℕ) : NegacyclicRing ℤ N) * liftZ v
        + (q : NegacyclicRing ℤ N) * K := by
      push_cast; linear_combination hK
    have e1 : (π P) (liftZ (scaleUp a ct).c0) + (π P) (liftZ (scaleUp a ct).c1) * (π P) S
        = (π P) u := by rw [hu, map_add, map_mul]
    rw [e1, hu']
    simp only [map_add, map_mul, hqP, one_mul]
    rw [hPP, zero_mul, add_zero]
  rw [simpDec, hw]
  refine roundDown_eq ha hP m K fun i => ?_
  -- `2|K_i| < a` from Eq. (11)
  have hKi : (q : ℤ) * coeff K i = coeff u i - a * coeff Lm i - (a * t : ℕ) * coeff (liftZ v) i := by
    have := congrArg (fun x => coeff x i) hK
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, NegacyclicRing.coeff_natCast_mul]
      at this
    push_cast; linear_combination -this
  have hm : 2 * |coeff Lm i| ≤ t := by
    rw [hLm, coeff_ofCoeffs, Int.abs_eq_natAbs]
    have := natAbs_centered_le (coeff m i); omega
  have hvi : |coeff (liftZ v) i| ≤ B := by
    rw [coeff_liftZ, Int.abs_eq_natAbs]
    exact_mod_cast (Rq.natAbs_centered_coeff_le_infNorm v i).trans hvB
  have hbi := hb i
  have hq0 : (0 : ℤ) < q := by have := (Fact.out : 1 < q); omega
  have h1 : (q : ℤ) * (2 * |coeff K i|) ≤ 2 * |coeff u i| + a * t + 2 * P * B := by
    have : (q : ℤ) * |coeff K i| ≤ |coeff u i| + a * |coeff Lm i| + P * |coeff (liftZ v) i| := by
      have h2 : |(q : ℤ) * coeff K i| = q * |coeff K i| := by rw [abs_mul, abs_of_pos hq0]
      rw [← h2, hKi, hP]
      push_cast
      calc |coeff u i - a * coeff Lm i - (a * t) * coeff (liftZ v) i|
          ≤ |coeff u i| + |(a : ℤ) * coeff Lm i| + |(a * t : ℤ) * coeff (liftZ v) i| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = _ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a),
              abs_of_nonneg (by positivity : (0 : ℤ) ≤ a * t)]
    have ha0 : (0 : ℤ) ≤ a := by positivity
    nlinarith
  nlinarith
end FheSchemes.BGV
