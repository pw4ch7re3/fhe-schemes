/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BFV.Mult.Algorithms
import FheSchemes.Schemes.BFV.Correctness
import FheSchemes.Common.CoeffBound

/-!
# Noise of BFV multiplication ([KPZ21, §3.1, Eq. (10)])

Let `ct, ct'` encrypt `m, m'` under `s` with noise `≤ V, V'`, where `s` is the reduction of an
integer secret `S` with `‖S‖_∞ ≤ B_key`. Write `ṽ = v + ε` for the noise measured against the
rational encoding `(Q/t)·[m]_t` (so `‖ṽ‖_∞ ≤ V + 1/2`) and `k = (ct(S) - (Q/t)[m]_t - ṽ)/Q`
(`‖k‖_∞ ≤ (3 + N·B_key)/2`, as in [KPZ21, §2.2.2]: "`k` and `k'` have their norm bounded by
`(δ_R B_key + 3)/2`"). Then `mul_noise_le` shows that the degree-2 ciphertext `mul t ct ct'`
has noise

  `‖v_mult‖_∞ ≤ N(t/2)(‖ṽ'‖ + ‖ṽ‖) + (t/Q)·N‖ṽ‖‖ṽ'‖ + t·N(‖ṽ‖K' + K‖ṽ'‖)
               + 1/2 + N·B_key/2 + N²B_key²/2 + 1/2`

with `K, K' = (3 + N B_key)/2`. This is [KPZ21, Eq. (10)] with `δ_R = N`, written term by
term (`v_new-tensor + v_r`), plus a final `1/2`: our noise is measured against the rounded
encoding `⌊Q·[m m']_t/t⌉`, the paper's against `(Q/t)·[m m']_t`.

*Assumption.* `2V + 1 ≤ Q` and `2V' + 1 ≤ Q` (implied by correct decryption).
-/

namespace FheSchemes.BFV

open NegacyclicRing PubKeyRLWE Rq

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℚ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℚ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

section Helpers

variable {Q : ℕ}

lemma map_liftZ [Fact (1 < Q)] (x : Rq Q N) : (π Q) (liftZ x) = x := by
  refine ext_coeff fun i => ?_
  rw [coeff_map, liftZ, coeff_ofCoeffs, eq_intCast, centered_cast]

lemma coeff_liftZ (x : Rq Q N) (i : Fin N) : coeff (liftZ x) i = centered (coeff x i) := by
  rw [liftZ, coeff_ofCoeffs]

lemma coeffLe_liftZ_of_infNorm {x : Rq Q N} {b : ℕ} (h : infNorm x ≤ b) :
    CoeffLe (ι (liftZ x)) (b : ℚ) := fun i => by
  rw [coeff_map, coeff_liftZ, eq_intCast, ← Int.cast_abs]
  have := (abs_centered_coeff_le x i).trans (by exact_mod_cast h : (infNorm x : ℤ) ≤ b)
  exact_mod_cast this

lemma coeffLe_liftZ [NeZero Q] (x : Rq Q N) : CoeffLe (ι (liftZ x)) ((Q : ℚ) / 2) := fun i => by
  rw [coeff_map, coeff_liftZ, eq_intCast, ← Int.cast_abs]
  have h := natAbs_centered_le (coeff x i)
  have h2 : 2 * |centered (coeff x i)| ≤ Q := by rw [Int.abs_eq_natAbs]; omega
  have : (2 : ℚ) * |(centered (coeff x i) : ℚ)| ≤ Q := by
    rw [← Int.cast_abs]; exact_mod_cast h2
  rw [Int.cast_abs]; linarith

lemma exists_eq_natCast_mul {n : ℕ} [Fact (1 < n)] (x : NegacyclicRing ℤ N)
    (h : (π n) x = 0) : ∃ y : NegacyclicRing ℤ N, x = (n : NegacyclicRing ℤ N) * y := by
  have hd : ∀ i, (n : ℤ) ∣ coeff x i := fun i => by
    have := congrArg (fun z => coeff z i) h
    simp only [coeff_map, eq_intCast, map_zero, Pi.zero_apply] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 this
  refine ⟨ofCoeffs fun i => coeff x i / n, ext_coeff fun i => ?_⟩
  rw [NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs]
  exact (Int.mul_ediv_cancel' (hd i)).symm

/-- Scaling and rounding: `⌊(t/Q)·x⌉ = (t/Q)·x + R` with `‖R‖_∞ ≤ 1/2`. -/
lemma exists_scaleRound [Fact (1 < Q)] (t : ℕ) (x : NegacyclicRing ℤ N) :
    ∃ D R, (π Q) D = scaleRound Q t x ∧
      ι D = algebraMap ℚ _ ((t : ℚ) / Q) * ι x + R ∧ CoeffLe R (1 / 2) := by
  set D : NegacyclicRing ℤ N := ofCoeffs fun i => scaleRoundInt Q t (coeff x i)
  refine ⟨D, ι D - algebraMap ℚ _ ((t : ℚ) / Q) * ι x, ?_, by ring, fun i => ?_⟩
  · refine ext_coeff fun i => ?_
    rw [coeff_map, scaleRound, coeff_ofCoeffs, coeff_ofCoeffs, eq_intCast]
  · rw [map_sub, Pi.sub_apply, coeff_algebraMap_mul, coeff_map, coeff_map, coeff_ofCoeffs,
      eq_intCast, eq_intCast, scaleRoundInt]
    generalize coeff x i = z
    have := abs_sub_round ((t : ℚ) * (Int.cast z : ℚ) / (Q : ℚ))
    rw [abs_sub_comm] at this
    convert this using 3; ring

/-- The rounded encoding as an integer polynomial. -/
noncomputable def encodeZ (Q : ℕ) {t : ℕ} (m : Rq t N) : NegacyclicRing ℤ N :=
  ofCoeffs fun i => encodeRoundInt Q t (coeff m i)

lemma map_encodeZ [Fact (1 < Q)] {t : ℕ} [Fact (1 < t)] (m : Rq t N) :
    (π Q) (encodeZ Q m) = encodeRoundPoly Q m := by
  refine ext_coeff fun i => ?_
  rw [coeff_map, encodeZ, encodeRoundPoly, coeff_ofCoeffs, coeff_ofCoeffs, eq_intCast]; rfl

/-- `ι ⌊Q·[m]_t/t⌉ = (Q/t)·[m]_t + E` with `‖E‖_∞ ≤ 1/2`. -/
lemma exists_encodeZ {t : ℕ} [Fact (1 < t)] (m : Rq t N) :
    ∃ E, ι (encodeZ Q m) = algebraMap ℚ _ ((Q : ℚ) / t) * ι (liftZ m) + E ∧ CoeffLe E (1 / 2) := by
  refine ⟨ι (encodeZ Q m) - algebraMap ℚ _ ((Q : ℚ) / t) * ι (liftZ m), by ring, fun i => ?_⟩
  rw [map_sub, Pi.sub_apply, coeff_algebraMap_mul, coeff_map, coeff_map, encodeZ,
    coeff_ofCoeffs, coeff_liftZ, eq_intCast, eq_intCast]
  have := abs_encodeRoundInt_sub_le Q t (coeff m i)
  convert this using 2; ring

/-- `[m]_t·[m']_t = [m·m']_t + t·R_m` in `R`. -/
lemma exists_liftZ_mul {t : ℕ} [Fact (1 < t)] (m m' : Rq t N) :
    ∃ Rm, liftZ m * liftZ m' = liftZ (m * m') + (t : NegacyclicRing ℤ N) * Rm := by
  obtain ⟨y, hy⟩ := exists_eq_natCast_mul (n := t) (liftZ m * liftZ m' - liftZ (m * m'))
    (by rw [map_sub, map_mul, map_liftZ, map_liftZ, map_liftZ, sub_self])
  exact ⟨y, by linear_combination hy⟩

lemma infNorm_map_le_of_coeffLe [NeZero Q] [Fact (1 < Q)] {x : NegacyclicRing ℤ N} {b : ℕ}
    (h : CoeffLe (ι x) (b : ℚ)) : infNorm ((π Q) x) ≤ b :=
  infNorm_le_of_coeff (fun i => coeff x i) (fun i => by rw [coeff_map, eq_intCast]) fun i => by
    have := h i
    rw [coeff_map, eq_intCast, ← Int.cast_abs] at this
    have : |coeff x i| ≤ b := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

end Helpers

section Main

variable {Q t : ℕ} [Fact (1 < Q)] [NeZero Q] [Fact (1 < t)] [NeZero t]

set_option maxHeartbeats 1600000 in
/-- **Theorem** (noise of BFV multiplication, [KPZ21, §3.1, Eq. (10)] with `δ_R = N`); see the
module docstring. -/
theorem mul_noise_le {S : NegacyclicRing ℤ N} {Bkey : ℕ} (hS : CoeffLe S (Bkey : ℤ))
    {m m' : Rq t N} {ct ct' : Ct Q N} {V V' : ℕ}
    (h : Encrypts ((π Q) S) m ct V) (h' : Encrypts ((π Q) S) m' ct' V')
    (hV : 2 * V + 1 ≤ Q) (hV' : 2 * V' + 1 ≤ Q) {Bm : ℕ}
    (hBm : (N : ℚ) * (t / 2) * (1 / 2 + V') + N * (1 / 2 + V) * (t / 2)
        + (t / Q) * (N * (1 / 2 + V) * (1 / 2 + V'))
        + t * (N * (1 / 2 + V) * ((3 + N * Bkey) / 2) + N * ((3 + N * Bkey) / 2) * (1 / 2 + V'))
        + (1 / 2 + (N * (1 / 2) * Bkey + N * (1 / 2) * (N * Bkey * Bkey))) + 1 / 2 ≤ Bm) :
    infNorm (noise2 ((π Q) S) (m * m') (mul t ct ct')) ≤ Bm := by
  set s := (π Q) S with hs
  set A := liftZ ct.c0 + liftZ ct.c1 * S with hA
  set A' := liftZ ct'.c0 + liftZ ct'.c1 * S with hA'
  have hπA : (π Q) A = eval s ct := by rw [hA, map_add, map_mul, map_liftZ, map_liftZ]; rfl
  have hπA' : (π Q) A' = eval s ct' := by rw [hA', map_add, map_mul, map_liftZ, map_liftZ]; rfl
  obtain ⟨κ, hκ⟩ := exists_eq_natCast_mul (n := Q) (A - encodeZ Q m - liftZ (noise s m ct))
    (by rw [map_sub, map_sub, hπA, map_encodeZ, map_liftZ, noise]; ring)
  obtain ⟨κ', hκ'⟩ := exists_eq_natCast_mul (n := Q) (A' - encodeZ Q m' - liftZ (noise s m' ct'))
    (by rw [map_sub, map_sub, hπA', map_encodeZ, map_liftZ, noise]; ring)
  obtain ⟨E, hE, hEb⟩ := exists_encodeZ (Q := Q) m
  obtain ⟨E', hE', hEb'⟩ := exists_encodeZ (Q := Q) m'
  obtain ⟨E'', hE'', hEb''⟩ := exists_encodeZ (Q := Q) (m * m')
  obtain ⟨Rm, hRm⟩ := exists_liftZ_mul m m'
  obtain ⟨D0, R0, hπD0, hιD0, hR0⟩ := exists_scaleRound (Q := Q) t (tensorZ ct ct').1
  obtain ⟨D1, R1, hπD1, hιD1, hR1⟩ := exists_scaleRound (Q := Q) t (tensorZ ct ct').2.1
  obtain ⟨D2, R2, hπD2, hιD2, hR2⟩ := exists_scaleRound (Q := Q) t (tensorZ ct ct').2.2
  set Z := Rm + liftZ m * κ' + κ * liftZ m' + (t : NegacyclicRing ℤ N) * κ * κ' with hZ
  set G := D0 + D1 * S + D2 * S ^ 2 - encodeZ Q (m * m') - (Q : NegacyclicRing ℤ N) * Z with hG
  have hπG : (π Q) G = noise2 s (m * m') (mul t ct ct') := by
    have hQz : ((Q : ℕ) : Rq Q N) = 0 := by
      rw [← map_natCast (algebraMap (ZMod Q) (Rq Q N)), ZMod.natCast_self, map_zero]
    rw [hG, map_sub, map_sub, map_add, map_add, map_mul, map_mul, map_pow, hπD0, hπD1, hπD2,
      map_encodeZ, map_mul, map_natCast, hQz, zero_mul, sub_zero]
    rfl
  rw [← hπG]
  refine infNorm_map_le_of_coeffLe ?_
  -- constants in `ℚ[X]/(X^N+1)`
  set a := algebraMap ℚ (NegacyclicRing ℚ N) ((t : ℚ) / Q) with ha
  set b := algebraMap ℚ (NegacyclicRing ℚ N) ((Q : ℚ) / t) with hb
  have hQ0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne t)
  have H1 : a * b = 1 := by rw [ha, hb, ← map_mul, ← map_one (algebraMap ℚ _)]; congr 1; field_simp
  have H2 : a * (Q : NegacyclicRing ℚ N) = (t : NegacyclicRing ℚ N) := by
    rw [ha, ← map_natCast (algebraMap ℚ (NegacyclicRing ℚ N)), ← map_mul,
      ← map_natCast (algebraMap ℚ (NegacyclicRing ℚ N)) t]; congr 1; field_simp
  have H3 : b * (t : NegacyclicRing ℚ N) = (Q : NegacyclicRing ℚ N) := by
    rw [hb, ← map_natCast (algebraMap ℚ (NegacyclicRing ℚ N)), ← map_mul,
      ← map_natCast (algebraMap ℚ (NegacyclicRing ℚ N)) Q]; congr 1; field_simp
  set M := ι (liftZ m)
  set M' := ι (liftZ m')
  set σ := ι S
  set Vt := E + ι (liftZ (noise s m ct))
  set Vt' := E' + ι (liftZ (noise s m' ct'))
  have hιA : ι A = b * M + Vt + (Q : NegacyclicRing ℚ N) * ι κ := by
    have := congrArg ι hκ
    rw [map_sub, map_sub, map_mul, map_natCast, hE] at this
    linear_combination this
  have hιA' : ι A' = b * M' + Vt' + (Q : NegacyclicRing ℚ N) * ι κ' := by
    have := congrArg ι hκ'
    rw [map_sub, map_sub, map_mul, map_natCast, hE'] at this
    linear_combination this
  have hT : ι (tensorZ ct ct').1 + ι (tensorZ ct ct').2.1 * σ + ι (tensorZ ct ct').2.2 * σ ^ 2
      = ι A * ι A' := by
    rw [← map_mul, ← map_mul, ← map_pow, ← map_mul, ← map_add, ← map_add]
    congr 1; simp only [tensorZ, hA, hA']; ring
  have hMM : M * M' = ι (liftZ (m * m')) + (t : NegacyclicRing ℚ N) * ι Rm := by
    have := congrArg ι hRm
    rwa [map_mul, map_add, map_mul, map_natCast] at this
  set W := M * Vt' + Vt * M' + a * (Vt * Vt')
    + (t : NegacyclicRing ℚ N) * (Vt * ι κ' + ι κ * Vt') + (R0 + R1 * σ + R2 * (σ * σ)) - E''
  have hG1 : ι G = a * (ι A * ι A') + (R0 + R1 * σ + R2 * (σ * σ))
      - (b * ι (liftZ (m * m')) + E'')
      - (Q : NegacyclicRing ℚ N) * (ι Rm + M * ι κ' + ι κ * M' + (t : NegacyclicRing ℚ N) * ι κ * ι κ') := by
    rw [hG, hZ]
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
    rw [hιD0, hιD1, hιD2, hE'']
    linear_combination a * hT
  have hexp : a * (ι A * ι A') = b * (M * M') + M * Vt' + Vt * M'
      + (Q : NegacyclicRing ℚ N) * (M * ι κ' + ι κ * M') + a * (Vt * Vt')
      + (t : NegacyclicRing ℚ N) * (Vt * ι κ' + ι κ * Vt')
      + (t : NegacyclicRing ℚ N) * (Q : NegacyclicRing ℚ N) * ι κ * ι κ' := by
    rw [hιA, hιA']
    linear_combination (b * M * M' + M * Vt' + Vt * M'
      + (Q : NegacyclicRing ℚ N) * (M * ι κ' + ι κ * M')) * H1
      + (Vt * ι κ' + ι κ * Vt' + (Q : NegacyclicRing ℚ N) * ι κ * ι κ') * H2
  have hW : ι G = W := by
    rw [hG1, hexp, hMM]
    linear_combination ι Rm * H3
  rw [hW]
  -- bounds
  have hM : CoeffLe M ((t : ℚ) / 2) := coeffLe_liftZ m
  have hM' : CoeffLe M' ((t : ℚ) / 2) := coeffLe_liftZ m'
  have hVt : CoeffLe Vt (1 / 2 + V) := hEb.add (coeffLe_liftZ_of_infNorm h)
  have hVt' : CoeffLe Vt' (1 / 2 + V') := hEb'.add (coeffLe_liftZ_of_infNorm h')
  have hσ : CoeffLe σ (Bkey : ℚ) := by
    have := hS.map_intCast; simpa using this
  have hKb : ∀ {κ₀ A₀ : NegacyclicRing ℤ N} {mm : Rq t N} {ct₀ : Ct Q N} {V₀ : ℕ},
      A₀ = liftZ ct₀.c0 + liftZ ct₀.c1 * S → Encrypts s mm ct₀ V₀ → 2 * V₀ + 1 ≤ Q →
      A₀ - encodeZ Q mm - liftZ (noise s mm ct₀) = (Q : NegacyclicRing ℤ N) * κ₀ →
      CoeffLe (ι κ₀) ((3 + N * Bkey) / 2) := by
    intro κ₀ A₀ mm ct₀ V₀ hA₀ hV₀ hV₀Q hκ₀
    obtain ⟨E₀, hE₀, hEb₀⟩ := exists_encodeZ (Q := Q) mm
    have hb' : |(Q : ℚ) / t| * ((t : ℚ) / 2) = Q / 2 := by
      rw [abs_of_nonneg (by positivity)]; field_simp
    have hX : CoeffLe ((Q : NegacyclicRing ℚ N) * ι κ₀)
        ((Q : ℚ) / 2 + N * ((Q : ℚ) / 2) * Bkey + (Q / 2 + 1 / 2) + V₀) := by
      have := congrArg ι hκ₀
      rw [map_sub, map_sub, map_mul, map_natCast, hA₀, map_add, map_mul, hE₀] at this
      rw [← this]
      have hEnc := ((coeffLe_liftZ (Q := t) mm).smul ((Q : ℚ) / t)).add hEb₀
      rw [hb'] at hEnc
      exact (((coeffLe_liftZ ct₀.c0).add ((coeffLe_liftZ ct₀.c1).mul hσ)).sub hEnc).sub
        (coeffLe_liftZ_of_infNorm hV₀)
    intro i
    have hi := hX i
    rw [NegacyclicRing.coeff_natCast_mul, abs_mul, Nat.abs_cast] at hi
    have hQpos : (0 : ℚ) < Q := by positivity
    have hVQ : (2 * V₀ + 1 : ℚ) ≤ Q := by exact_mod_cast hV₀Q
    have hle : (Q : ℚ) * |coeff (ι κ₀) i| ≤ Q * ((3 + N * Bkey) / 2) := by
      refine hi.trans ?_
      nlinarith
    exact le_of_mul_le_mul_left hle hQpos
  have hκb := hKb hA h hV hκ
  have hκb' := hKb hA' h' hV' hκ'
  have hbound := (((((hM.mul hVt').add (hVt.mul hM')).add ((hVt.mul hVt').smul ((t : ℚ) / Q))).add
    (by
      have := ((hVt.mul hκb').add (hκb.mul hVt')).smul (t : ℚ)
      rwa [map_natCast] at this)).add ((hR0.add (hR1.mul hσ)).add (hR2.mul (hσ.mul hσ)))).sub hEb''
  refine hbound.mono ?_
  rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ t / Q), abs_of_nonneg (by positivity : (0 : ℚ) ≤ t)]
  linarith [hBm]

end Main

end FheSchemes.BFV
