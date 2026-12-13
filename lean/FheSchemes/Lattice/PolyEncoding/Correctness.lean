/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PolyEncoding.Defs
import FheSchemes.Lattice.Encoding.Rounded.Correctness

/-!
# Correctness of the polynomial encodings

* `decodeLSBPoly_liftCentered_add` ([KPZ21, §2.2.1]): `[m]_t + t·v` decodes to `m` when
  `2t·‖v‖_∞ + t < Q`, i.e. `‖v‖_∞ < Q/(2t) - 1/2` (the BGV decryption condition).
* `decodeMSBPoly_encodeRoundPoly_add` ([KPZ21, §3.1, Eq. (8)]): `⌊Q·[m]_t/t⌉ + v` decodes
  to `m` under the same condition.
* `liftCentered_add` ([KPZ21, §2.2.1]): `[m]_t + [m']_t = [m + m']_t + t·u` with
  `‖u‖_∞ ≤ 1`.
* `encodeRoundPoly_add` ([KPZ21, §3.1]): the rounded encodings add up to the encoding of
  the sum, up to an error of norm `≤ 1`.
* `liftCentered_mul` ([KPZ21, §2.2.1], multiplication in BGV): `[m]_t·[m']_t = [m·m']_t + t·r_m`
  with `‖r_m‖_∞ ≤ N·t/2` (the paper: "`‖r_m‖_∞ ≤ δ_R t/2`" with `δ_R = N`).
* `infNorm_liftCentered_le` : `‖[m]_t‖_∞ ≤ t/2`.
* `encodeRoundPoly_sub_encodeScalePoly` : the [FV12] and [KPZ21] encodings differ by an
  element of norm `≤ (r_t(Q) + 1)/2`.

*Assumption.* `1 < Q` and `1 < t`, so that `R_Q` and `R_t` have exactly `N` coefficients.
-/

namespace FheSchemes

open NegacyclicRing Rq

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

omit [NeZero Q] [NeZero t] [Fact (1 < t)] in
lemma coeff_liftCentered (m : Rq t N) (i : Fin N) :
    coeff (liftCentered Q m) i = ((centered (coeff m i) : ℤ) : ZMod Q) := by
  rw [liftCentered, coeff_ofCoeffs]

omit [NeZero Q] [NeZero t] [Fact (1 < t)] in
lemma coeff_encodeRoundPoly (m : Rq t N) (i : Fin N) :
    coeff (encodeRoundPoly Q m) i = encodeRound Q t (coeff m i) := by
  rw [encodeRoundPoly, coeff_ofCoeffs]

omit [NeZero Q] [NeZero t] [Fact (1 < t)] in
lemma coeff_encodeScalePoly (m : Rq t N) (i : Fin N) :
    coeff (encodeScalePoly Q m) i = encodeMSB Q t (coeff m i) := by
  rw [encodeScalePoly, coeff_ofCoeffs]

omit [NeZero Q] [Fact (1 < Q)] [NeZero t] in
lemma decodeLSBPoly_eq_of_coeff {x : Rq Q N} {m : Rq t N}
    (h : ∀ i, decodeLSB Q t (coeff x i) = coeff m i) : decodeLSBPoly t x = m := by
  rw [decodeLSBPoly, funext h, ofCoeffs_coeff]

omit [NeZero Q] [Fact (1 < Q)] [NeZero t] in
lemma decodeMSBPoly_eq_of_coeff {x : Rq Q N} {m : Rq t N}
    (h : ∀ i, decodeMSB Q t (coeff x i) = coeff m i) : decodeMSBPoly t x = m := by
  rw [decodeMSBPoly, funext h, ofCoeffs_coeff]

omit [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
lemma two_mul_abs_centered_le (x : ZMod t) : 2 * |centered x| ≤ t := by
  have h := natAbs_centered_le x
  rw [Int.abs_eq_natAbs]; omega

/-- **Theorem** (BGV decryption condition, [KPZ21, §2.2.1]: "decryption remains correct as
long as `‖v‖_∞ < Q₀/(2t) - 1/2`"). -/
theorem decodeLSBPoly_liftCentered_add (m : Rq t N) (v : Rq Q N)
    (hv : 2 * t * infNorm v + t < Q) :
    decodeLSBPoly t (liftCentered Q m + (t : Rq Q N) * v) = m := by
  refine decodeLSBPoly_eq_of_coeff fun i => ?_
  have hc : coeff (liftCentered Q m + (t : Rq Q N) * v) i
      = ((t * centered (coeff v i) + centered (coeff m i) : ℤ) : ZMod Q) := by
    rw [map_add, Pi.add_apply, coeff_liftCentered, NegacyclicRing.coeff_natCast_mul]
    push_cast; simp; ring
  rw [hc]
  refine decodeLSB_correct _ _ (centered_cast _) _ ?_
  have h1 := abs_centered_coeff_le v i
  have h2 := two_mul_abs_centered_le (coeff m i)
  have h3 : |(t : ℤ) * centered (coeff v i)| ≤ t * infNorm v := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 := abs_add_le ((t : ℤ) * centered (coeff v i)) (centered (coeff m i))
  have : (2 * t * infNorm v + t : ℤ) < Q := by exact_mod_cast hv
  linarith

/-- **Theorem** ([KPZ21, §3.1, Eq. (8)]). `⌊Q·[m]_t/t⌉ + v` decrypts to `m` when
`‖v‖_∞ < Q/(2t) - 1/2`. -/
theorem decodeMSBPoly_encodeRoundPoly_add (m : Rq t N) (v : Rq Q N)
    (hv : 2 * t * infNorm v + t < Q) :
    decodeMSBPoly t (encodeRoundPoly Q m + v) = m := by
  refine decodeMSBPoly_eq_of_coeff fun i => ?_
  have hc : coeff (encodeRoundPoly Q m + v) i
      = ((encodeRoundInt Q t (coeff m i) + centered (coeff v i) : ℤ) : ZMod Q) := by
    rw [map_add, Pi.add_apply, coeff_encodeRoundPoly, encodeRound]; push_cast; simp
  rw [hc]
  refine decodeMSB_encodeRound _ _ ?_
  have h1 := abs_centered_coeff_le v i
  have : (2 * t * infNorm v + t : ℤ) < Q := by exact_mod_cast hv
  have h3 : (2 * t : ℤ) * |centered (coeff v i)| ≤ 2 * t * infNorm v :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

omit [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- Scalar carry: `[m₁]_t + [m₂]_t = [m₁ + m₂]_t + t·u` with `|u| ≤ 1`. -/
lemma centered_add_eq (m₁ m₂ : ZMod t) :
    ∃ u : ℤ, centered m₁ + centered m₂ = centered (m₁ + m₂) + t * u ∧ |u| ≤ 1 := by
  have h0 : ((centered m₁ + centered m₂ - centered (m₁ + m₂) : ℤ) : ZMod t) = 0 := by
    push_cast; simp
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).1 h0
  refine ⟨u, by linarith, ?_⟩
  have h1 := two_mul_abs_centered_le m₁
  have h2 := two_mul_abs_centered_le m₂
  have h3 := two_mul_abs_centered_le (m₁ + m₂)
  have htu : |(t : ℤ) * u| ≤ |centered m₁| + |centered m₂| + |centered (m₁ + m₂)| := by
    rw [← hu]
    exact (abs_sub _ _).trans (by linarith [abs_add_le (centered m₁) (centered m₂)])
  rw [abs_mul, Nat.abs_cast] at htu
  have htpos : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  by_contra hcon
  have : (2 : ℤ) ≤ |u| := by omega
  nlinarith

omit [Fact (1 < t)] in
/-- **Lemma** ([KPZ21, §2.2.1], addition in BGV): `[m]_t + [m']_t = [m + m']_t + t·u` in `R_Q`
with `‖u‖_∞ ≤ 1`. -/
theorem liftCentered_add (m m' : Rq t N) :
    ∃ u : Rq Q N, liftCentered Q m + liftCentered Q m' = liftCentered Q (m + m') + (t : Rq Q N) * u
      ∧ infNorm u ≤ 1 := by
  choose u hu hb using fun i => centered_add_eq (coeff m i) (coeff m' i)
  refine ⟨ofCoeffs fun i => (u i : ZMod Q), ext_coeff fun i => ?_, ?_⟩
  · rw [map_add, map_add, Pi.add_apply, Pi.add_apply, coeff_liftCentered, coeff_liftCentered,
      coeff_liftCentered, NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs, map_add,
      Pi.add_apply]
    have := congrArg (fun z : ℤ => (z : ZMod Q)) (hu i)
    push_cast at this
    exact this
  · refine infNorm_le_of_coeff u (fun i => by rw [coeff_ofCoeffs]) fun i => ?_
    have := hb i; rw [Int.abs_eq_natAbs] at this; omega

omit [Fact (1 < t)] in
/-- **Lemma** ([KPZ21, §3.1], addition in the improved BFV). -/
theorem encodeRoundPoly_add (m m' : Rq t N) :
    ∃ e : Rq Q N, encodeRoundPoly Q m + encodeRoundPoly Q m' = encodeRoundPoly Q (m + m') + e
      ∧ infNorm e ≤ 1 := by
  choose u e he hb using fun i => encodeRoundInt_add (Q := Q) (coeff m i) (coeff m' i)
  refine ⟨ofCoeffs fun i => (e i : ZMod Q), ext_coeff fun i => ?_, ?_⟩
  · rw [map_add, map_add, Pi.add_apply, Pi.add_apply, coeff_encodeRoundPoly,
      coeff_encodeRoundPoly, coeff_encodeRoundPoly, coeff_ofCoeffs, map_add, Pi.add_apply]
    have := congrArg (fun z : ℤ => (z : ZMod Q)) (he i)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at this
    simpa [encodeRound] using this
  · refine infNorm_le_of_coeff e (fun i => by rw [coeff_ofCoeffs]) fun i => ?_
    have := hb i; rw [Int.abs_eq_natAbs] at this; omega

omit [Fact (1 < t)] in
/-- **Lemma** (the [FV12] encoding is the [KPZ21] encoding up to `(r_t(Q)+1)/2`). -/
theorem encodeRoundPoly_sub_encodeScalePoly (m : Rq t N) :
    2 * infNorm (encodeRoundPoly Q m - encodeScalePoly Q m) ≤ scaleRem Q t + 1 := by
  choose d hd hb using fun i => encodeRoundInt_sub_scale (Q := Q) (coeff m i)
  have : infNorm (encodeRoundPoly Q m - encodeScalePoly Q m) ≤ (scaleRem Q t + 1) / 2 := by
    refine infNorm_le_of_coeff d (fun i => ?_) fun i => ?_
    · rw [map_sub, Pi.sub_apply, coeff_encodeRoundPoly, coeff_encodeScalePoly, encodeRound,
        encodeMSB, hd i]
      push_cast; ring
    · have := hb i; rw [Int.abs_eq_natAbs] at this; omega
  omega

omit [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)] in
lemma liftCentered_eq_ofCoeffs (m : Rq t N) :
    liftCentered Q m = ofCoeffs fun i => ((centered (coeff m i) : ℤ) : ZMod Q) := rfl

omit [Fact (1 < t)] in
/-- `‖[m]_t‖_∞ ≤ t/2`. -/
lemma infNorm_liftCentered_le (m : Rq t N) : infNorm (liftCentered Q m) ≤ t / 2 :=
  infNorm_le_of_coeff (fun i => centered (coeff m i)) (fun i => (coeff_liftCentered m i).symm)
    fun _ => natAbs_centered_le _

/-- **Lemma** ([KPZ21, §2.2.1]: "`[m]_t·[m']_t = [m·m']_t + t·r_m` and `‖r_m‖_∞ ≤ δ_R t/2`").
Here `δ_R = N`, and we prove `2·‖r_m‖_∞ ≤ N·t`. -/
theorem liftCentered_mul (m m' : Rq t N) :
    ∃ r : Rq Q N, liftCentered Q m * liftCentered Q m' = liftCentered Q (m * m') + (t : Rq Q N) * r
      ∧ 2 * infNorm r ≤ N * t := by
  set x : Fin N → ℤ := fun i => centered (coeff m i)
  set y : Fin N → ℤ := fun i => centered (coeff m' i)
  -- the product in `R_t`
  have hmm0 : m * m' = ofCoeffs fun k => ((negConv x y k : ℤ) : ZMod t) := by
    conv_lhs => rw [← ofCoeffs_centered m, ← ofCoeffs_centered m', ofCoeffs_mul]
    congr 1
    exact negConv_map (Int.castRingHom (ZMod t)) x y
  have hmm : coeff (m * m') = fun k => ((negConv x y k : ℤ) : ZMod t) := by
    rw [hmm0, coeff_ofCoeffs]
  -- the product in `R_Q`
  have hQ : liftCentered Q m * liftCentered Q m'
      = ofCoeffs fun k => ((negConv x y k : ℤ) : ZMod Q) := by
    rw [liftCentered_eq_ofCoeffs, liftCentered_eq_ofCoeffs, ofCoeffs_mul]
    congr 1
    exact negConv_map (Int.castRingHom (ZMod Q)) x y
  set z : Fin N → ℤ := fun k => centered (coeff (m * m') k)
  have hdiv : ∀ k, (t : ℤ) ∣ negConv x y k - z k := fun k => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [z, hmm]; push_cast; simp
  choose r hr using hdiv
  refine ⟨ofCoeffs fun k => (r k : ZMod Q), ext_coeff fun k => ?_, ?_⟩
  · rw [hQ, coeff_ofCoeffs, map_add, Pi.add_apply, coeff_liftCentered,
      NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs]
    have : negConv x y k = z k + t * r k := by linarith [hr k]
    rw [this]; push_cast; rfl
  · have hN : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast (Fact.out : 1 < t)
    have hx : ∀ i, |x i| ≤ ((t / 2 : ℕ) : ℤ) := fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _
    have hy : ∀ i, |y i| ≤ ((t / 2 : ℕ) : ℤ) := fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _
    have hh : 2 * ((t / 2 : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.mul_div_le t 2
    have hh0 : (0 : ℤ) ≤ ((t / 2 : ℕ) : ℤ) := by positivity
    have hbound : ∀ k, 2 * (r k).natAbs ≤ N * t := fun k => by
      have hc := abs_negConv_le hx hy k
      have hz : |z k| ≤ ((t / 2 : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _
      have htr : (t : ℤ) * |r k| ≤ N * ((t / 2 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ) + ((t / 2 : ℕ) : ℤ) := by
        have e : (t : ℤ) * r k = negConv x y k - z k := (hr k).symm
        have h1 : |(t : ℤ) * r k| ≤ |negConv x y k| + |z k| := by rw [e]; exact abs_sub _ _
        rw [abs_mul, Nat.abs_cast] at h1
        linarith
      have hNh : (N : ℤ) * ((t / 2 : ℕ) : ℤ) * (2 * ((t / 2 : ℕ) : ℤ)) ≤ N * ((t / 2 : ℕ) : ℤ) * t :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      have a3 : (N : ℤ) * t * (2 * ((t / 2 : ℕ) : ℤ)) ≤ N * t * t :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      have a4 : (2 : ℤ) * t ≤ N * t * t := by
        have : (2 : ℤ) ≤ N * t := by nlinarith
        nlinarith
      have key : (t : ℤ) * (2 * |r k|) ≤ t * (N * t) := by nlinarith
      have : 2 * |r k| ≤ N * t := le_of_mul_le_mul_left key (by omega)
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have : infNorm (ofCoeffs fun k => ((r k : ℤ) : ZMod Q)) ≤ N * t / 2 :=
      infNorm_le_of_coeff r (fun k => by rw [coeff_ofCoeffs]) fun k => by
        have := hbound k; omega
    omega

end FheSchemes
