/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.Theorem32Second
import FheSchemes.Lattice.NTRU.DSPR
import FheSchemes.Common.Probability.Amplify

/-!
# DSPR holds statistically for wide keys ([SS11, Theorem 3.2] ⇒ [LTV12, §2.7.1])

[LTV12, §2.7.1] recalls that DSPR (`Lattice/NTRU/DSPR`) holds unconditionally when `f′, g` are
discrete Gaussians of width `r > √q·poly(n)`, by [SS11]. This file makes that statement precise
for the key distribution of [SS11, Fig. 1] with `p = 2`: `f = 1 + 2f′` and `g` with
`f′ ← D^×_{ℤ^n,σ,z}` conditioned on `f ∈ R_q^×` and `g ← D^×_{ℤ^n,σ}` conditioned on
`g ∈ R_q^×` (both conditionings are part of [SS11, Fig. 1]). Then `h = 2g/f` is the ratio of
[SS11, Theorem 3.2] with `p = 2`, `y_1 = 0`, `y_2 = 1` (`dsprDist_eq_ratioDist`), and

`adv_DSPR ≤ Δ(h, U(R_q^×)) + Δ(U(R_q^×), U(R_q)) ≤ Δ(h, U(R_q^×)) + k_q q^{−d_q}`

(`dsprAdvantage_le`); with the two bounds of Theorem 3.2 this gives `dsprAdvantage_le_first`
and `dsprAdvantage_le_second`. The DSPR distinguisher is compared with uniform on all of
`R_q` ([LTV12, Definition 2.14]), whereas [SS11] compares with `U(R_q^×)`; the term
`1 − |R_q^×|/q^n ≤ k_q q^{−d_q}` accounts for the difference.
-/

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian PMF RLWE

variable {q n : ℕ} [Fact q.Prime] [NeZero n]

/-- The coefficient equivalence `ℤ_q^n ≃ R_q`. -/
noncomputable def coeffEquivRq : (Fin n → ZMod q) ≃ Rq q n :=
  { toFun := ofCoeffs, invFun := coeff, left_inv := coeff_ofCoeffs, right_inv := ofCoeffs_coeff }

/-- `uniformRq` is the uniform distribution on `R_q`. -/
theorem uniformRq_eq : (uniformRq : PMF (Rq q n)) = uniform (Rq q n) := by
  rw [← uniform_map_equiv (coeffEquivRq (q := q) (n := n)), uniformRq, PMF.map]
  rfl

lemma card_Rq : Fintype.card (Rq q n) = q ^ n := by
  rw [← Fintype.card_congr (coeffEquivRq (q := q) (n := n)), Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- **Lemma.** `Δ(U(R_q^×), U(R_q)) = 1 − |R_q^×|/q^n ≤ k_q q^{−d_q}`. -/
theorem tv_units_uniform (F : Factorization q n) :
    tv ((uniform (Rq q n)ˣ).map Units.val) (uniform (Rq q n))
      ≤ ENNReal.ofReal (F.k * F.x) := by
  have h := tv_map_emb_uniform (α := (Rq q n)ˣ) (β := Rq q n) ⟨Units.val, fun _ _ h => Units.ext h⟩
  refine h.trans ?_
  have hq1 : (1 : ℝ) < q := one_lt_q
  have hq0 : (0 : ℝ) < q := by linarith
  have hx0 : 0 < F.x := F.x_pos
  have hx2 : F.x ≤ 1 / 2 := F.x_le_half
  have hqd : (1 : ℝ) ≤ (q : ℝ) ^ F.d := one_le_pow₀ hq1.le
  have hratio : ((Fintype.card (Rq q n)ˣ : ℝ) / Fintype.card (Rq q n)) = (1 - F.x) ^ F.k := by
    have h1 : 1 ≤ q ^ F.d := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
    have hqn' : (q : ℝ) ^ n = ((q : ℝ) ^ F.d) ^ F.k := by rw [← pow_mul, F.d_mul_k]
    rw [card_units F, card_Rq, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
      Nat.cast_pow, hqn', ← div_pow, Factorization.x]
    congr 1
    field_simp
  have hbern : 1 - (1 - F.x) ^ F.k ≤ F.k * F.x := by
    have := one_add_mul_le_pow (a := -F.x) (by linarith) F.k
    rw [← sub_eq_add_neg] at this
    linarith
  have hcard : ((Fintype.card (Rq q n)ˣ : ENNReal) / Fintype.card (Rq q n))
      = ENNReal.ofReal ((1 - F.x) ^ F.k) := by
    rw [← hratio, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcard, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal hbern

omit [NeZero n] in
/-- `2 ∈ R_q^×` for an odd prime `q`. -/
lemma isUnit_two (hq2 : q ≠ 2) : IsUnit (2 : Rq q n) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 2 q).mp this
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := (Fact.out : q.Prime).two_le
    omega
  have := (isUnit_iff_ne_zero.mpr h2).map (algebraMap (ZMod q) (Rq q n))
  rwa [map_ofNat] at this

/-- **Definition** ([SS11, Fig. 1] with `p = 2`). The law of `f′` with `f = 1 + 2f′`:
`f′ ← D_{ℤ^n,σ,z}` conditioned on `1 + 2f′ ∈ R_q^×`, `z = −2⁻¹`. -/
noncomputable def keyDistF {σ : ℝ} (hσ : 0 < σ) (hq2 : q ≠ 2) : PMF (Rz n) :=
  (dgaussX hσ (zOf (isUnit_two (n := n) hq2).unit 1)).map ofCoeffs

/-- **Definition** ([SS11, Fig. 1] with `p = 2`). The law of `g`: `g ← D_{ℤ^n,σ}` conditioned on
`2g ∈ R_q^×`. -/
noncomputable def keyDistG {σ : ℝ} (hσ : 0 < σ) (hq2 : q ≠ 2) : PMF (Rz n) :=
  (dgaussX hσ (zOf (isUnit_two (n := n) hq2).unit 0)).map ofCoeffs

lemma red_ofCoeffs_eq_redHom (v : Fin n → ℤ) : red q (ofCoeffs v : Rz n) = redHom q n v := by
  rw [red_ofCoeffs]; rfl

/-- **Theorem.** The DSPR public key `h = [2g f⁻¹]_q` under the [SS11, Fig. 1] key distribution
is the ratio `(0 + 2g)/(1 + 2f′)` of [SS11, Theorem 3.2]. -/
theorem dsprDist_eq_ratioDist {σ : ℝ} (hσ : 0 < σ) (hq2 : q ≠ 2) :
    dsprDist (q := q) (keyDistF hσ hq2) (keyDistG hσ hq2)
      = ratioDist hσ (isUnit_two (n := n) hq2).unit 0 1 := by
  rw [dsprDist, keyDistF, keyDistG, ratioDist, PMF.bind_comm]
  simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  refine congrArg _ (funext fun f1 => congrArg _ (funext fun f2 => ?_))
  congr 1
  beta_reduce
  rw [dsprKey, ratio, oddKey, map_mul, map_add, map_mul, map_one, map_ofNat,
    red_ofCoeffs_eq_redHom, red_ofCoeffs_eq_redHom, IsUnit.unit_spec, zero_add, add_comm]

/-- **Theorem.** `adv_DSPR ≤ Δ(2g/f, U(R_q^×)) + k_q q^{−d_q}` for the [SS11, Fig. 1] keys. -/
theorem dsprAdvantage_le (F : Factorization q n) {σ : ℝ} (hσ : 0 < σ) (hq2 : q ≠ 2)
    (D : Rq q n → PMF Bool) :
    dsprAdvantage (keyDistF hσ hq2) (keyDistG hσ hq2) D
      ≤ (tv (ratioDist hσ (isUnit_two (n := n) hq2).unit 0 1)
          ((uniform (Rq q n)ˣ).map Units.val)).toReal + F.k * F.x := by
  have hx0 : 0 < F.x := F.x_pos
  rw [dsprAdvantage, dsprDist_eq_ratioDist, uniformRq_eq]
  refine (distAdv_le_tv D _ _).trans ?_
  have htri := tv_triangle (ratioDist hσ (isUnit_two (n := n) hq2).unit 0 1)
    ((uniform (Rq q n)ˣ).map Units.val) (uniform (Rq q n))
  have hfin : ∀ P Q : PMF (Rq q n), tv P Q ≠ ⊤ := fun P Q =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one P Q)
  calc (tv (ratioDist hσ (isUnit_two (n := n) hq2).unit 0 1) (uniform (Rq q n))).toReal
      ≤ (tv (ratioDist hσ (isUnit_two (n := n) hq2).unit 0 1)
          ((uniform (Rq q n)ˣ).map Units.val)
        + tv ((uniform (Rq q n)ˣ).map Units.val) (uniform (Rq q n))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩) htri
    _ = _ + _ := ENNReal.toReal_add (hfin _ _) (hfin _ _)
    _ ≤ _ := add_le_add le_rfl
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (tv_units_uniform F))

/-- **Theorem** (DSPR is statistical, first bound of [SS11, Theorem 3.2]). For
`σ ≥ n√(ln 8nq)·q^{1/2+ε′}`, `adv_DSPR ≤ 2^{10n} q^{−⌊ε′k_q⌋n/k_q} + k_q q^{−d_q}`. -/
theorem dsprAdvantage_le_first (F : Factorization q n) (hirr : Irreducible (negacyclicPoly ℚ n))
    {σ ε' : ℝ} (hσ : 0 < σ) (hε' : 0 < ε') (hε'3 : ε' < 1 / 3)
    (hσB : (n : ℝ) * Real.sqrt (Real.log (8 * n * q)) * (q : ℝ) ^ (1 / 2 + ε') ≤ σ)
    (hq2 : q ≠ 2) (D : Rq q n → PMF Bool) :
    dsprAdvantage (keyDistF hσ hq2) (keyDistG hσ hq2) D
      ≤ 2 ^ (10 * n) * (q : ℝ) ^ (-((⌊ε' * F.k⌋₊ : ℝ) * n / F.k)) + F.k * F.x := by
  refine (dsprAdvantage_le F hσ hq2 D).trans (add_le_add ?_ le_rfl)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (theorem3_2_first F hirr hσ hε' hε'3 hσB _ 0 1)

/-- **Theorem** (DSPR is statistical, second bound of [SS11, Theorem 3.2], with `σ` corrected
by `√n`). For `n ≥ 8`, `2k_qε′ < 1`, `q ≥ n^{k_q/(1−2k_qε′)}` and
`σ ≥ n√(ln 8nq)·q^{(1+k_qε′)/2}`, `adv_DSPR ≤ 2^{10n} q^{−ε′n} + k_q q^{−d_q}`. -/
theorem dsprAdvantage_le_second (F : Factorization q n)
    (hirr : Irreducible (negacyclicPoly ℚ n)) (hn8 : 8 ≤ n)
    {σ ε' : ℝ} (hσ : 0 < σ) (hε' : 0 < ε') (hε'3 : ε' < 1 / 3) (hkε : 2 * F.k * ε' < 1)
    (hq : (n : ℝ) ^ ((F.k : ℝ) / (1 - 2 * F.k * ε')) ≤ q)
    (hσB : (n : ℝ) * Real.sqrt (Real.log (8 * n * q)) * (q : ℝ) ^ ((1 + F.k * ε') / 2) ≤ σ)
    (hq2 : q ≠ 2) (D : Rq q n → PMF Bool) :
    dsprAdvantage (keyDistF hσ hq2) (keyDistG hσ hq2) D
      ≤ 2 ^ (10 * n) * (q : ℝ) ^ (-(ε' * n)) + F.k * F.x := by
  refine (dsprAdvantage_le F hσ hq2 D).trans (add_le_add ?_ le_rfl)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (theorem3_2_second F hirr hn8 hσ hε' hε'3 hkε hq hσB _ 0 1)

end FheSchemes.NTRU.Regularity
