/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.YASHE.Correctness

/-!
# YASHE multiplication ([LN14, §2.4] `Mult`, noise as in [LN14, §3.3])

`YASHE.Mult(c₁, c₂, evk) = KeySwitch(c̃_mult, evk)` with `c̃_mult = [⌊t/q · c₁c₂⌉]_q`, where
`c₁c₂` is the product in `R` of the centered representatives.

`IsCt.multPre` is the noise analysis of `c̃_mult` under the key `f²` (the multiplication part of
[BLLN13, Theorem 4], which [LN14, §3.3] quotes). Write `f c_i = Δ[m_i]_t + v_i + q R_i` in `R`,
`q c̃ = t c₁c₂ + η` with `‖η‖_∞ ≤ q/2`, and `[m₁]_t[m₂]_t = [m₁m₂]_t + t K`. Then
`f² c̃ = Δ[m₁m₂]_t + v + q W` in `R` with

  `q v = f² η - q r K - r Δ [m₁][m₂] + (q - r)([m₁]v₂ + [m₂]v₁) + t v₁v₂
         - q r([m₁]R₂ + [m₂]R₁) + q t(v₁R₂ + v₂R₁)`,

where `r = r_t(q)` (`q = Δt + r`). This is an identity in `R`, so the bound is worst case
and exact up to the triangle inequality; the leading term is `N²‖f‖²/2` from the rounding of
`t/q·c₁c₂`. `IsCt.mult` composes it with `IsCt.keySwitch`.

The message of the product is `m₁·m₂ ∈ R_t`, i.e. the negacyclic convolution of the
coefficient vectors (`msgMul`).
-/

namespace FheSchemes.NTRU.YASHE

open NegacyclicRing NTRU RLWE

variable {q N t : ℕ} [NeZero N]

/-- **Definition.** The centered representative of `c ∈ R_q` in `R`. -/
noncomputable def liftC (c : Rq q N) : Rz N := ofCoeffs fun i => centered (coeff c i)

/-- **Algorithm.** `⌊t/q · x⌉ ∈ R`, coefficient-wise. -/
noncomputable def scaleRound (q t : ℕ) (x : Rz N) : Rz N :=
  ofCoeffs fun i => round ((t : ℚ) * ((coeff x i : ℤ) : ℚ) / q)

/-- **Algorithm** ([LN14, §2.4] `Mult`, first step). `c̃_mult = [⌊t/q · c₁c₂⌉]_q`. -/
noncomputable def multPre (t : ℕ) (c c' : Rq q N) : Rq q N :=
  red q (scaleRound q t (liftC c * liftC c'))

/-- **Algorithm** ([LN14, §2.4] `Mult`). `KeySwitch(c̃_mult, evk)`. -/
noncomputable def mult {w ℓ : ℕ} (t : ℕ) (evk : Fin ℓ → Rq q N) (c c' : Rq q N) : Rq q N :=
  keySwitch (w := w) evk (multPre t c c')

/-- **Definition.** The product of plaintexts in `R_t = ℤ_t[X]/(X^N+1)`. -/
def msgMul (m m' : Fin N → ZMod t) : Fin N → ZMod t := negConv m m'

omit [NeZero N] in
lemma coeff_liftC [NeZero N] (c : Rq q N) (i : Fin N) : coeff (liftC c) i = centered (coeff c i) := by
  rw [liftC, coeff_ofCoeffs]

lemma red_liftC [NeZero q] [Fact (1 < q)] (c : Rq q N) : red q (liftC c) = c := by
  rw [liftC, red_ofCoeffs]
  simp only [centered_cast]
  exact ofCoeffs_coeff c

lemma abs_coeff_two_mul_liftC_le [NeZero q] (c : Rq q N) (i : Fin N) :
    |coeff (2 * liftC c) i| ≤ (q : ℤ) := by
  rw [show (2 : Rz N) = ((2 : ℤ) : Rz N) by norm_num, coeff_intCast_mul, coeff_liftC]
  obtain ⟨h1, h2⟩ := centered_mul_two_mem_Ioc (coeff c i)
  rw [abs_le]; constructor <;> linarith

/-- The rounding error `η = q·⌊t/q · x⌉ - t·x` has `2‖η‖_∞ ≤ q`. -/
lemma two_mul_abs_round_err_le [NeZero q] (x : Rz N) (i : Fin N) :
    2 * |coeff (((q : ℤ) : Rz N) * scaleRound q t x - ((t : ℤ) : Rz N) * x) i| ≤ (q : ℤ) := by
  rw [map_sub, Pi.sub_apply, coeff_intCast_mul, coeff_intCast_mul, scaleRound, coeff_ofCoeffs]
  set y : ℚ := (t : ℚ) * ((coeff x i : ℤ) : ℚ) / q
  have hq : (0 : ℚ) < q := by have := NeZero.ne q; positivity
  have hr := abs_sub_round y
  have key : (((q : ℤ) * round y - (t : ℤ) * coeff x i : ℤ) : ℚ) = q * (round y - y) := by
    simp only [y]; push_cast; field_simp
  have : (2 * |((q : ℤ) * round y - (t : ℤ) * coeff x i : ℤ)| : ℚ) ≤ q := by
    push_cast at key ⊢
    rw [key, abs_mul, abs_of_pos hq, abs_sub_comm]
    nlinarith
  exact_mod_cast this

/-- If `[x]_q = 0` then `x = q·R` in `R`. -/
lemma exists_eq_qCast_mul [Fact (1 < q)] {x : Rz N} (hx : red q x = 0) :
    ∃ R : Rz N, x = ((q : ℤ) : Rz N) * R := by
  refine ⟨ofCoeffs fun i => coeff x i / q, ?_⟩
  rw [intCast_mul_ofCoeffs]
  conv_lhs => rw [← ofCoeffs_coeff x]
  congr 1
  funext i
  have : ((coeff x i : ℤ) : ZMod q) = 0 := by rw [← coeff_red, hx, map_zero, Pi.zero_apply]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  exact (Int.mul_ediv_cancel' this).symm

/-- `[m₁]_t[m₂]_t ≡ [m₁m₂]_t (mod t)`, coefficient-wise. -/
lemma liftMsg_mul_sub_dvd (m m' : Fin N → ZMod t) (i : Fin N) :
    (t : ℤ) ∣ coeff (liftMsg t m * liftMsg t m') i - coeff (liftMsg t (msgMul m m')) i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, coeff_mul, Int.cast_sub]
  have h := congrFun (negConv_map (Int.castRingHom (ZMod t))
    (coeff (liftMsg t m)) (coeff (liftMsg t m'))) i
  simp only [eq_intCast] at h
  rw [← h]
  simp [liftMsg, coeff_ofCoeffs, msgMul]

lemma abs_smul_coeff_le {a : ℤ} (ha : 0 ≤ a) {X : Rz N} {B : ℤ} (h : ∀ i, |coeff X i| ≤ B)
    (i : Fin N) : |coeff ((a : Rz N) * X) i| ≤ a * B := by
  rw [coeff_intCast_mul, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (h i) ha

lemma abs_coeff_add_le {X Y : Rz N} {A B : ℤ} (hX : ∀ i, |coeff X i| ≤ A)
    (hY : ∀ i, |coeff Y i| ≤ B) (i : Fin N) : |coeff (X + Y) i| ≤ A + B := by
  rw [map_add, Pi.add_apply]; linarith [abs_add_le (coeff X i) (coeff Y i), hX i, hY i]

/-- **Theorem** (noise of `c̃_mult = [⌊t/q · c₁c₂⌉]_q` under `f²`, [BLLN13, Theorem 4] as
quoted in [LN14, §3.3], worst case). Here `‖f‖_∞ ≤ F`, both inputs have noise at most `V`
with `2V ≤ q`, `T = ⌊t/2⌋`, and `ρ`, `κ` bound the quotients `R_i` and the carry `K`. -/
theorem IsCt.multPre [NeZero q] [NeZero t] [Fact (1 < q)] {f : Rz N} {c c' : Rq q N}
    {m m' : Fin N → ZMod t} {V F ρ κ V₃ : ℤ}
    (h : IsCt t f c m V) (h' : IsCt t f c' m' V) (hF : ∀ i, |coeff f i| ≤ F) (hV : 2 * V ≤ q)
    (hρ : N * F + 2 ≤ 2 * ρ)
    (hκ : N * ((t / 2 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ) + ((t / 2 : ℕ) : ℤ) ≤ t * κ)
    (hV₃ : N * (N * F * F) * ((q : ℤ) / 2) + q * scaleRem q t * κ
        + scaleRem q t * scale q t * (N * ((t / 2 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ))
        + (q - scaleRem q t) * (N * ((t / 2 : ℕ) : ℤ) * V + N * ((t / 2 : ℕ) : ℤ) * V)
        + t * (N * V * V)
        + q * scaleRem q t * (N * ((t / 2 : ℕ) : ℤ) * ρ + N * ((t / 2 : ℕ) : ℤ) * ρ)
        + q * t * (N * V * ρ + N * V * ρ) ≤ q * V₃) :
    IsCt t (f * f) (multPre t c c') (msgMul m m') V₃ := by
  obtain ⟨v₁, hv₁, hb₁⟩ := h
  obtain ⟨v₂, hv₂, hb₂⟩ := h'
  set T : ℤ := ((t / 2 : ℕ) : ℤ)
  set r : ℤ := (scaleRem q t : ℤ)
  set Δ : ℤ := (scale q t : ℤ)
  set C₁ := liftC c
  set C₂ := liftC c'
  set M₁ := liftMsg t m
  set M₂ := liftMsg t m'
  set M₃ := liftMsg t (msgMul m m')
  have hq : ((q : ℤ) : Rz N) = ((t : ℤ) : Rz N) * (Δ : Rz N) + (r : Rz N) :=
    qCast_eq (q := q) (t := t) (N := N)
  have hqZ : (q : ℤ) = t * Δ + r := by
    have h := scale_mul_add_scaleRem q t
    simp only [Δ, r]; zify at h; linarith
  have hr0 : 0 ≤ r := by positivity
  have hΔ0 : 0 ≤ Δ := by positivity
  have ht0 : (0 : ℤ) < t := by have := NeZero.ne t; positivity
  have hq0 : (0 : ℤ) < q := by have := NeZero.ne q; positivity
  have hrq : r ≤ q := by
    have : t * Δ ≥ 0 := by positivity
    linarith
  have hT0 : 0 ≤ T := by positivity
  have hΔT : 2 * (Δ * T) ≤ q := by
    have : 2 * T ≤ t := by simp only [T]; exact_mod_cast Nat.mul_div_le t 2
    nlinarith
  -- quotients `R_i`
  have hR : ∀ {cc : Rq q N} {mm : Fin N → ZMod t} {vv : Rz N},
      red q f * cc = encodeMSBPoly t mm + red q vv → (∀ i, |coeff vv i| ≤ V) →
      ∃ R : Rz N, f * liftC cc = (Δ : Rz N) * liftMsg t mm + vv + ((q : ℤ) : Rz N) * R
        ∧ ∀ i, |coeff R i| ≤ ρ := by
    intro cc mm vv hvv hbb
    have h0 : red q (f * liftC cc - ((Δ : Rz N) * liftMsg t mm + vv)) = 0 := by
      rw [map_sub, map_mul, red_liftC, hvv, map_add, ← encodeMSBPoly_eq_red, sub_self]
    obtain ⟨R, hR⟩ := exists_eq_qCast_mul h0
    refine ⟨R, by rw [← hR]; ring, fun i => ?_⟩
    have e : (q : ℤ) * coeff R i
        = coeff (f * liftC cc) i - Δ * coeff (liftMsg t mm) i - coeff vv i := by
      rw [← coeff_intCast_mul, ← hR, map_sub, map_add, Pi.sub_apply, Pi.add_apply,
        coeff_intCast_mul]; ring
    have b1 : 2 * |coeff (f * liftC cc) i| ≤ N * F * q := by
      have := abs_coeff_mul_le hF (abs_coeff_two_mul_liftC_le cc) i
      rwa [mul_left_comm, show (2 : Rz N) = ((2 : ℤ) : Rz N) by norm_num, coeff_intCast_mul,
        abs_mul, abs_two] at this
    have b2 : |Δ * coeff (liftMsg t mm) i| ≤ Δ * T := by
      rw [abs_mul, abs_of_nonneg hΔ0]
      exact mul_le_mul_of_nonneg_left (abs_coeff_liftMsg_le mm i) hΔ0
    have b3 := hbb i
    have hqR : 2 * ((q : ℤ) * |coeff R i|) ≤ N * F * q + q + q := by
      rw [← abs_of_pos hq0, ← abs_mul, e]
      have := abs_sub (coeff (f * liftC cc) i - Δ * coeff (liftMsg t mm) i) (coeff vv i)
      have := abs_sub (coeff (f * liftC cc) i) (Δ * coeff (liftMsg t mm) i)
      rw [abs_of_pos hq0]
      linarith
    have : (q : ℤ) * (2 * |coeff R i|) ≤ q * (2 * ρ) := by nlinarith
    have := le_of_mul_le_mul_left this hq0
    linarith
  obtain ⟨R₁, e₁, hR₁⟩ := hR hv₁ hb₁
  obtain ⟨R₂, e₂, hR₂⟩ := hR hv₂ hb₂
  -- carry `K`
  obtain ⟨K, hK, hKb⟩ : ∃ K : Rz N, M₁ * M₂ = M₃ + ((t : ℤ) : Rz N) * K
      ∧ ∀ i, |coeff K i| ≤ κ := by
    refine ⟨ofCoeffs fun i => (coeff (M₁ * M₂) i - coeff M₃ i) / t, ?_, fun i => ?_⟩
    · refine coeff_injective (funext fun i => ?_)
      rw [map_add, Pi.add_apply, coeff_intCast_mul, coeff_ofCoeffs,
        Int.mul_ediv_cancel' (liftMsg_mul_sub_dvd m m' i)]
      ring
    · rw [coeff_ofCoeffs]
      obtain ⟨k, hk⟩ := liftMsg_mul_sub_dvd m m' i
      rw [hk, Int.mul_ediv_cancel_left _ ht0.ne']
      have b1 := abs_coeff_mul_le (abs_coeff_liftMsg_le m) (abs_coeff_liftMsg_le m') i
      have b2 := abs_coeff_liftMsg_le (msgMul m m') i
      have : (t : ℤ) * |k| ≤ t * κ := by
        rw [← abs_of_pos ht0, ← abs_mul, ← hk, abs_of_pos ht0]
        linarith [abs_sub (coeff (M₁ * M₂) i) (coeff M₃ i)]
      exact le_of_mul_le_mul_left this ht0
  -- rounding error
  set X := scaleRound q t (C₁ * C₂)
  set η := ((q : ℤ) : Rz N) * X - ((t : ℤ) : Rz N) * (C₁ * C₂)
  have hη : ∀ i, |coeff η i| ≤ (q : ℤ) / 2 := fun i =>
    Int.le_ediv_of_mul_le (by norm_num) (by linarith [two_mul_abs_round_err_le (q := q) (t := t) (C₁ * C₂) i])
  set W := K + M₁ * R₂ + M₂ * R₁ + ((t : ℤ) : Rz N) * R₁ * R₂
  set v := f * f * X - (Δ : Rz N) * M₃ - ((q : ℤ) : Rz N) * W
  have hid : ((q : ℤ) : Rz N) * v = f * f * η - ((q * r : ℤ) : Rz N) * K
      - ((r * Δ : ℤ) : Rz N) * (M₁ * M₂) + (((q : ℤ) - r : ℤ) : Rz N) * (M₁ * v₂ + M₂ * v₁)
      + ((t : ℤ) : Rz N) * (v₁ * v₂) - ((q * r : ℤ) : Rz N) * (M₁ * R₂ + M₂ * R₁)
      + ((q * t : ℤ) : Rz N) * (v₁ * R₂ + v₂ * R₁) := by
    have e3 : ((q : ℤ) : Rz N) * X = η + ((t : ℤ) : Rz N) * (C₁ * C₂) := by simp only [η]; ring
    have hM₃ : M₃ = M₁ * M₂ - ((t : ℤ) : Rz N) * K := by rw [hK]; ring
    calc ((q : ℤ) : Rz N) * v
        = f * f * η + ((t : ℤ) : Rz N) * ((f * C₁) * (f * C₂))
          - ((q : ℤ) : Rz N) * (Δ : Rz N) * M₃ - ((q : ℤ) : Rz N) * ((q : ℤ) : Rz N) * W := by
          simp only [v]; linear_combination (f * f) * e3
      _ = f * f * η + ((t : ℤ) : Rz N) * (((Δ : Rz N) * M₁ + v₁ + ((q : ℤ) : Rz N) * R₁)
            * ((Δ : Rz N) * M₂ + v₂ + ((q : ℤ) : Rz N) * R₂))
          - ((q : ℤ) : Rz N) * (Δ : Rz N) * (M₁ * M₂ - ((t : ℤ) : Rz N) * K)
          - ((q : ℤ) : Rz N) * ((q : ℤ) : Rz N) * W := by rw [← e₁, ← e₂, hM₃]
      _ = _ := by
          have hq' := hq
          simp only [W]; push_cast at hq' ⊢; rw [hq']; ring
  refine ⟨v, ?_, fun i => ?_⟩
  · have : f * f * X = (Δ : Rz N) * M₃ + v + ((q : ℤ) : Rz N) * W := by simp only [v]; ring
    rw [YASHE.multPre, ← map_mul, this, map_add, map_add, red_qCast, add_zero, encodeMSBPoly_eq_red]
  · -- bound each term of `q v`
    have bff : ∀ j, |coeff (f * f) j| ≤ N * F * F := abs_coeff_mul_le hF hF
    have t1 := abs_coeff_mul_le bff hη i
    have t2 := abs_smul_coeff_le (a := q * r) (by positivity) hKb i
    have t3 := abs_smul_coeff_le (a := r * Δ) (by positivity)
      (abs_coeff_mul_le (abs_coeff_liftMsg_le m) (abs_coeff_liftMsg_le m')) i
    have t4 := abs_smul_coeff_le (a := (q : ℤ) - r) (by linarith)
      (abs_coeff_add_le (abs_coeff_mul_le (abs_coeff_liftMsg_le m) hb₂)
        (abs_coeff_mul_le (abs_coeff_liftMsg_le m') hb₁)) i
    have t5 := abs_smul_coeff_le (a := (t : ℤ)) ht0.le (abs_coeff_mul_le hb₁ hb₂) i
    have t6 := abs_smul_coeff_le (a := q * r) (by positivity)
      (abs_coeff_add_le (abs_coeff_mul_le (abs_coeff_liftMsg_le m) hR₂)
        (abs_coeff_mul_le (abs_coeff_liftMsg_le m') hR₁)) i
    have t7 := abs_smul_coeff_le (a := q * t) (by positivity)
      (abs_coeff_add_le (abs_coeff_mul_le hb₁ hR₂) (abs_coeff_mul_le hb₂ hR₁)) i
    have hqv : (q : ℤ) * |coeff v i| ≤ q * V₃ := by
      rw [← abs_of_pos hq0, ← abs_mul, ← coeff_intCast_mul, hid, abs_of_pos hq0]
      simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
      set a1 := coeff (f * f * η) i
      set a2 := coeff (((q * r : ℤ) : Rz N) * K) i
      set a3 := coeff (((r * Δ : ℤ) : Rz N) * (M₁ * M₂)) i
      set a4 := coeff ((((q : ℤ) - r : ℤ) : Rz N) * (M₁ * v₂ + M₂ * v₁)) i
      set a5 := coeff (((t : ℤ) : Rz N) * (v₁ * v₂)) i
      set a6 := coeff (((q * r : ℤ) : Rz N) * (M₁ * R₂ + M₂ * R₁)) i
      set a7 := coeff (((q * t : ℤ) : Rz N) * (v₁ * R₂ + v₂ * R₁)) i
      have hs : |a1 - a2 - a3 + a4 + a5 - a6 + a7|
          ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| := by
        have := abs_add_le (a1 - a2 - a3 + a4 + a5 - a6) a7
        have := abs_sub (a1 - a2 - a3 + a4 + a5) a6
        have := abs_add_le (a1 - a2 - a3 + a4) a5
        have := abs_add_le (a1 - a2 - a3) a4
        have := abs_sub (a1 - a2) a3
        have := abs_sub a1 a2
        linarith
      simp only [r, Δ, T] at t2 t3 t4 t6 t7 hV₃
      linarith
    exact le_of_mul_le_mul_left hqv hq0

/-- **Theorem** (YASHE multiplication, [LN14, §2.4] `Mult`). The noise of `c̃_mult` from
`IsCt.multPre`, followed by `IsCt.keySwitch`. -/
theorem IsCt.mult [NeZero q] [NeZero t] [Fact (1 < q)] {w ℓ : ℕ} {f' g : Rz N}
    {e s : Fin ℓ → Rz N} {c c' : Rq q N} {m m' : Fin N → ZMod t} {V ρ κ V₃ Bk Be : ℤ}
    (hw : 0 < w) (hℓ : q ≤ w ^ ℓ) (hf : IsUnit (red q (secretKey t f')))
    (hf' : ∀ i, |coeff f' i| ≤ Bk) (hg : ∀ i, |coeff g i| ≤ Bk)
    (he : ∀ j i, |coeff (e j) i| ≤ Be) (hs : ∀ j i, |coeff (s j) i| ≤ Be)
    (h : IsCt t (secretKey t f') c m V) (h' : IsCt t (secretKey t f') c' m' V)
    (hV : 2 * V ≤ q) (hρ : N * (t * Bk + 1) + 2 ≤ 2 * ρ)
    (hκ : N * ((t / 2 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ) + ((t / 2 : ℕ) : ℤ) ≤ t * κ)
    (hV₃ : N * (N * (t * Bk + 1) * (t * Bk + 1)) * ((q : ℤ) / 2) + q * scaleRem q t * κ
        + scaleRem q t * scale q t * (N * ((t / 2 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ))
        + (q - scaleRem q t) * (N * ((t / 2 : ℕ) : ℤ) * V + N * ((t / 2 : ℕ) : ℤ) * V)
        + t * (N * V * V)
        + q * scaleRem q t * (N * ((t / 2 : ℕ) : ℤ) * ρ + N * ((t / 2 : ℕ) : ℤ) * ρ)
        + q * t * (N * V * ρ + N * V * ρ) ≤ q * V₃) :
    IsCt t (secretKey t f')
      (YASHE.mult (w := w) t (evalKey w ℓ (publicKey q t f' g) (secretKey t f') e s) c c')
      (msgMul m m')
      (V₃ + ℓ * (N * ((w : ℤ) - 1) * (N * (t * Bk + 1) * Be + N * (t * Bk) * Be))) :=
  IsCt.keySwitch hw hℓ hf hf' hg he hs
    (IsCt.multPre h h' (abs_coeff_secretKey_le hf') hV hρ hκ hV₃)

end FheSchemes.NTRU.YASHE
