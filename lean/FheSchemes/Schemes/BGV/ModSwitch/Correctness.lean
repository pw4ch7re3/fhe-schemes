/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.ModSwitch.Algorithms
import FheSchemes.Schemes.BGV.Correctness

/-!
# Correctness of BGV modulus switching

`modSwitch_encrypts` ([KPZ21, §2.2.1]): let `Q_j = P·Q_i` with `gcd(P, t) = 1`, and let `ct`
encrypt `m` under `s` modulo `Q_j` with noise `≤ B`, where `‖s‖_∞ ≤ B_key`. If the phase does
not wrap around, `t·(2B + P + δ·P·B_key) + t < Q_j`, then `modSwitch ct` encrypts
`[P⁻¹]_t·m` under `s mod Q_i` with noise `B'`, where

  `2P·B' ≤ 2B + 1 + P·(2 + δ·B_key)`,  i.e.  `B' ≤ B/P + (1 + δ·B_key)/2 + 1/2 + 1/(2P)`.

*Comparison with the paper.* [KPZ21, §2.2.1] states `‖v'‖_∞ ≤ (Q_i/Q_j)‖v‖_∞ + ‖v_ms‖_∞` with
`‖v_ms‖_∞ ≤ (1 + δ_R B_key)/2`. That bound measures the new noise against the rational
"message" `(Q_i/Q_j)·[m]_t`; measured against the centered representative `[P⁻¹·m]_t` of the
new plaintext (which is what decryption needs) one more `1/2 + 1/(2P)` appears. The
no-wrap condition corresponds to the paper's
`‖[c₀ + c₁·s]_{Q_j}‖_∞ < Q_j/2 - (tQ_j/2Q_i)(1 + δ_R B_key)`.
-/

namespace FheSchemes.BGV

open NegacyclicRing Rq PubKeyRLWE

variable {N : ℕ} [NeZero N]

lemma dvd_add_msCorr {t P : ℕ} (htP : Nat.Coprime t P) (c : ℤ) : (P : ℤ) ∣ c + msCorr t P c := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, msCorr]
  push_cast
  rw [centered_cast, mul_comm (-(c : ZMod P)), ← mul_assoc, ZMod.coe_mul_inv_eq_one t htP]
  ring

lemma msCoeff_mul {t P : ℕ} (htP : Nat.Coprime t P) (c : ℤ) :
    (P : ℤ) * msCoeff t P c = c + msCorr t P c :=
  Int.mul_ediv_cancel' (dvd_add_msCorr htP c)

/-- Scalar no-wrap lemma: if `P·a = z` in `ℤ_{Q_j}` with `Q_j = P·Q_i` and `2|z| < Q_j`, then
`P ∣ z` and `a ≡ z/P (mod Q_i)`. -/
lemma reduce_of_mul_eq {Qi Qj P : ℕ} (hQ : Qj = P * Qi) [NeZero Qj] {a : ZMod Qj} {z : ℤ}
    (h : (P : ZMod Qj) * a = (z : ZMod Qj)) :
    (P : ℤ) ∣ z ∧ ZMod.castHom (Dvd.intro_left P hQ.symm) (ZMod Qi) a = ((z / P : ℤ) : ZMod Qi) := by
  set α := centered a
  have ha : a = (α : ZMod Qj) := (centered_cast a).symm
  rw [ha] at h ⊢
  have h' : ((P * α - z : ℤ) : ZMod Qj) = 0 := by push_cast; rw [h]; ring
  obtain ⟨ℓ, hℓ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Qj).1 h'
  rw [hQ] at hℓ
  push_cast at hℓ
  have hdvd : (P : ℤ) ∣ z := ⟨α - Qi * ℓ, by linarith⟩
  refine ⟨hdvd, ?_⟩
  obtain ⟨y, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos P with hP | hP
  · subst hP; simp at hQ; exact absurd hQ (NeZero.ne Qj)
  have hPz : ((P : ℤ) * y) / P = y := Int.mul_ediv_cancel_left _ (by exact_mod_cast hP.ne')
  rw [hPz, map_intCast]
  have : α = y + Qi * ℓ := by
    have hP' : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
    apply mul_left_cancel₀ hP'; linarith
  rw [this]; push_cast; simp

section Main

variable {Qi Qj P t : ℕ} [Fact (1 < Qi)] [Fact (1 < Qj)] [NeZero Qi] [NeZero Qj] [NeZero t]
  [Fact (1 < t)]

/-- `(c + δ)/P` as an element of `R_{Q_j}` (before reduction mod `Q_i`). -/
private noncomputable def liftHat (t P : ℕ) (c : Rq Qj N) : Rq Qj N :=
  ofCoeffs fun k => ((msCoeff t P (centered (coeff c k)) : ℤ) : ZMod Qj)

/-- `[-c·t⁻¹]_P` as an element of `R_{Q_j}`, so that `δ = t·corr`. -/
private noncomputable def corr (t P : ℕ) (c : Rq Qj N) : Rq Qj N :=
  ofCoeffs fun k => ((centered (-((centered (coeff c k) : ℤ) : ZMod P) * (t : ZMod P)⁻¹) : ℤ)
    : ZMod Qj)

omit [Fact (1 < Qi)] [NeZero Qi] [NeZero Qj] [NeZero t] [Fact (1 < t)] in
private lemma P_mul_liftHat (htP : Nat.Coprime t P) (c : Rq Qj N) :
    (P : Rq Qj N) * liftHat t P c = c + (t : Rq Qj N) * corr t P c := by
  refine ext_coeff fun k => ?_
  rw [NegacyclicRing.coeff_natCast_mul, map_add, Pi.add_apply, NegacyclicRing.coeff_natCast_mul,
    liftHat, corr, coeff_ofCoeffs, coeff_ofCoeffs]
  have := congrArg (fun z : ℤ => (z : ZMod Qj)) (msCoeff_mul htP (centered (coeff c k)))
  simp only [msCorr, Int.cast_mul, Int.cast_add, Int.cast_natCast, centered_cast] at this
  exact this

omit [NeZero Qi] [NeZero Qj] [NeZero t] [Fact (1 < t)] in
private lemma reduce_liftHat (hQ : Qj = P * Qi) (c : Rq Qj N) :
    reduce (Dvd.intro_left P hQ.symm) (liftHat t P c) = modSwitchPoly Qi t P c := by
  refine ext_coeff fun k => ?_
  rw [coeff_reduce, liftHat, modSwitchPoly, coeff_ofCoeffs, coeff_ofCoeffs, map_intCast]

omit [Fact (1 < Qi)] [NeZero Qi] [NeZero Qj] [NeZero t] [Fact (1 < t)] in
private lemma infNorm_corr_le [NeZero P] (c : Rq Qj N) : infNorm (corr t P c) ≤ P / 2 :=
  infNorm_le_of_coeff _ (fun k => by rw [corr, coeff_ofCoeffs]) fun _ => natAbs_centered_le _

omit [Fact (1 < t)] in
/-- **Theorem** (BGV modulus switching, [KPZ21, §2.2.1]); see the module docstring. -/
theorem modSwitch_encrypts (hQ : Qj = P * Qi) (htP : Nat.Coprime t P) {δ Bkey : ℕ}
    (hδ : ExpansionBound Qj N δ) {s : Rq Qj N} (hs : infNorm s ≤ Bkey) {m : Rq t N}
    {ct : Ct Qj N} {B : ℕ} (h : Encrypts t s m ct B)
    (hwrap : t * (2 * B + P + δ * P * Bkey) + t < Qj) :
    ∃ B', Encrypts t (reduce (Dvd.intro_left P hQ.symm) s)
        (algebraMap (ZMod t) (Rq t N) (P : ZMod t)⁻¹ * m) (modSwitch Qi t P ct) B' ∧
      2 * P * B' ≤ 2 * B + 1 + P * (2 + δ * Bkey) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hQ; exact NeZero.ne Qj hQ
  have : NeZero P := ⟨hP0⟩
  set hdiv := Dvd.intro_left P hQ.symm
  obtain ⟨v, hv, hvB⟩ := h
  set a := liftHat t P ct.c0 + liftHat t P ct.c1 * s with ha
  set w := v + corr t P ct.c0 + corr t P ct.c1 * s with hw
  have hPa : (P : Rq Qj N) * a = liftCentered Qj m + (t : Rq Qj N) * w := by
    have h0 := P_mul_liftHat htP ct.c0
    have h1 := P_mul_liftHat htP ct.c1
    simp only [eval] at hv
    rw [ha, hw]
    linear_combination h0 + s * h1 + hv
  have heval : eval (reduce hdiv s) (modSwitch Qi t P ct) = reduce hdiv a := by
    rw [ha, map_add, map_mul, reduce_liftHat hQ, reduce_liftHat hQ]; rfl
  -- size of `w`
  have hW : 2 * infNorm w ≤ 2 * B + P + δ * P * Bkey := by
    have hc0 := infNorm_corr_le (t := t) (P := P) ct.c0
    have hc1 := infNorm_corr_le (t := t) (P := P) ct.c1
    have h2P : 2 * (P / 2) ≤ P := Nat.mul_div_le P 2
    have hm : infNorm (corr t P ct.c1 * s) ≤ δ * (P / 2) * Bkey :=
      (hδ _ _).trans (by gcongr)
    have : infNorm w ≤ B + P / 2 + δ * (P / 2) * Bkey := by
      rw [hw]
      refine (infNorm_add_le _ _).trans (Nat.add_le_add ((infNorm_add_le _ _).trans ?_) hm)
      exact Nat.add_le_add hvB hc0
    calc 2 * infNorm w ≤ 2 * B + 2 * (P / 2) + δ * (2 * (P / 2)) * Bkey := by
          nlinarith [this]
      _ ≤ 2 * B + P + δ * P * Bkey := by gcongr
  -- the integer coefficients of `P·a`
  set z : Fin N → ℤ := fun k => centered (coeff m k) + t * centered (coeff w k)
  have hz : ∀ k, coeff (liftCentered Qj m + (t : Rq Qj N) * w) k = ((z k : ℤ) : ZMod Qj) := by
    intro k
    rw [map_add, Pi.add_apply, coeff_liftCentered, NegacyclicRing.coeff_natCast_mul]
    simp [z]
  have hcoef : ∀ k, (P : ZMod Qj) * coeff a k = ((z k : ℤ) : ZMod Qj) := fun k => by
    rw [← NegacyclicRing.coeff_natCast_mul, hPa, hz]
  have hred := fun k => reduce_of_mul_eq hQ (hcoef k)
  set y : Fin N → ℤ := fun k => z k / P
  have hPy : ∀ k, (P : ℤ) * y k = z k := fun k => Int.mul_ediv_cancel' (hred k).1
  -- the new plaintext
  set m' := algebraMap (ZMod t) (Rq t N) (P : ZMod t)⁻¹ * m
  have hm'k : ∀ k, coeff m' k = (P : ZMod t)⁻¹ * coeff m k := fun k =>
    NegacyclicRing.coeff_algebraMap_mul _ _ _
  have hPinv : (P : ZMod t)⁻¹ * (P : ZMod t) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one P htP.symm
  have hdvd : ∀ k, (t : ℤ) ∣ y k - centered (coeff m' k) := fun k => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hzt : ((z k : ℤ) : ZMod t) = coeff m k := by simp [z]
    have hyt : ((y k : ℤ) : ZMod t) = (P : ZMod t)⁻¹ * coeff m k := by
      rw [← hzt, ← hPy k]; push_cast; rw [← mul_assoc, hPinv, one_mul]
    push_cast; rw [centered_cast, hyt, hm'k]; ring
  choose v' hv' using hdvd
  refine ⟨infNorm (ofCoeffs fun k => ((v' k : ℤ) : ZMod Qi)),
    ⟨ofCoeffs fun k => ((v' k : ℤ) : ZMod Qi), ?_, le_rfl⟩, ?_⟩
  · rw [heval]
    refine ext_coeff fun k => ?_
    rw [coeff_reduce, (hred k).2, map_add, Pi.add_apply, coeff_liftCentered,
      NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs]
    have : y k = centered (coeff m' k) + t * v' k := by linarith [hv' k]
    simp only [y] at this
    rw [this]; push_cast; rfl
  · -- the bound
    set K := 2 * B + 1 + P * (2 + δ * Bkey)
    have hPpos : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP0
    have htpos : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
    have hcoefB : ∀ k, 2 * P * (v' k).natAbs ≤ K := fun k => by
      have hmk : 2 * |centered (coeff m k)| ≤ t := two_mul_abs_centered_le _
      have hm'k2 : 2 * |centered (coeff m' k)| ≤ t := two_mul_abs_centered_le _
      have hwk : |centered (coeff w k)| ≤ infNorm w := abs_centered_coeff_le w k
      have hW' : (2 * infNorm w : ℤ) ≤ 2 * B + P + δ * P * Bkey := by exact_mod_cast hW
      have hzk : |z k| ≤ |centered (coeff m k)| + t * infNorm w := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, Nat.abs_cast]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hwk htpos.le) _
      have hyk : (P : ℤ) * |y k| = |z k| := by
        rw [← hPy k, abs_mul, Nat.abs_cast]
      have hvk : (t : ℤ) * |v' k| ≤ |y k| + |centered (coeff m' k)| := by
        rw [← Nat.abs_cast t, ← abs_mul, ← hv' k]; exact abs_sub _ _
      -- `2P·t·|v'| ≤ t·(1 + 2W + P)`
      have key : (t : ℤ) * (2 * P * |v' k|) ≤ t * K := by
        have e1 : (t : ℤ) * (2 * P * |v' k|) ≤ 2 * P * |y k| + P * (2 * |centered (coeff m' k)|) := by
          nlinarith
        have e2 : (2 : ℤ) * P * |y k| ≤ t + 2 * t * infNorm w := by
          nlinarith
        have e3 : (P : ℤ) * (2 * |centered (coeff m' k)|) ≤ P * t :=
          mul_le_mul_of_nonneg_left hm'k2 hPpos.le
        have e4 : (t : ℤ) * (2 * infNorm w) ≤ t * (2 * B + P + δ * P * Bkey) :=
          mul_le_mul_of_nonneg_left hW' htpos.le
        simp only [K]; push_cast
        nlinarith
      have := le_of_mul_le_mul_left key htpos
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have hb : infNorm (ofCoeffs fun k => ((v' k : ℤ) : ZMod Qi)) ≤ K / (2 * P) :=
      infNorm_le_of_coeff v' (fun k => by rw [coeff_ofCoeffs]) fun k =>
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hcoefB k)
    calc 2 * P * infNorm (ofCoeffs fun k => ((v' k : ℤ) : ZMod Qi))
        ≤ 2 * P * (K / (2 * P)) := Nat.mul_le_mul_left _ hb
      _ ≤ K := Nat.mul_div_le K (2 * P)

end Main

end FheSchemes.BGV
