/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.FBootstrap

/-!
# NTRU-ν-um: computing on encrypted data ([Klu22, §4.2])

[Klu22, §4.2] ("Computing on Encrypted Data and Packing") lists the ways to compute with the
bootstrapping of §4. This file proves each one that the paper states as a property of the
scheme.

* **Affine functions and re-bootstrapping.** After `F-Bootstrap` the message `F(m)` sits in the
  constant coefficient, so "any further bootstrapping must extract the LWE from position
  `d = 1`" (index 0 here). `IsNtru.normalize_at` moves a message coefficient in `[-t, 2t)`
  back into `[0, t)` (the input range of `F-Bootstrap`) at the price of `r_t(Q)` extra noise,
  where `Q = Δ_Q·t + r_t(Q)`. `fbootstrap_reusable` shows that the output of `F-Bootstrap` is
  again a valid input for `F-Bootstrap` at `d = 0` with message modulus `t₂`.
* **Multiplication with two bootstraps.** "If `ℤ_{t₁}` contains inverses of 4 then we can
  compute `x·y = ((x+y)/2)² − ((x−y)/2)² mod t₁` with only two invocations of the
  bootstrapping algorithm." `dec_fmul` proves this: with `w = 4⁻¹` and the single table
  `F(z) = z²·w`, the difference `F-Bootstrap(c_x + c_y) − F-Bootstrap(c_x − c_y)` decrypts to
  `x·y` in its constant coefficient. Both bootstraps use the same accumulator.
* **Building accumulators.** "We publish additionally a gadget encryption of `f⁻¹`. The
  evaluator obtains the accumulator by gadget multiplying the encryption with the rotation
  polynomial of its choice." `buildAcc`, `isNtru_buildAcc` (noise `ℓ N (L−1) E_G`, the error of
  one gadget multiplication, [Klu22, Lemma 5]) and `dec_fbootstrap_buildAcc`, where both the
  sign accumulator and the table accumulator come from that one public gadget ciphertext.
* **Amortization.** "Instead of setting the accumulator to be a NTRU ciphertext of
  `(P/t₂)·a_rot·f⁻¹`, we set it to `(P/t₂)·f⁻¹`. Then … we multiply the blind rotated
  accumulator with `a_rot`." `fRotate` is the single blind rotation and `amortOut` the
  per-function output. `isNtru_amortOut` gives the noise `‖a_rot‖₁·E_br` ("the noise rate will
  be greater and dependent on the norm of `a_rot`") and `dec_amortOut_family` decrypts every
  function `F_j` of a family from that one rotation.

Notes on the paper.

* The paper says to multiply by `a_rot` "before step 7 of the bootstrapping procedure". In
  Figure 2 `F-Bootstrap`, step 7 is the blind rotation itself and the text multiplies the
  *blind rotated* accumulator, so the multiplication happens after step 7 and before the
  modulus switch of step 8. We formalize that order.
* The paper gives no algorithm for the packing key ("an additional packing key that works as
  the NTRU to LWE key switching procedure but has NTRU ciphertexts instead of LWE
  ciphertexts"), so there is nothing to prove about it. Sending LWE ciphertexts modulo `N`
  directly "start[s] step four" (in `F-Bootstrap`, step 2 onward), which is the same
  computation from `c_pre` on.
* The extension to `ℤ_p` with `p = ∏ t₁,ᵢ` pairwise coprime is the Chinese remainder theorem
  (`ZMod.prodEquivPi` in Mathlib) applied componentwise to `dec_fmul`.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q P N n : ℕ} [NeZero N]

/-! ### Decryption from an integer message lift -/

/-- **Theorem** ([Klu22, Definition 3] decryption, any integer lift). If `f·c = Δ_Q(t)·w + e`
with `|w_i| ≤ W`, `‖e‖_∞ ≤ E` and `2(t E + r_t(Q) W) < Q`, then coefficient `i` decrypts to
`w_i mod t`. -/
theorem dec_of_isNtru [NeZero Q] [Fact (1 < Q)] {t : ℕ} [NeZero t] {f w : Rz N} {c : Rq Q N}
    {E W : ℤ} (h : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * w)) E) (i : Fin N)
    (hw : |coeff w i| ≤ W) {M : ZMod t} (hM : ((coeff w i : ℤ) : ZMod t) = M)
    (hdec : 2 * ((t : ℤ) * E + scaleRem Q t * W) < Q) : dec t f c i = M := by
  obtain ⟨e, he, hb⟩ := h
  unfold dec YASHE.dec
  rw [he, map_add, Pi.add_apply, coeff_red, coeff_red, LTV.coeff_intCast_mul, ← Int.cast_add]
  apply decodeMSB_correct M (coeff w i) hM
  have hr : (0 : ℤ) ≤ scaleRem Q t := by positivity
  calc 2 * |(t : ℤ) * coeff e i - scaleRem Q t * coeff w i|
      ≤ 2 * ((t : ℤ) * E + scaleRem Q t * W) := by
        have := abs_sub ((t : ℤ) * coeff e i) (scaleRem Q t * coeff w i)
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hr] at this
        have h1 : (t : ℤ) * |coeff e i| ≤ t * E :=
          mul_le_mul_of_nonneg_left (hb i) (by positivity)
        have h2 : (scaleRem Q t : ℤ) * |coeff w i| ≤ scaleRem Q t * W :=
          mul_le_mul_of_nonneg_left hw hr
        linarith
    _ < Q := hdec

/-! ### Reducing the message lift modulo `t` -/

omit [NeZero N] in
/-- `Q` vanishes in `R_Q`. -/
lemma red_self_mul (k : Rz N) : red Q (((Q : ℤ) : Rz N) * k) = 0 := by
  rw [map_mul, map_intCast, Int.cast_natCast]
  have : ((Q : ℕ) : Rq Q N) = algebraMap (ZMod Q) (Rq Q N) (Q : ZMod Q) := by
    rw [map_natCast]
  rw [this, ZMod.natCast_self, map_zero, zero_mul]

/-- **Theorem** (the message lift is defined modulo `t`). Since `Δ_Q(t)·t = Q − r_t(Q)`,
replacing the lift `u` by `u − t·k` changes `f·c − Δ·u` by `r_t(Q)·k`: the noise grows by
`r_t(Q)·‖k‖_∞`. -/
theorem IsNtru.reduce_msg {t : ℕ} {f u k : Rz N} {c : Rq Q N} {E K : ℤ}
    (h : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E) (hk : ∀ i, |coeff k i| ≤ K) :
    IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * (u - ((t : ℤ) : Rz N) * k)))
      (E + scaleRem Q t * K) := by
  obtain ⟨e, he, hb⟩ := h
  have hsum : (t : ℤ) * scale Q t + scaleRem Q t = Q := by
    exact_mod_cast scale_mul_add_scaleRem Q t
  refine ⟨e - ((scaleRem Q t : ℤ) : Rz N) * k, ?_, fun i => ?_⟩
  · have hz : ((scale Q t : ℤ) : Rz N) * (u - ((t : ℤ) : Rz N) * k)
        + (e - ((scaleRem Q t : ℤ) : Rz N) * k)
        = ((scale Q t : ℤ) : Rz N) * u + e - ((Q : ℤ) : Rz N) * k := by
      rw [← hsum]; push_cast; ring
    rw [he, ← map_add, ← map_add, hz, map_sub, red_self_mul, sub_zero]
  · rw [map_sub, Pi.sub_apply, LTV.coeff_intCast_mul]
    have hr : (0 : ℤ) ≤ scaleRem Q t := by positivity
    calc |coeff e i - (scaleRem Q t : ℤ) * coeff k i|
        ≤ |coeff e i| + |(scaleRem Q t : ℤ) * coeff k i| := abs_sub _ _
      _ = |coeff e i| + scaleRem Q t * |coeff k i| := by rw [abs_mul, abs_of_nonneg hr]
      _ ≤ E + scaleRem Q t * K := add_le_add (hb i) (mul_le_mul_of_nonneg_left (hk i) hr)

/-- **Definition.** The polynomial `b·X^d` (written by its coefficients). -/
noncomputable def carryAt (d : Fin N) (b : ℤ) : Rz N := ofCoeffs fun i => if i = d then b else 0

lemma coeff_carryAt (d : Fin N) (b : ℤ) (i : Fin N) :
    coeff (carryAt d b) i = if i = d then b else 0 := by
  rw [carryAt, coeff_ofCoeffs]

lemma abs_coeff_carryAt_le (d : Fin N) {b : ℤ} (hb : |b| ≤ 1) (i : Fin N) :
    |coeff (carryAt d b) i| ≤ 1 := by
  rw [coeff_carryAt]; split_ifs
  · exact hb
  · simp

/-- **Theorem** (normalizing one message coefficient). If `-t ≤ u_d < 2t`, there is a lift `w`
with `0 ≤ w_d < t`, `w_d ≡ u_d (mod t)`, and noise at most `E + r_t(Q)`. -/
theorem IsNtru.normalize_at {t : ℕ} {f u : Rz N} {c : Rq Q N} {E : ℤ}
    (h : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E) (d : Fin N)
    (hlo : -(t : ℤ) ≤ coeff u d) (hhi : coeff u d < 2 * t) :
    ∃ w : Rz N, 0 ≤ coeff w d ∧ coeff w d < t ∧
      ((coeff w d : ℤ) : ZMod t) = ((coeff u d : ℤ) : ZMod t) ∧
      IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * w)) (E + scaleRem Q t) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = if coeff u d < 0 then -1 else if coeff u d < t then 0 else 1 :=
    ⟨_, rfl⟩
  have hb1 : |b| ≤ 1 := by rw [hb]; split_ifs <;> simp
  have h' := h.reduce_msg (abs_coeff_carryAt_le d hb1)
  rw [mul_one] at h'
  refine ⟨u - ((t : ℤ) : Rz N) * carryAt d b, ?_, ?_, ?_, h'⟩ <;>
    rw [map_sub, Pi.sub_apply, LTV.coeff_intCast_mul, coeff_carryAt, ite_eq_left_of_eq_true _ _ (eq_self d)]
  · rw [hb]; split_ifs <;> linarith
  · rw [hb]; split_ifs <;> linarith
  · simp

/-- **Theorem** ([Klu22, §4.2]: "any further bootstrapping must extract the LWE from position
`d = 1`"). The output of `F-Bootstrap` with a table `F : ℤ_t → ℤ_{t₂}` is, after normalizing the
constant coefficient, a valid input of `F-Bootstrap` at `d = 0` with message modulus `t₂`: its
lift has `0 ≤ w_0 < t₂`, `w_0 ≡ F(m)`, and noise at most `E_out + r_{t₂}(Q)`. -/
theorem fbootstrap_reusable [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
    [NeZero t] [NeZero t₂] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG Eacc Esgn Bf Ein Esg Emsg Eout : ℤ} (F : ZMod t → ZMod t₂)
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hacc : IsNtru f acc (red P (((scale P t₂ : ℤ) : Rz N) * lutPoly N t h t₂ F)) Eacc)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((t₂ / 2 : ℕ) : ℤ) ≤ 2 * P * Eout) :
    ∃ w : Rz N, 0 ≤ coeff w 0 ∧ coeff w 0 < t₂ ∧
      ((coeff w 0 : ℤ) : ZMod t₂) = F ((coeff u d : ℤ) : ZMod t) ∧
      IsNtru f (fbootstrap Lk Lb t ksk bk acc csgn c d) (red Q (((scale Q t₂ : ℤ) : Rz N) * w))
        (Eout + scaleRem Q t₂) := by
  obtain ⟨η, hηb, hy0, hyN, hb⟩ := isNtru_fbootstrap hNt hQP hNQ hLk hQk hLb hPb hc hu0 hut hk
    hbk hsgn hacc (abs_coeff_lutPoly_le F) hf hEin hEsg hEmsg hh hEout
  have hw := abs_coeff_mono_mul_le (2 * h * coeff u d + h + η).toNat
    (abs_coeff_lutPoly_le (N := N) (h := h) F) 0
  have h2 : ((t₂ / 2 : ℕ) : ℤ) ≤ t₂ := by exact_mod_cast Nat.div_le_self t₂ 2
  obtain ⟨w, hw0, hwt, hwc, hn⟩ := hb.normalize_at 0 (by linarith [(abs_le.1 hw).1])
    (by linarith [(abs_le.1 hw).2, (by exact_mod_cast Nat.pos_of_neZero t₂ : (0 : ℤ) < t₂)])
  refine ⟨w, hw0, hwt, ?_, hn⟩
  rw [hwc]
  refine lutPoly_window F hu0 hy0 (by exact_mod_cast hyN) ?_
  rw [show 2 * (h : ℤ) * coeff u d + h + η - (2 * h * coeff u d + h) = η by ring]
  exact lt_of_le_of_lt hηb hh

/-! ### Multiplication with two bootstraps -/

/-- **Definition** ([Klu22, §4.2]). The table `z ↦ z²·w`, with `w = 4⁻¹`, so that
`F(x+y) − F(x−y) = ((x+y)/2)² − ((x−y)/2)²`. -/
def sqQuarter {t : ℕ} (w : ZMod t) (z : ZMod t) : ZMod t := z ^ 2 * w

/-- **Theorem** ([Klu22, §4.2]). If `4w = 1` in `ℤ_t`, then
`((x+y)/2)² − ((x−y)/2)² = x·y`. -/
theorem sqQuarter_sub {t : ℕ} {w : ZMod t} (hw : 4 * w = 1) (x y : ZMod t) :
    sqQuarter w (x + y) - sqQuarter w (x - y) = x * y := by
  unfold sqQuarter; linear_combination (x * y) * hw

/-- **Theorem** ([Klu22, §4.2], "we can compute `x · y = ((x+y)/2)² − ((x−y)/2)² mod t₁` with
only two invocations of the bootstrapping algorithm"). Let `c_x`, `c_y` encrypt `x = u_d` and
`y = v_d` in `[0, t)` (noise `E_x`, `E_y`), let `4w = 1` in `ℤ_t`, and let `c_acc` encrypt the
table `z ↦ z² w`. Then
`F-Bootstrap(c_x + c_y) − F-Bootstrap(c_x − c_y)` decrypts to `x·y` in its constant
coefficient. The inputs `c_x ± c_y` are normalized with `IsNtru.normalize_at`, which costs
`r_t(Q)`; the output modulus is `t₂ = t`. -/
theorem dec_fmul [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h : ℕ}
    [NeZero t] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u v : Rz N} {σ : Fin n → Bool} {cx cy : Rq Q N} {acc csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {Ex Ey EK EG Eacc Esgn Bf Ein Esg Emsg Eout : ℤ} {w : ZMod t} (hw : 4 * w = 1)
    (hx : IsNtru f cx (red Q (((scale Q t : ℤ) : Rz N) * u)) Ex)
    (hy : IsNtru f cy (red Q (((scale Q t : ℤ) : Rz N) * v)) Ey)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t) (hv0 : 0 ≤ coeff v d) (hvt : coeff v d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hacc : IsNtru f acc (red P (((scale P t : ℤ) : Rz N) * lutPoly N t h t (sqQuarter w))) Eacc)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|)
      + 2 * (N : ℕ) * ((Ex + Ey + scaleRem Q t) + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((t / 2 : ℕ) : ℤ) ≤ 2 * P * Eout)
    (hdec : 2 * ((t : ℤ) * (Eout + Eout) + scaleRem Q t * (2 * ((t / 2 : ℕ) : ℤ))) < Q) :
    dec t f (fbootstrap Lk Lb t ksk bk acc csgn (cx + cy) d
        - fbootstrap Lk Lb t ksk bk acc csgn (cx - cy) d) 0
      = ((coeff u d : ℤ) : ZMod t) * ((coeff v d : ℤ) : ZMod t) := by
  -- the two inputs, normalized at coefficient `d`
  have hp := hx.add hy
  rw [← map_add, ← mul_add] at hp
  have hm := hx.sub hy
  rw [← map_sub, ← mul_sub] at hm
  obtain ⟨wp, hp0, hpt, hpc, hp'⟩ := hp.normalize_at d
    (by rw [map_add, Pi.add_apply]; linarith) (by rw [map_add, Pi.add_apply]; linarith)
  obtain ⟨wm, hm0, hmt, hmc, hm'⟩ := hm.normalize_at d
    (by rw [map_sub, Pi.sub_apply]; linarith) (by rw [map_sub, Pi.sub_apply]; linarith)
  have hE : Ex - -Ey = Ex + Ey := by ring
  -- the two bootstraps
  obtain ⟨ηp, hηp, hyp0, hypN, hbp⟩ := isNtru_fbootstrap hNt hQP hNQ hLk hQk hLb hPb hp' hp0 hpt
    hk hbk hsgn hacc (abs_coeff_lutPoly_le _) hf hEin hEsg hEmsg hh hEout
  obtain ⟨ηm, hηm, hym0, hymN, hbm⟩ := isNtru_fbootstrap hNt hQP hNQ hLk hQk hLb hPb hm' hm0 hmt
    hk hbk hsgn hacc (abs_coeff_lutPoly_le _) hf hEin hEsg hEmsg hh hEout
  -- their difference
  have hs := hbp.sub hbm
  rw [← map_sub, ← mul_sub] at hs
  refine dec_of_isNtru hs 0 ?_ ?_ hdec
  · rw [map_sub, Pi.sub_apply]
    have h1 := abs_coeff_mono_mul_le (2 * h * coeff wp d + h + ηp).toNat
      (abs_coeff_lutPoly_le (N := N) (h := h) (sqQuarter w)) 0
    have h2 := abs_coeff_mono_mul_le (2 * h * coeff wm d + h + ηm).toNat
      (abs_coeff_lutPoly_le (N := N) (h := h) (sqQuarter w)) 0
    have := abs_sub (coeff (mono N (2 * h * coeff wp d + h + ηp).toNat
      * lutPoly N t h t (sqQuarter w)) 0) (coeff (mono N (2 * h * coeff wm d + h + ηm).toNat
      * lutPoly N t h t (sqQuarter w)) 0)
    linarith
  · rw [map_sub, Pi.sub_apply, Int.cast_sub]
    have hwin : ∀ (z η : ℤ), 0 ≤ z → |η| ≤ Ein + Emsg → 0 ≤ 2 * h * z + h + η →
        2 * h * z + h + η < N →
        ((coeff (mono N (2 * h * z + h + η).toNat * lutPoly N t h t (sqQuarter w)) 0 : ℤ)
          : ZMod t) = sqQuarter w (z : ZMod t) := by
      intro z η hz hη h0 hN
      refine lutPoly_window _ hz h0 (by exact_mod_cast hN) ?_
      rw [show 2 * (h : ℤ) * z + h + η - (2 * h * z + h) = η by ring]
      exact lt_of_le_of_lt hη hh
    rw [hwin _ _ hp0 hηp hyp0 hypN, hwin _ _ hm0 hηm hym0 hymN, hpc, hmc, map_add, map_sub,
      Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, sqQuarter_sub hw]

/-! ### Building accumulators from a gadget encryption of `f⁻¹` -/

/-- **Algorithm** ([Klu22, §4.2] "Building Accumulators"). From the public gadget ciphertext
`c_G = G-NTRU(f, f⁻¹)` the evaluator builds the accumulator of its rotation polynomial
`a_rot` as `GMul(c_G, Δ_P(t₂)·a_rot)`. -/
noncomputable def buildAcc (Lg t₂ : ℕ) {ℓg : ℕ} (cG : Fin ℓg → Rq P N) (a : Rz N) : Rq P N :=
  NTRUnu.gmul Lg cG (red P (((scale P t₂ : ℤ) : Rz N) * a))

/-- **Theorem** ([Klu22, §4.2] "Building Accumulators", with [Klu22, Lemma 5]). If `c_G`
is a gadget encryption of `f⁻¹` (its `k`-th entry encrypts `f⁻¹·L^k`, so `f·c_G[k] = L^k + e_k`)
with noise `E_G`, then `buildAcc` encrypts `Δ_P(t₂)·a_rot·f⁻¹` with noise at most
`ℓ N (L−1) E_G`: "the error due to gadget multiplication is a tiny fraction of the error due to
blind rotation". -/
theorem isNtru_buildAcc [Fact (1 < P)] {Lg ℓg : ℕ} (hLg : 0 < Lg) (hPg : P ≤ Lg ^ ℓg)
    {f : Rz N} {finv : Rq P N} (hfinv : red P f * finv = 1) {cG : Fin ℓg → Rq P N} {EG : ℤ}
    (hG : IsGadget Lg f cG (red P f * finv) EG) (t₂ : ℕ) (a : Rz N) :
    IsNtru f (buildAcc Lg t₂ cG a) (red P (((scale P t₂ : ℤ) : Rz N) * a))
      (ℓg * (N * (Lg - 1) * EG)) := by
  rw [hfinv] at hG
  have := hG.gmul hLg hPg (red P (((scale P t₂ : ℤ) : Rz N) * a))
  rwa [one_mul] at this

/-- **Theorem** ([Klu22, §4.2] "Building Accumulators" with [Klu22, Theorem 1]). With both the
sign accumulator (`a_sgn`, message modulus `2N`) and the table accumulator (`a_rot = lutPoly F`)
built from one gadget encryption of `f⁻¹`, `F-Bootstrap` still decrypts to `F(m)`. -/
theorem dec_fbootstrap_buildAcc [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
    [NeZero t] [NeZero t₂] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb Lg ℓg : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb)
    (hPb : P ≤ Lb ^ ℓb) (hLg : 0 < Lg) (hPg : P ≤ Lg ^ ℓg)
    {f u : Rz N} {finv : Rq P N} {σ : Fin n → Bool} {c : Rq Q N} {cG : Fin ℓg → Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG EGg Bf Ein Esg Emsg Eout : ℤ} (F : ZMod t → ZMod t₂)
    (hfinv : red P f * finv = 1) (hG : IsGadget Lg f cG (red P f * finv) EGg)
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (ℓg * (N * (Lg - 1) * EGg)
      + n * (ℓb * (N * (Lb - 1) * EG))) + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (ℓg * (N * (Lg - 1) * EGg)
      + n * (ℓb * (N * (Lb - 1) * EG))) + 2 * P * ((t₂ / 2 : ℕ) : ℤ) ≤ 2 * P * Eout)
    (hdec : 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ)) < Q) :
    dec t₂ f (fbootstrap Lk Lb t ksk bk (buildAcc Lg t₂ cG (lutPoly N t h t₂ F))
      (buildAcc Lg (2 * N) cG (signPoly N)) c d) 0 = F ((coeff u d : ℤ) : ZMod t) :=
  dec_fbootstrap hNt hQP hNQ hLk hQk hLb hPb F hc hu0 hut hk hbk
    (isNtru_buildAcc hLg hPg hfinv hG (2 * N) (signPoly N))
    (isNtru_buildAcc hLg hPg hfinv hG t₂ _) hf hEin hEsg hEmsg hh hEout hdec

/-! ### Amortization: many functions from one blind rotation -/

/-- **Algorithm** ([Klu22, §4.2] "Amortization", steps 1–7 of `F-Bootstrap`). The single blind
rotation of an accumulator that encrypts `Δ_P(t₂)·f⁻¹` (no rotation polynomial). -/
noncomputable def fRotate (Lk Lb t : ℕ) {ℓk ℓb : ℕ}
    (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q) (bk : Fin n → Fin ℓb → Rq P N)
    (acc csgn : Rq P N) (c : Rq Q N) (d : Fin N) : Rq P N :=
  blindRotate Lb bk (fIn Lk Lb t ksk bk csgn c d) acc

/-- **Algorithm** ([Klu22, §4.2] "Amortization", then step 8). "We multiply the blind rotated
accumulator with `a_rot`", then switch the modulus to `Q`. Each function costs one plaintext
multiplication and one modulus switch. -/
noncomputable def amortOut (Q : ℕ) (arot : Rz N) (R : Rq P N) : Rq Q N :=
  NTRUnu.modSwitch P Q (red P arot * R)

/-- **Theorem** ([Klu22, §4.2] "Amortization", worst case). "The resulting message is the same,
but … the noise rate will be greater and dependent on the norm of `a_rot`": the noise before
the modulus switch is `‖a_rot‖₁·(E_acc + n ℓ N (L−1) E_G)`. -/
theorem isNtru_amortOut [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
    [NeZero t] [NeZero t₂] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u arot : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG Eacc Esgn A Bf Ein Esg Emsg Eout : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hacc : IsNtru f acc (red P ((scale P t₂ : ℤ) : Rz N)) Eacc)
    (ha : ∀ i, |coeff arot i| ≤ A) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (l1 arot * (Eacc + n * (ℓb * (N * (Lb - 1) * EG))))
      + 2 * P * A ≤ 2 * P * Eout) :
    ∃ η : ℤ, |η| ≤ Ein + Emsg ∧ 0 ≤ 2 * h * coeff u d + h + η ∧ 2 * h * coeff u d + h + η < N ∧
      IsNtru f (amortOut Q arot (fRotate Lk Lb t ksk bk acc csgn c d))
        (red Q (((scale Q t₂ : ℤ) : Rz N) * (mono N (2 * h * coeff u d + h + η).toNat * arot)))
        Eout := by
  obtain ⟨η, hηb, hy0, hyN, hval⟩ := phase_fIn hNt hQP hNQ hLk hQk hLb hPb hc hu0 hut hk hbk
    hsgn hf hEin hEsg hEmsg hh
  refine ⟨η, hηb, hy0, hyN, ?_⟩
  have h7 := hacc.blindRotate hLb hPb hbk (fIn Lk Lb t ksk bk csgn c d)
  rw [hval] at h7
  have h7' := h7.mul arot
  have hW : red P arot * (red P (mono N (2 * h * coeff u d + h + η).toNat)
        * red P ((scale P t₂ : ℤ) : Rz N))
      = red P (((scale P t₂ : ℤ) : Rz N) * (mono N (2 * h * coeff u d + h + η).toNat * arot)) := by
    simp only [map_mul]; ring
  rw [hW] at h7'
  exact h7'.modSwitch_lift (t := t₂) hQP hf (fun i => abs_coeff_mono_mul_le _ ha i) hEout

/-- **Theorem** ([Klu22, §4.2] "Amortization": "compute multiple functions on the same input
with only a single invocation of the bootstrapping algorithm"). One blind rotation
`R = fRotate(…)` serves every table `F_j` of a family: `amortOut(lutPoly F_j, R)` decrypts to
`F_j(m)` in its constant coefficient. -/
theorem dec_amortOut_family [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
    [NeZero t] [NeZero t₂] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG Eacc Esgn Bf Ein Esg Emsg : ℤ} {ι : Type*}
    (Fs : ι → ZMod t → ZMod t₂) (Eout : ι → ℤ)
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hacc : IsNtru f acc (red P ((scale P t₂ : ℤ) : Rz N)) Eacc)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : ∀ j, (P : ℤ) * (N * Bf)
      + 2 * Q * (l1 (lutPoly N t h t₂ (Fs j)) * (Eacc + n * (ℓb * (N * (Lb - 1) * EG))))
      + 2 * P * ((t₂ / 2 : ℕ) : ℤ) ≤ 2 * P * Eout j)
    (hdec : ∀ j, 2 * ((t₂ : ℤ) * Eout j + scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ)) < Q) (j : ι) :
    dec t₂ f (amortOut Q (lutPoly N t h t₂ (Fs j)) (fRotate Lk Lb t ksk bk acc csgn c d)) 0
      = Fs j ((coeff u d : ℤ) : ZMod t) := by
  obtain ⟨η, hηb, hy0, hyN, hb⟩ := isNtru_amortOut hNt hQP hNQ hLk hQk hLb hPb hc hu0 hut hk hbk
    hsgn hacc (abs_coeff_lutPoly_le (Fs j)) hf hEin hEsg hEmsg hh (hEout j)
  refine dec_of_isNtru hb 0 (abs_coeff_mono_mul_le _ (abs_coeff_lutPoly_le (Fs j)) 0) ?_ (hdec j)
  refine lutPoly_window _ hu0 hy0 (by exact_mod_cast hyN) ?_
  rw [show 2 * (h : ℤ) * coeff u d + h + η - (2 * h * coeff u d + h) = η by ring]
  exact lt_of_le_of_lt hηb hh

end FheSchemes.NTRU.NTRUnu
