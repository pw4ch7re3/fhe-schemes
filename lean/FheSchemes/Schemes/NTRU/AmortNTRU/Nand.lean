/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.AmortNTRU.Bootstrap

/-!
# Lin–Wu base scheme: encryption, NAND and the refreshed NAND ([LW26, §3.1])

The polynomial-ring NTRU base scheme of [LW26, §3.1] over `R_q = ℤ_q[X]/(X^n+1)`:

* `NTRU.Enc(m) = (g + Δm) f⁻¹` with `Δ = ⌊q/4⌉` (`baseEnc`, `isNtru_baseEnc`);
* `NTRU.Dec(c) = ⌊2(c·f)/q⌉ mod 2` coefficient-wise, which is `NTRUnu.dec 2`;
* `NTRU.Nand(c₀, c₁) = evk − c₀ − c₁` (`nand`).

## Findings

* `KeyGen` sets `evk = g_evk + ⌊5q/8⌉ f⁻¹`. The proof of [LW26, Lemma 2] uses
  `evk·f = g + 5q/8` with `|g_i| ≤ 1` in every coefficient, which needs
  `evk = (g_evk + ⌊5q/8⌉·𝟙) f⁻¹` with the all-ones `𝟙 = Σ X^i` of the Hadamard context
  (`evkGen`). With `g_evk` outside the `f⁻¹`, `evk·f = f g_evk + ⌊5q/8⌉` and NAND fails:
  `evk_outside_counterexample` (`n = 1`, `q = 97`, `f = 13 = 1 + 4·3`, `g_evk = 1`, `a = b = 0`).
* [LW26, Lemma 2] assumes `(g₀)_i + (g₁)_i < (q−20)/8`, without absolute value; its proof uses
  `|g₀ + g₁| < (q−20)/8`. The signed form fails: `lemma2_signed_counterexample` (`q = 104`,
  `g₀ = g₁ = −26`, `a = b = 0`). We prove the corrected form (`dec_nand`).
* [LW26, Lemma 1] (`Δ = ⌊q/2⌉`, `‖e‖_∞ < Δ/2` ⇒ correct decryption) is false:
  `lemma1_counterexample` (`q = 101`, `Δ = 51`, `g = 25 < 25.5`, `m = 1` decrypts to `0`). Its
  proof instead assumes `g` ternary and `q > 6`. `dec_eq`/`dec_of_isNtru` give the correct
  condition `2(2‖e‖_∞ + (q mod 2)) < q`.

## End to end

`dec_amortBoot_nand` : fresh encryptions of `a`, `b`, their `NTRU.Nand`, and the corrected
[LW26, Algorithm 2] give a ciphertext decrypting (at `t = 8`) to `2·NAND(a, b)`.
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu RLWE

variable {q n : ℕ} [NeZero n]

/-- `⌊q/4⌉` (rounding half up). -/
def roundQ4 (q : ℕ) : ℕ := (q + 2) / 4

/-- `⌊5q/8⌉` (rounding half up). -/
def roundQ58 (q : ℕ) : ℕ := (5 * q + 4) / 8

/-- The binary message polynomial `Σ m_i X^i`. -/
noncomputable def bitPoly (m : Fin n → Bool) : Rz n := ofCoeffs fun k => bit (m k)

/-- **Algorithm** ([LW26, §3.1] `NTRU.Enc`). `(g + Δm)·f⁻¹`. -/
noncomputable def baseEnc (Δ : ℕ) (f g m : Rz n) : Rq q n :=
  red q (g + ((Δ : ℤ) : Rz n) * m) * Ring.inverse (red q f)

/-- **Algorithm** ([LW26, §3.1] `NTRU.KeyGen`, evaluation key, corrected).
`evk = (g_evk + ⌊5q/8⌉·Σ X^i)·f⁻¹`. -/
noncomputable def evkGen (f gevk : Rz n) : Rq q n :=
  red q (gevk + ((roundQ58 q : ℤ) : Rz n) * ones n) * Ring.inverse (red q f)

/-- **Algorithm** ([LW26, §3.1] `NTRU.Nand`). `evk − c₀ − c₁`. -/
noncomputable def nand (evk c₀ c₁ : Rq q n) : Rq q n := evk - c₀ - c₁

lemma isNtru_of_unit {f g M : Rz n} {Eg : ℤ} (hf : IsUnit (red q f))
    (hg : ∀ i, |coeff g i| ≤ Eg) :
    IsNtru f (red q (g + M) * Ring.inverse (red q f)) (red q M) Eg := by
  refine ⟨g, ?_, hg⟩
  rw [← mul_assoc, mul_comm (red q f), mul_assoc, Ring.mul_inverse_cancel _ hf, mul_one,
    map_add]; ring

/-- **Theorem** ([LW26, §3.1]). A fresh encryption satisfies `f·c = Δm + g`. -/
theorem isNtru_baseEnc {f g m : Rz n} {Eg : ℤ} (hf : IsUnit (red q f))
    (hg : ∀ i, |coeff g i| ≤ Eg) (Δ : ℕ) :
    IsNtru f (baseEnc (q := q) Δ f g m) (red q (((Δ : ℤ) : Rz n) * m)) Eg :=
  isNtru_of_unit hf hg

theorem isNtru_evkGen {f gevk : Rz n} {Eg : ℤ} (hf : IsUnit (red q f))
    (hg : ∀ i, |coeff gevk i| ≤ Eg) :
    IsNtru f (evkGen (q := q) f gevk) (red q (((roundQ58 q : ℤ) : Rz n) * ones n)) Eg :=
  isNtru_of_unit hf hg

/-- Moving a bounded part of the message into the noise. -/
lemma IsNtru.msg_add {f : Rz n} {c : Rq q n} {W : Rq q n} {d : Rz n} {E D : ℤ}
    (h : IsNtru f c (W + red q d) E) (hd : ∀ i, |coeff d i| ≤ D) : IsNtru f c W (E + D) := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨d + e, by rw [he, map_add]; ring, fun i => ?_⟩
  rw [map_add, Pi.add_apply]
  exact le_trans (abs_add_le _ _) (by linarith [hb i, hd i])

/-- The `NTRU.Nand` phase, as a polynomial identity: `⌊5q/8⌉𝟙 − ⌊q/4⌉(a + b)
= c·u + d` for any scale `c` and `u = 5 − 2(a+b)`, `d` the coefficient-wise rest. -/
lemma nand_phase_split (a b : Fin n → Bool) (c : ℤ) :
    ((roundQ58 q : ℤ) : Rz n) * ones n - ((roundQ4 q : ℤ) : Rz n) * bitPoly a - ((roundQ4 q : ℤ) : Rz n) * bitPoly b
      = (c : Rz n) * (ofCoeffs fun k => 5 - 2 * (bit (a k) + bit (b k))) +
        ofCoeffs fun k => (roundQ58 q : ℤ) - roundQ4 q * (bit (a k) + bit (b k)) -
          c * (5 - 2 * (bit (a k) + bit (b k))) := by
  apply coeff_injective; funext k
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, LTV.coeff_intCast_mul, ones,
    bitPoly, coeff_ofCoeffs]
  ring

/-- **Theorem** ([LW26, Lemma 2] proof, worst case). If `f·c₀ = ⌊q/4⌉a + e₀`,
`f·c₁ = ⌊q/4⌉b + e₁` and `f·evk = ⌊5q/8⌉𝟙 + e`, then `f·Nand(c₀, c₁) = ⌊q/8⌋(5 − 2(a+b)) + e'`
with `‖e'‖_∞ ≤ ‖e‖ + ‖e₀‖ + ‖e₁‖ + 9` (the rounding of `⌊5q/8⌉, ⌊q/4⌉` against `⌊q/8⌋`). -/
theorem isNtru_nand {f : Rz n} {evk c₀ c₁ : Rq q n} {a b : Fin n → Bool} {Eg E₀ E₁ : ℤ}
    (hevk : IsNtru f evk (red q (((roundQ58 q : ℤ) : Rz n) * ones n)) Eg)
    (h₀ : IsNtru f c₀ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly a)) E₀)
    (h₁ : IsNtru f c₁ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly b)) E₁) :
    IsNtru f (nand evk c₀ c₁)
      (red q (((scale q 8 : ℤ) : Rz n) * ofCoeffs fun k => 5 - 2 * (bit (a k) + bit (b k))))
      (Eg + E₀ + E₁ + 9) := by
  have h := (hevk.sub h₀).sub h₁
  rw [← map_sub, ← map_sub, nand_phase_split a b (scale q 8), map_add] at h
  refine IsNtru.msg_add h fun k => ?_
  rw [coeff_ofCoeffs]
  simp only [roundQ58, roundQ4, scale]
  cases a k <;> cases b k <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
    rw [abs_le] <;> constructor <;> push_cast <;> omega

/-- **Theorem** ([LW26, Lemma 2], corrected: `|g₀ + g₁|` and the noise of `evk` both bounded).
`NTRU.Dec(NTRU.Nand(c₀, c₁)) = NAND(a, b)` when `2(2(E + ⌊q/8⌋ + 2) + (q mod 2)) < q` for the
total noise `E` of `evk − c₀ − c₁`. -/
theorem dec_nand [NeZero q] [Fact (1 < q)] {f : Rz n} {evk c₀ c₁ : Rq q n} {a b : Fin n → Bool}
    {Eg E₀ E₁ : ℤ}
    (hevk : IsNtru f evk (red q (((roundQ58 q : ℤ) : Rz n) * ones n)) Eg)
    (h₀ : IsNtru f c₀ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly a)) E₀)
    (h₁ : IsNtru f c₁ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly b)) E₁)
    (hq : 2 * (2 * (Eg + E₀ + E₁ + (q / 8 : ℕ) + 2) + scaleRem q 2 * 1) < q) (k : Fin n) :
    dec 2 f (nand evk c₀ c₁) k = if a k && b k then 0 else 1 := by
  have h := (hevk.sub h₀).sub h₁
  rw [← map_sub, ← map_sub, nand_phase_split a b (scale q 2)] at h
  -- here `u` is read as `y = 1 − ab`: rewrite the scaled part
  set y : Rz n := ofCoeffs fun k => if a k && b k then 0 else 1
  have hsplit : (((scale q 2 : ℤ) : Rz n) * ofCoeffs fun k => 5 - 2 * (bit (a k) + bit (b k))) +
      (ofCoeffs fun k => (roundQ58 q : ℤ) - roundQ4 q * (bit (a k) + bit (b k)) -
        scale q 2 * (5 - 2 * (bit (a k) + bit (b k))))
      = ((scale q 2 : ℤ) : Rz n) * y + ofCoeffs fun k => (roundQ58 q : ℤ) -
        roundQ4 q * (bit (a k) + bit (b k)) - scale q 2 * (if a k && b k then 0 else 1) := by
    apply coeff_injective; funext j
    simp only [map_add, Pi.add_apply, LTV.coeff_intCast_mul, coeff_ofCoeffs, y]
    ring
  rw [hsplit, map_add] at h
  have h' := IsNtru.msg_add h (D := (q / 8 : ℕ) + 2) fun j => by
    rw [coeff_ofCoeffs]
    simp only [roundQ58, roundQ4, scale]
    cases a j <;> cases b j <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, Bool.and_self,
      Bool.and_false, Bool.and_true] <;> rw [abs_le] <;> constructor <;> push_cast <;> omega
  refine dec_of_isNtru h' k (W := 1) ?_ ?_ (by rw [← add_assoc]; simpa using hq)
  · simp only [y, coeff_ofCoeffs]; split_ifs <;> simp
  · simp only [y, coeff_ofCoeffs]; split_ifs <;> simp

/-- **Theorem** (end to end: [LW26, §3.1] and [LW26, Algorithm 2], corrected). The refreshed
`NTRU.Nand` of fresh encryptions of `a`, `b` decrypts (at `t = 8`) to `2·NAND(a, b)`. -/
theorem dec_amortBoot_nand {Q N : ℕ} [NeZero N] [NeZero q] [Fact (1 < q)] [NeZero Q]
    [Fact (1 < Q)] {L ℓ ℓp LK ℓK LX ℓX : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) (hLK : 0 < LK)
    (hQK : Q ≤ LK ^ ℓK) (hLX : 0 < LX) (hqX : q ≤ LX ^ ℓX)
    {h : ℕ} {d : ℕ → ℕ} {sg : ℕ → Bool} (hd : ∀ j < h, d j < n ∧ d j < 2 ^ ℓp)
    {f : Rz n} (hf : f = sparseKey n d sg h) {Bf : ℤ} (hBf : ∀ i, |coeff f i| ≤ Bf)
    {fQ : Rz N} {BfQ : ℤ} (hBfQ : ∀ i, |coeff fQ i| ≤ BfQ)
    {K : Fin ℓK → Rq Q N} {EK : ℤ} (hK : IsGadget LK fQ K (red Q (autNeg fQ)) EK)
    {bsign : ℕ → Fin ℓ → Rq Q N} {ES : ℤ}
    (hS : ∀ j < h, IsGadget L fQ (bsign j) (red Q fQ * red Q (bit (sg j))) ES)
    {brot : ℕ → Fin ℓp → Fin ℓ → Rq Q N} {EB : ℤ}
    (hB : ∀ j < h, ∀ i, IsGadget L fQ (brot j i) (red Q fQ * red Q (bit (vbit (d j) i))) EB)
    {acc₀ : Rq Q N} {E₀ : ℤ} (h₀ : IsNtru fQ acc₀ (accMsg Q (scale Q 8) 0) E₀)
    {kskExt : Fin N → Fin ℓX → Rq q n} {EX : ℤ}
    (hX : ∀ i, IsGadget LX f (kskExt i) ((coeff fQ i : ℤ) : Rq q n) EX)
    {evk c₀ c₁ : Rq q n} {a b : Fin n → Bool} {Eg Ea Eb : ℤ}
    (hevk : IsNtru f evk (red q (((roundQ58 q : ℤ) : Rz n) * ones n)) Eg)
    (ha : IsNtru f c₀ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly a)) Ea)
    (hb : IsNtru f c₁ (red q (((roundQ4 q : ℤ) : Rz n) * bitPoly b)) Eb)
    (hN : 4 ∣ N) (h2N : 2 * N ≤ q) (hqQ : q ≤ Q) {E₁ E₂ : ℤ}
    (hE₁ : (q : ℤ) * (n * Bf) + 2 * ((2 * N : ℕ) : ℤ) * (Eg + Ea + Eb + 9) + 2 * q * 5
      ≤ 2 * q * E₁)
    (hE₁N : 4 * E₁ < N)
    (hE₂ : (Q : ℤ) * (N * BfQ) + 2 * q * (N * (E₀ + h * (ℓ * (N * (L - 1) * ES) +
      ℓp * (ℓ * (N * (L - 1) * EB)) + ℓK * (N * (LK - 1) * EK))) + N * E₀) + 2 * Q * 2
      ≤ 2 * Q * E₂)
    (hdec : 2 * (8 * (E₂ + N * (ℓX * (n * (LX - 1) * EX))) + scaleRem q 8 * 2) < q)
    (k : Fin n) :
    dec 8 f (amortBoot q L LK K h bsign brot acc₀ LX kskExt (nand evk c₀ c₁)) k
      = if a k && b k then 0 else 2 :=
  dec_amortBoot hL hQ hLK hQK hLX hqX hd hf hBf hBfQ hK hS hB h₀ hX
    (isNtru_nand hevk ha hb) hN h2N hqQ hE₁ hE₁N hE₂ hdec k

/-! ### Counterexamples (`n = 1`, constant polynomials) -/

lemma coeff_red_intCast_zero {q : ℕ} [Fact (1 < q)] (z : ℤ) :
    coeff (red q (z : Rz 1)) 0 = (z : ZMod q) := by
  rw [coeff_red, coeff_intCast]; simp

/-- **Counterexample** ([LW26, Lemma 1]). `q = 101`, `Δ = ⌊101/2⌉ = 51`, `f = 1`, `g = 25`
(`|g| < Δ/2 = 25.5`), `m = 1`: `NTRU.Dec((g + Δm) f⁻¹) = 0 ≠ 1`. -/
theorem lemma1_counterexample :
    round ((101 : ℚ) / 2) = 51 ∧ (25 : ℚ) < 51 / 2 ∧
      dec 2 (1 : Rz 1) (baseEnc (q := 101) 51 1 25 1) 0 = 0 := by
  have : Fact (1 < 101) := ⟨by norm_num⟩
  refine ⟨by norm_num [round_eq], by norm_num, ?_⟩
  have hc : baseEnc (q := 101) 51 (1 : Rz 1) 25 1 = red 101 ((76 : ℤ) : Rz 1) := by
    simp only [baseEnc, map_one, Ring.inverse_one, mul_one]; congr 1; push_cast; norm_num
  rw [dec, YASHE.dec, hc, map_one, one_mul, coeff_red_intCast_zero]
  unfold decodeMSB
  have : centered ((76 : ℤ) : ZMod 101) = -25 := by decide
  rw [this]; norm_num [round_eq]

/-- **Counterexample** ([LW26, Lemma 2], signed hypothesis). `q = 104`, `f = 1`, `a = b = 0`,
`g₀ = g₁ = −26` (so `g₀ + g₁ = −52 < (q−20)/8`), `g_evk = 0`: the NAND output decrypts to
`0 ≠ NAND(0, 0) = 1`. -/
theorem lemma2_signed_counterexample :
    ((-26 : ℤ) + -26 : ℚ) < (104 - 20) / 8 ∧
      dec 2 (1 : Rz 1) (nand (evkGen (q := 104) 1 0) (baseEnc 26 1 (-26) 0)
        (baseEnc 26 1 (-26) 0)) 0 = 0 := by
  have : Fact (1 < 104) := ⟨by norm_num⟩
  refine ⟨by norm_num, ?_⟩
  have hones : ones 1 = 1 := by
    apply coeff_injective; funext k
    rw [ones, coeff_ofCoeffs, ← map_one (AdjoinRoot.of _), ← Int.cast_one, coeff_of]
    simp [Fin.fin_one_eq_zero k]
  have hc : nand (evkGen (q := 104) (1 : Rz 1) 0) (baseEnc 26 1 (-26) 0) (baseEnc 26 1 (-26) 0)
      = red 104 ((117 : ℤ) : Rz 1) := by
    simp only [nand, evkGen, baseEnc, map_one, Ring.inverse_one, mul_one, hones, roundQ58]
    simp only [map_intCast, zero_add, mul_zero, add_zero]
    have h26 : red 104 (26 : Rz 1) = 26 := map_ofNat _ 26
    rw [map_neg, h26]; norm_num
  rw [dec, YASHE.dec, hc, map_one, one_mul, coeff_red_intCast_zero]
  unfold decodeMSB
  have : centered ((117 : ℤ) : ZMod 104) = 13 := by decide
  rw [this]; norm_num [round_eq]

/-- **Counterexample** ([LW26, §3.1] `KeyGen` as written: `evk = g_evk + ⌊5q/8⌉ f⁻¹`).
`q = 97`, `f = 13 = 1 + 4·3` (`f⁻¹ = 15`), `g_evk = 1`, `c₀ = c₁ = 0` (fresh encryptions of
`a = b = 0` with `g₀ = g₁ = 0`): `f·evk = 13 + 61 = 74` and the NAND output decrypts to
`0 ≠ 1`. -/
theorem evk_outside_counterexample :
    roundQ58 97 = 61 ∧
      dec 2 (13 : Rz 1) (nand ((1 : Rq 97 1) + ((roundQ58 97 : ℤ) : Rq 97 1) *
        Ring.inverse (red 97 13)) 0 0) 0 = 0 := by
  have : Fact (1 < 97) := ⟨by norm_num⟩
  refine ⟨rfl, ?_⟩
  have h13 : red 97 (13 : Rz 1) = ((13 : ℤ) : Rq 97 1) := by
    rw [← map_intCast (red 97)]; norm_num
  have hinv : ((13 : ℤ) : Rq 97 1) * ((15 : ℤ) : Rq 97 1) = 1 := by
    rw [← Int.cast_mul, ← map_intCast (red 97), ← map_one (red 97), ← Int.cast_one (R := Rz 1)]
    rw [map_intCast, map_intCast]
    have : ((195 : ℤ) : ZMod 97) = ((1 : ℤ) : ZMod 97) := by decide
    rw [show ((13 * 15 : ℤ) : Rq 97 1) = AdjoinRoot.of _ ((195 : ℤ) : ZMod 97) by
      rw [map_intCast]; norm_num, this, map_intCast]
  have hunit : IsUnit ((13 : ℤ) : Rq 97 1) := IsUnit.of_mul_eq_one _ hinv
  have hc : red 97 (13 : Rz 1) * nand ((1 : Rq 97 1) + ((roundQ58 97 : ℤ) : Rq 97 1) *
      Ring.inverse (red 97 13)) 0 0 = red 97 ((74 : ℤ) : Rz 1) := by
    rw [nand, sub_zero, sub_zero, h13, mul_add, mul_one, mul_left_comm,
      Ring.mul_inverse_cancel _ hunit, mul_one, map_intCast, show roundQ58 97 = 61 from rfl]
    push_cast; norm_num
  rw [dec, YASHE.dec, hc, coeff_red_intCast_zero]
  unfold decodeMSB
  have : centered ((74 : ℤ) : ZMod 97) = -23 := by decide
  rw [this]; norm_num [round_eq]

end FheSchemes.NTRU.AmortNTRU
