/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.BlindRotate

/-!
# NTRU-ν-um bootstrapping ([Klu22, Figure 2 `Bootstrap`, Theorem 1])

`Bootstrap(c, Ksk, Bk, c_acc, d)`:

1. `c_LWE ← KSwitch(Ksk, c, d)` (modulo `Q`, [Klu22, Definition 4]);
2. `c_in ← ModSwitch(c_LWE, 2N)` ([Klu22, Lemma 7]);
3. `c_acc,out ← BlindRotate(c_in, Bk, c_acc)` (modulo `P`, [Klu22, Figure 1]);
4. `c_out ← ModSwitch(c_acc,out, Q)` ([Klu22, Lemma 6]).

* `isNtru_bootstrap` : [Klu22, Theorem 1] for `Bootstrap`, worst case. If `c` encrypts
  `Δ_Q·u` (so its `d`-th coefficient carries the message `u_d ∈ ℤ_{t₁}`) and the accumulator
  encrypts `Δ_P·a_rot` key-dependently, then `c_in` has phase `y = Δ_{2N} u_d + η_in` with
  `|η_in| ≤ E_in`, and `c_out` encrypts `Δ_Q·(X^y·a_rot)` key-dependently with noise at most
  `E_out`, for the explicit `E_in`, `E_out` of the hypotheses (the worst-case forms of the
  variances `σ²_in`, `σ²_out` of [Klu22, Table 2]).
* `dec_bootstrap` : with the rotation-polynomial property of [Klu22, Theorem 1]
  (`(a_rot·X^y)[0] = F(m)` for every phase `y` the noise allows), the constant coefficient of
  `c_out` decrypts to `F(m)`.

The paper's message `(Q/t₂)·F(m)·f⁻¹` is the constant coefficient of `Δ_Q·(X^y·a_rot)·f⁻¹`; the
other coefficients are the rest of the rotated polynomial.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q P N n : ℕ} [NeZero N]

/-- **Algorithm** ([Klu22, Figure 2] `Bootstrap`). -/
noncomputable def bootstrap (Lk Lb : ℕ) {ℓk ℓb : ℕ} (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q)
    (bk : Fin n → Fin ℓb → Rq P N) (acc : Rq P N) (c : Rq Q N) (d : Fin N) : Rq Q N :=
  NTRUnu.modSwitch P Q (blindRotate Lb bk (lweModSwitch Q (2 * N) (kswitch Lk ksk c d)) acc)

/-- **Theorem** ([Klu22, Theorem 1], `Bootstrap`, worst case). -/
theorem isNtru_bootstrap [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t₁ t₂ : ℕ}
    [NeZero t₁] [NeZero t₂] (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u a : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E U EK EG Eacc A Bf Ein Eout : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t₁ : ℤ) : Rz N) * u)) E) (hu : |coeff u d| ≤ U)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hacc : IsNtru f acc (red P (((scale P t₂ : ℤ) : Rz N) * a)) Eacc)
    (ha : ∀ i, |coeff a i| ≤ A) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * U ≤ 2 * Q * Ein)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG))) + 2 * P * A
      ≤ 2 * P * Eout) :
    ∃ η : ℤ, |η| ≤ Ein ∧ IsNtru f (bootstrap Lk Lb ksk bk acc c d)
      (red Q (((scale Q t₂ : ℤ) : Rz N)
        * (mono N (((scale (2 * N) t₁ * coeff u d + η : ℤ) : ZMod (2 * N))).val * a))) Eout := by
  have : Fact (1 < 2 * N) := ⟨by have := Nat.pos_of_neZero N; omega⟩
  -- step 1: key switching
  have h1 := hc.kswitch hLk hQk hk d
  have hμ : coeff (red Q (((scale Q t₁ : ℤ) : Rz N) * u)) d
      = ((scale Q t₁ * coeff u d : ℤ) : ZMod Q) := by
    rw [coeff_red, LTV.coeff_intCast_mul]
  rw [hμ] at h1
  -- step 2: LWE modulus switching to `2N`
  have h2 := h1.modSwitch (p := 2 * N) (t := t₁) (σ := fun j => bit (σ j)) hNQ hu hEin
  obtain ⟨η, hη, hηb⟩ := h2
  refine ⟨η, hηb, ?_⟩
  -- step 3: blind rotation
  have h3 := hacc.blindRotate hLb hPb hbk (lweModSwitch Q (2 * N) (kswitch Lk ksk c d))
  rw [hη, ← map_mul] at h3
  have hW : mono N (((scale (2 * N) t₁ * coeff u d : ℤ) : ZMod (2 * N)) + (η : ZMod (2 * N))).val
      * (((scale P t₂ : ℤ) : Rz N) * a)
      = ((scale P t₂ : ℤ) : Rz N) * (mono N (((scale (2 * N) t₁ * coeff u d + η : ℤ) :
          ZMod (2 * N))).val * a) := by
    push_cast; ring
  rw [hW] at h3
  -- step 4: NTRU modulus switching back to `Q`
  refine h3.modSwitch_lift (t := t₂) hQP hf (fun i => abs_coeff_mono_mul_le _ ha i) ?_
  linarith

/-- **Theorem** ([Klu22, Theorem 1], decryption of the bootstrapped ciphertext). If the
rotation polynomial satisfies `(X^y·a_rot)[i₀] ≡ F (mod t₂)` for every phase
`y = Δ_{2N} u_d + η` with `|η| ≤ E_in`, and `2(t₂ E_out + r_{t₂}(Q)·A) < Q`, then
coefficient `i₀` of `Bootstrap(c, …)` decrypts to `F`. The paper reads the constant
coefficient (`i₀ = 0`, its index `[1]`). -/
theorem dec_bootstrap [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t₁ t₂ : ℕ}
    [NeZero t₁] [NeZero t₂] (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u a : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E U EK EG Eacc A Bf Ein Eout : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t₁ : ℤ) : Rz N) * u)) E) (hu : |coeff u d| ≤ U)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hacc : IsNtru f acc (red P (((scale P t₂ : ℤ) : Rz N) * a)) Eacc)
    (ha : ∀ i, |coeff a i| ≤ A) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * U ≤ 2 * Q * Ein)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG))) + 2 * P * A
      ≤ 2 * P * Eout)
    (F : ZMod t₂) (i₀ : Fin N)
    (hrot : ∀ η : ℤ, |η| ≤ Ein → ((coeff (mono N
        (((scale (2 * N) t₁ * coeff u d + η : ℤ) : ZMod (2 * N))).val * a) i₀ : ℤ) : ZMod t₂) = F)
    (hdec : 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * A) < Q) :
    dec t₂ f (bootstrap Lk Lb ksk bk acc c d) i₀ = F := by
  obtain ⟨η, hηb, e, he, hb⟩ := isNtru_bootstrap hQP hNQ hLk hQk hLb hPb hc hu hk hbk hacc ha hf
    hEin hEout
  set w : Rz N := mono N (((scale (2 * N) t₁ * coeff u d + η : ℤ) : ZMod (2 * N))).val * a
  have hw : |coeff w i₀| ≤ A := abs_coeff_mono_mul_le _ ha i₀
  unfold dec YASHE.dec
  rw [he, map_add, Pi.add_apply, coeff_red, coeff_red, LTV.coeff_intCast_mul, ← Int.cast_add]
  apply decodeMSB_correct F (coeff w i₀) (hrot η hηb)
  have hr : (0 : ℤ) ≤ scaleRem Q t₂ := by positivity
  calc 2 * |(t₂ : ℤ) * coeff e i₀ - scaleRem Q t₂ * coeff w i₀|
      ≤ 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * A) := by
        have := abs_sub ((t₂ : ℤ) * coeff e i₀) (scaleRem Q t₂ * coeff w i₀)
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hr] at this
        have h1 : (t₂ : ℤ) * |coeff e i₀| ≤ t₂ * Eout :=
          mul_le_mul_of_nonneg_left (hb i₀) (by positivity)
        have h2 : (scaleRem Q t₂ : ℤ) * |coeff w i₀| ≤ scaleRem Q t₂ * A :=
          mul_le_mul_of_nonneg_left hw hr
        linarith
    _ < Q := hdec

end FheSchemes.NTRU.NTRUnu
