/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.ModSwitch
import FheSchemes.Lattice.LWE.Defs
import FheSchemes.Common.NegacyclicMulCoeff

/-!
# NTRU-ν-um: NTRU-to-LWE key switching and LWE modulus switching ([Klu22, §3])

* `kswitch` : [Klu22, Definition 4]. With `Ksk[i, k] = LWE_s(f_i·L^k)`,
  `KSwitch(Ksk, c, d) = Σ_{i,k} G⁻¹(±c_{d-i})_k · Ksk[i, k]` encrypts `(f·c)_d` under `s`.
* `IsNtru.kswitch` : [Klu22, Lemma 4], worst case: noise `e_d + Σ_{i,k} digit·η_{i,k}`, at
  most `E + N·ℓ·(L-1)·E_K`.
* `IsLwe.modSwitch` : [Klu22, Lemma 7], worst case, for an integer secret `σ` with
  `‖σ‖₁ = Σ|σ_j|` (for binary `s`, `‖σ‖₁ = Ha(s)`): `2Q‖η'‖ ≤ Q(1 + ‖σ‖₁) + 2pE + 2QU`.

## Modelling choices

* LWE ciphertexts are those of `Lattice/LWE` with phase `b - ⟨a, s⟩`; the paper writes
  `c[1] = -⟨c[2:n+1], s⟩ + e + m` with phase `c[1] + ⟨c[2:n+1], s⟩`, i.e. its `c[2:n+1]` is
  our `-a`. Only signs in the blind rotation change.
* Digits as in `NTRUnu.Defs` (unsigned, `[0, L)`).
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q N n : ℕ} [NeZero N]

/-- **Definition** (LWE ciphertext with integer noise). `φ_s(c) = μ + η` with `|η| ≤ B`. -/
def IsLwe (s : LWE.Secret n Q) (c : LWE.Ciphertext n Q) (μ : ZMod Q) (B : ℤ) : Prop :=
  ∃ η : ℤ, LWE.phase s c = μ + η ∧ |η| ≤ B

/-- **Algorithm** (linear combination of LWE ciphertexts). -/
def lweSum {ι : Type*} [Fintype ι] (w : ι → ZMod Q) (c : ι → LWE.Ciphertext n Q) :
    LWE.Ciphertext n Q :=
  ⟨∑ j, w j • (c j).a, ∑ j, w j * (c j).b⟩

lemma phase_lweSum {ι : Type*} [Fintype ι] (s : LWE.Secret n Q) (w : ι → ZMod Q)
    (c : ι → LWE.Ciphertext n Q) :
    LWE.phase s (lweSum w c) = ∑ j, w j * LWE.phase s (c j) := by
  simp only [LWE.phase, lweSum, mul_sub, Finset.sum_sub_distrib, sum_dotProduct, smul_dotProduct,
    smul_eq_mul]

/-- The coefficient vector of a product in `R_Q` is the negacyclic convolution. -/
lemma coeff_mul_rq [Fact (1 < Q)] (x y : Rq Q N) : coeff (x * y) = negConv (coeff x) (coeff y) := by
  conv_lhs => rw [← ofCoeffs_coeff x, ← ofCoeffs_coeff y, ofCoeffs_mul, coeff_ofCoeffs]

/-- **Definition.** The scalar to be decomposed against `f_i` for output coefficient `d`:
`ψ(i, d)·c_{d-i}` with the negacyclic sign `ψ`. -/
noncomputable def ksScalar (c : Rq Q N) (d i : Fin N) : ZMod Q := (negSign d i : ZMod Q) * coeff c (d - i)

/-- **Algorithm** ([Klu22, Definition 4] `KSwitch`). -/
noncomputable def kswitch (L : ℕ) {ℓ : ℕ} (ksk : Fin N → Fin ℓ → LWE.Ciphertext n Q)
    (c : Rq Q N) (d : Fin N) : LWE.Ciphertext n Q :=
  lweSum (fun ik : Fin N × Fin ℓ => ((Decomp.digitNat L (ksScalar c d ik.1).val ik.2 : ℕ) : ZMod Q))
    (fun ik => ksk ik.1 ik.2)

/-- **Definition** ([Klu22, Definition 4] `KSSetup`). `Ksk[i, k]` encrypts `f_i·L^k` under `s`
with noise at most `E_K`. -/
def IsKsk (L : ℕ) {ℓ : ℕ} (s : LWE.Secret n Q) (f : Rz N)
    (ksk : Fin N → Fin ℓ → LWE.Ciphertext n Q) (EK : ℤ) : Prop :=
  ∀ i k, IsLwe s (ksk i k) (((coeff f i : ℤ) : ZMod Q) * (L : ZMod Q) ^ (k : ℕ)) EK

lemma sum_digitNat_cast [NeZero Q] {L ℓ : ℕ} (hQ : Q ≤ L ^ ℓ) (y : ZMod Q) :
    ∑ k : Fin ℓ, ((Decomp.digitNat L y.val k : ℕ) : ZMod Q) * (L : ZMod Q) ^ (k : ℕ) = y := by
  have h := Decomp.sum_digitNat_mul_pow L y.val ℓ
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt y) hQ)] at h
  have := congrArg (fun v : ℕ => (v : ZMod Q)) h
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id', id] at this
  exact this

/-- **Theorem** ([Klu22, Lemma 4], worst case). If `c` is an NTRU ciphertext with `f·c = W + e`
(`‖e‖_∞ ≤ E`) and `Ksk` is a key-switching key with noise at most `E_K`, then
`KSwitch(Ksk, c, d)` is an LWE encryption of `W_d` under `s` with noise at most
`E + N·ℓ·(L-1)·E_K`. -/
theorem IsNtru.kswitch [NeZero Q] [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ)
    {s : LWE.Secret n Q} {f : Rz N} {c W : Rq Q N} {E EK : ℤ} (h : IsNtru f c W E)
    {ksk : Fin N → Fin ℓ → LWE.Ciphertext n Q} (hk : IsKsk L s f ksk EK) (d : Fin N) :
    IsLwe s (NTRUnu.kswitch L ksk c d) (coeff W d) (E + N * ℓ * (L - 1) * EK) := by
  obtain ⟨e, he, hb⟩ := h
  choose η hη hηb using hk
  set dg : Fin N → Fin ℓ → ℕ := fun i k => Decomp.digitNat L (ksScalar c d i).val k
  refine ⟨coeff e d + ∑ ik : Fin N × Fin ℓ, (dg ik.1 ik.2 : ℤ) * η ik.1 ik.2, ?_, ?_⟩
  · rw [NTRUnu.kswitch, phase_lweSum]
    simp only [hη]
    -- `(f·c)_d = Σ_i f_i · ψ(i,d) c_{d-i}`
    have hfc : coeff (red Q f * c) d = ∑ i, ((coeff f i : ℤ) : ZMod Q) * ksScalar c d i := by
      rw [coeff_mul_rq, negConv_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_red, ksScalar]; ring
    have hW : coeff (red Q f * c) d = coeff W d + ((coeff e d : ℤ) : ZMod Q) := by
      rw [he, map_add, Pi.add_apply, coeff_red]
    have hsplit : ∀ ik : Fin N × Fin ℓ, ((dg ik.1 ik.2 : ℕ) : ZMod Q)
        * (((coeff f ik.1 : ℤ) : ZMod Q) * (L : ZMod Q) ^ (ik.2 : ℕ) + ((η ik.1 ik.2 : ℤ) : ZMod Q))
        = ((coeff f ik.1 : ℤ) : ZMod Q) * (((dg ik.1 ik.2 : ℕ) : ZMod Q) * (L : ZMod Q) ^ (ik.2 : ℕ))
          + (((dg ik.1 ik.2 : ℤ) * η ik.1 ik.2 : ℤ) : ZMod Q) := by
      intro ik; push_cast; ring
    rw [Finset.sum_congr rfl fun ik _ => hsplit ik, Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    simp only [dg, sum_digitNat_cast hQ]
    rw [← hfc, hW]
    push_cast; ring
  · have h1 : ∀ ik : Fin N × Fin ℓ, |(dg ik.1 ik.2 : ℤ) * η ik.1 ik.2| ≤ (L - 1) * EK := by
      intro ik
      rw [abs_mul, Nat.abs_cast]
      have hd : (dg ik.1 ik.2 : ℤ) ≤ L - 1 := by
        have := Decomp.digitNat_lt hL (ksScalar c d ik.1).val ik.2; simp only [dg]; omega
      exact mul_le_mul hd (hηb _ _) (abs_nonneg _) (by omega)
    have h2 := Finset.abs_sum_le_sum_abs (fun ik : Fin N × Fin ℓ => (dg ik.1 ik.2 : ℤ) * η ik.1 ik.2)
      Finset.univ
    have h3 : ∑ ik : Fin N × Fin ℓ, |(dg ik.1 ik.2 : ℤ) * η ik.1 ik.2|
        ≤ ∑ _ik : Fin N × Fin ℓ, ((L : ℤ) - 1) * EK := Finset.sum_le_sum fun ik _ => h1 ik
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h3
    push_cast at h3
    calc _ ≤ |coeff e d| + |∑ ik : Fin N × Fin ℓ, (dg ik.1 ik.2 : ℤ) * η ik.1 ik.2| := abs_add_le _ _
      _ ≤ E + N * ℓ * (L - 1) * EK := by linarith [hb d]

/-- **Algorithm** ([Klu22, Lemma 7] LWE `ModSwitch`). `⌊(p/Q)·c⌉` entrywise on centered
representatives. -/
noncomputable def lweModSwitch (Q p : ℕ) (c : LWE.Ciphertext n Q) : LWE.Ciphertext n p :=
  ⟨fun j => ((round ((p : ℚ) * (centered (c.a j) : ℚ) / Q) : ℤ) : ZMod p),
    ((round ((p : ℚ) * (centered c.b : ℚ) / Q) : ℤ) : ZMod p)⟩

/-- `|Q·⌊p x/Q⌉ − p x| ≤ Q/2`, doubled. -/
lemma two_mul_abs_round_sub_le {Q p : ℕ} [NeZero Q] (x : ℤ) :
    2 * |(Q : ℤ) * round ((p : ℚ) * (x : ℚ) / Q) - p * x| ≤ Q := by
  have hQ0 : (0 : ℚ) < Q := by exact_mod_cast Nat.pos_of_neZero Q
  have hr := abs_sub_round ((p : ℚ) * (x : ℚ) / Q)
  have : 2 * |(((Q : ℤ) * round ((p : ℚ) * (x : ℚ) / Q) - p * x : ℤ) : ℚ)| ≤ Q := by
    push_cast
    have e1 : (Q : ℚ) * (round ((p : ℚ) * (x : ℚ) / Q) : ℚ) - p * x
        = Q * ((round ((p : ℚ) * (x : ℚ) / Q) : ℚ) - (p : ℚ) * x / Q) := by field_simp
    rw [e1, abs_mul, abs_of_pos hQ0, abs_sub_comm]
    nlinarith
  exact_mod_cast this

/-- **Theorem** ([Klu22, Lemma 7], worst case). Let `s = σ mod Q` for an integer secret `σ`
and let `c` encrypt `Δ_Q u` (`Δ_Q = ⌊Q/t⌋`, `|u| ≤ U`) with noise at most `E`. If `p ≤ Q` then
`ModSwitch(c, p)` encrypts `Δ_p u` under `σ mod p` with noise at most any `E'` with
`Q(1 + ‖σ‖₁) + 2pE + 2QU ≤ 2QE'`. -/
theorem IsLwe.modSwitch [NeZero Q] [Fact (1 < Q)] {p t : ℕ} [NeZero t] (hpQ : p ≤ Q)
    {σ : Fin n → ℤ} {c : LWE.Ciphertext n Q} {u E U E' : ℤ}
    (h : IsLwe (fun j => (σ j : ZMod Q)) c ((scale Q t * u : ℤ) : ZMod Q) E) (hu : |u| ≤ U)
    (hE' : (Q : ℤ) * (1 + ∑ j, |σ j|) + 2 * p * E + 2 * Q * U ≤ 2 * Q * E') :
    IsLwe (fun j => (σ j : ZMod p)) (lweModSwitch Q p c) ((scale p t * u : ℤ) : ZMod p) E' := by
  obtain ⟨η, hη, hηb⟩ := h
  set A : Fin n → ℤ := fun j => centered (c.a j)
  set B : ℤ := centered c.b
  set A' : Fin n → ℤ := fun j => round ((p : ℚ) * (A j : ℚ) / Q)
  set B' : ℤ := round ((p : ℚ) * (B : ℚ) / Q)
  -- the phase over `ℤ`
  have hph : ((B - ∑ j, A j * σ j - scale Q t * u - η : ℤ) : ZMod Q) = 0 := by
    have : LWE.phase (fun j => (σ j : ZMod Q)) c
        = ((B - ∑ j, A j * σ j : ℤ) : ZMod Q) := by
      simp only [LWE.phase, dotProduct, A, B]; push_cast; simp [centered_cast]
    rw [this] at hη
    push_cast at hη ⊢
    rw [hη]; ring
  obtain ⟨K, hK⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).1 hph
  set η' : ℤ := B' - ∑ j, A' j * σ j - scale p t * u - p * K
  refine ⟨η', ?_, ?_⟩
  · simp only [LWE.phase, lweModSwitch, dotProduct, η']
    push_cast
    have : ((p : ℤ) : ZMod p) = 0 := by simp
    rw [show ((p : ZMod p)) = 0 from ZMod.natCast_self p]
    ring
  · -- `Q η' = (Q B' − p B) − Σ (Q A'_j − p A_j) σ_j + p η + (p Δ_Q − Q Δ_p) u`
    have hid : (Q : ℤ) * η' = ((Q : ℤ) * B' - p * B) - ∑ j, ((Q : ℤ) * A' j - p * A j) * σ j
        + p * η + ((p : ℤ) * scale Q t - Q * scale p t) * u := by
      simp only [η']
      have hs : ∑ j, ((Q : ℤ) * A' j - p * A j) * σ j
          = Q * ∑ j, A' j * σ j - p * ∑ j, A j * σ j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]
      linear_combination (p : ℤ) * hK
    have tB := two_mul_abs_round_sub_le (Q := Q) (p := p) B
    have tA : 2 * |∑ j, ((Q : ℤ) * A' j - p * A j) * σ j| ≤ Q * ∑ j, |σ j| := by
      have := Finset.abs_sum_le_sum_abs (fun j => ((Q : ℤ) * A' j - p * A j) * σ j) Finset.univ
      have h2 : ∀ j, 2 * |((Q : ℤ) * A' j - p * A j) * σ j| ≤ Q * |σ j| := by
        intro j
        rw [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (two_mul_abs_round_sub_le (A j)) (abs_nonneg _)
      have h3 : 2 * ∑ j, |((Q : ℤ) * A' j - p * A j) * σ j| ≤ Q * ∑ j, |σ j| := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h2 j
      linarith
    have tη : |(p : ℤ) * η| ≤ p * E := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left hηb (by positivity)
    have tu : |((p : ℤ) * scale Q t - Q * scale p t) * u| ≤ Q * U := by
      rw [abs_mul]
      exact mul_le_mul (abs_scale_diff_le (Nat.pos_of_neZero Q) hpQ (Nat.pos_of_neZero t)) hu
        (abs_nonneg _) (by positivity)
    have hQ0 : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_neZero Q
    have hab : (Q : ℤ) * |η'| = |(Q : ℤ) * η'| := by rw [abs_mul, abs_of_pos hQ0]
    rw [hid] at hab
    have a1 := abs_add_le (((Q : ℤ) * B' - p * B) - ∑ j, ((Q : ℤ) * A' j - p * A j) * σ j
        + p * η) (((p : ℤ) * scale Q t - Q * scale p t) * u)
    have a2 := abs_add_le (((Q : ℤ) * B' - p * B) - ∑ j, ((Q : ℤ) * A' j - p * A j) * σ j)
      ((p : ℤ) * η)
    have a3 := abs_sub ((Q : ℤ) * B' - p * B) (∑ j, ((Q : ℤ) * A' j - p * A j) * σ j)
    have : 2 * Q * |η'| ≤ 2 * Q * E' := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

end FheSchemes.NTRU.NTRUnu
