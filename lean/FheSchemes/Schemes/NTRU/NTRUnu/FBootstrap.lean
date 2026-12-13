/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.TestPoly

/-!
# NTRU-ν-um full-domain functional bootstrapping ([Klu22, Figure 2 `F-Bootstrap`, §4, Theorem 1])

`F-Bootstrap(c, Ksk, Bk, c_acc, c_sgn, d, t)`:

1. `c_Ksk ← KSwitch(Ksk, c, d) ∈ ℤ_Q^{n+1}`;
2. `c_pre ← ModSwitch(c_Ksk, N) + [⌊N/2t⌉, 0]` (`addB`, the shift is added to the body);
3. `c_acc,msg ← BlindRotate(Bk, c_sgn, c_pre)`, reading the entries of `c_pre ∈ ℤ_N` as
   elements of `ℤ_{2N}` (`liftCt`);
4. `c_msg ← KSwitch(Ksk, c_acc,msg, 1)` (the paper writes `Bk`; the key-switching key is
   meant, and `c_acc,msg` is first switched from `P` to `Q`, as in `Bootstrap`);
5. `ĉ_msg ← ModSwitch(c_msg, 2N)`;
6. `c_in ← c_pre + ĉ_msg − [2N/4, 0] ∈ ℤ_{2N}^{n+1}`;
7. `c_acc,out ← BlindRotate(Bk, c_acc, c_in)`;
8. `c_out ← ModSwitch(c_acc,out, Q)`.

The sign accumulator encrypts `Δ_P·a_sgn` for the message modulus `2N`, with
`a_sgn[0] = 2N/4` and all other coefficients `6N/4` (`signPoly`). Then
`(X^y·a_sgn)[0] ≡ 2N/4 + (y − (y mod N)) (mod 2N)` (`signPoly_spec`): `2N/4` when `y < N` and
`6N/4` when `N ≤ y < 2N`, as [Klu22, §4] states.

* `phase_liftCt` : the phase of `c_pre` read modulo `2N` is `y₀ + kN` for some `k ∈ ℤ`, where
  `y₀ ∈ [0, N)` is the phase modulo `N`. The paper writes `k ∈ {0, 1}`, which holds for the
  value modulo `2N`.
* `phase_fIn` : steps 1–6 alone; the phase of `c_in` does not depend on the accumulator.
* `isNtru_fbootstrap` : [Klu22, Theorem 1] for `F-Bootstrap`, worst case. With `N = 2th`,
  a message `0 ≤ u_d < t` and noise bounds `E_in + E_msg < h`, the phase of `c_in` is
  `y = 2h·u_d + h + η` with `|η| ≤ E_in + E_msg` and `0 ≤ y < N`, and `c_out` encrypts
  `Δ_Q·(X^y·a_rot)` key-dependently. The two noises add, as the paper notes ("the variance
  of `c_in`'s noise is twice as high as for Bootstrap").
* `lutPoly`, `lutPoly_spec` : the rotation polynomial for an arbitrary `F : ℤ_t → ℤ_{t₂}`,
  `a_rot[0] = F(0)`, `a_rot[N − y] = −F(⌊t·y/N⌋)`; since `0 ≤ y < N` the negacyclic sign never
  appears ("the negacyclicity problem never occurs").
* `lutPoly_window` : `(X^y·a_rot)[0] ≡ F(m)` whenever `|y − (2h·m + h)| < h`.
* `dec_fbootstrap` : the constant coefficient of `c_out` decrypts to `F(m)` for every `F`.

We assume `2t ∣ N` (in the paper `N` and `t` are powers of two), so that `⌊N/2t⌉ = h` and
`Δ_N = N/t = 2h` exactly; the paper reads the table at `(N/t)·m_pre + e`. The reading uses
`⌊t y/N⌋`: the shift by `h = N/2t` centres the noise inside the window `[2h·m, 2h·(m+1))`.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q P N n : ℕ} [NeZero N]

/-! ### LWE helpers -/

/-- **Algorithm.** Read a ciphertext modulo `N` as one modulo `2N` (entries in `[0, N)`). -/
def liftCt (c : LWE.Ciphertext n N) : LWE.Ciphertext n (2 * N) :=
  ⟨fun j => ((c.a j).val : ZMod (2 * N)), ((c.b).val : ZMod (2 * N))⟩

/-- **Algorithm.** Sum of two LWE ciphertexts. -/
def ctAdd {q : ℕ} (c c' : LWE.Ciphertext n q) : LWE.Ciphertext n q := ⟨c.a + c'.a, c.b + c'.b⟩

/-- **Algorithm.** Add `x` to the body: `c + [x, 0]`. -/
def addB {q : ℕ} (c : LWE.Ciphertext n q) (x : ZMod q) : LWE.Ciphertext n q := ⟨c.a, c.b + x⟩

omit [NeZero N] in
lemma phase_ctAdd {q : ℕ} (s : LWE.Secret n q) (c c' : LWE.Ciphertext n q) :
    LWE.phase s (ctAdd c c') = LWE.phase s c + LWE.phase s c' := by
  simp only [LWE.phase, ctAdd, add_dotProduct]; ring

omit [NeZero N] in
lemma phase_addB {q : ℕ} (s : LWE.Secret n q) (c : LWE.Ciphertext n q) (x : ZMod q) :
    LWE.phase s (addB c x) = LWE.phase s c + x := by
  simp only [LWE.phase, addB]; ring

/-- The phase of `liftCt c` is `φ(c).val + kN` for some integer `k` (binary secret). -/
lemma phase_liftCt (σ : Fin n → Bool) (c : LWE.Ciphertext n N) :
    ∃ k : ℤ, LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod (2 * N))) (liftCt c)
      = (((LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod N)) c).val : ℤ) + k * N : ℤ) := by
  set X : ℤ := ((c.b).val : ℤ) - ∑ j, ((c.a j).val : ℤ) * bit (σ j)
  have h2 : LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod (2 * N))) (liftCt c) = (X : ZMod (2 * N)) := by
    simp only [LWE.phase, liftCt, dotProduct, X]; push_cast; rfl
  have h1 : LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod N)) c = (X : ZMod N) := by
    simp only [LWE.phase, dotProduct, X]; push_cast; simp
  have hd : (N : ℤ) ∣ X - ((LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod N)) c).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← h1]; simp
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [h2]; congr 1; linarith

/-- If `0 ≤ y < M`, the value of `y` in `ℤ_M` is `y`. -/
lemma val_intCast_of_lt {M : ℕ} [NeZero M] {y : ℤ} (h0 : 0 ≤ y) (h1 : y < M) :
    (((y : ZMod M)).val : ℤ) = y := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

/-! ### The sign polynomial -/

/-- **Definition** ([Klu22, §4], `a_sgn`). `a_sgn[0] = 2N/4`, all other coefficients
`6N/4`. -/
noncomputable def signPoly (N : ℕ) [NeZero N] : Rz N :=
  ofCoeffs fun i => if (i : ℕ) = 0 then ((N / 2 : ℕ) : ℤ) else ((3 * (N / 2) : ℕ) : ℤ)

lemma abs_coeff_signPoly_le (i : Fin N) : |coeff (signPoly N) i| ≤ ((3 * (N / 2) : ℕ) : ℤ) := by
  rw [signPoly, coeff_ofCoeffs]
  split_ifs <;> rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (by omega : N / 2 ≤ 3 * (N / 2))

/-- **Theorem** ([Klu22, §4]). For `y < 2N`, `(X^y·a_sgn)[0] ≡ 2N/4 + (y − y mod N)
(mod 2N)`: `2N/4` for `y < N` and `6N/4` for `N ≤ y`. -/
theorem signPoly_spec (hN : Even N) {y : ℕ} (hy : y < 2 * N) :
    ((coeff (mono N y * signPoly N) 0 : ℤ) : ZMod (2 * N))
      = (((N / 2 : ℕ) + ((y : ℤ) - (y % N : ℕ)) : ℤ) : ZMod (2 * N)) := by
  obtain ⟨h2, rfl⟩ := hN
  have hh : (h2 + h2) / 2 = h2 := by omega
  have hpos : 0 < h2 + h2 := Nat.pos_of_neZero _
  have small : ∀ r, r < h2 + h2 → coeff (mono (h2 + h2) r * signPoly (h2 + h2)) 0
      = if r = 0 then (h2 : ℤ) else -(3 * h2 : ℕ) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp [mono, signPoly, hh]
    · rw [coeff_zero_mono_mul _ h0 hr, signPoly, coeff_ofCoeffs]
      simp only [show h2 + h2 - r ≠ 0 by omega, ite_false, hh, show r ≠ 0 by omega]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hh]
  rcases lt_or_ge y (h2 + h2) with hyN | hyN
  · rw [small y hyN, Nat.mod_eq_of_lt hyN]
    split_ifs with h0
    · subst h0; simp
    · exact ⟨1, by push_cast; ring⟩
  · obtain ⟨r, rfl⟩ : ∃ r, y = h2 + h2 + r := ⟨y - (h2 + h2), by omega⟩
    have hr : r < h2 + h2 := by omega
    rw [mono_add, mono_N, neg_one_mul, neg_mul, map_neg, Pi.neg_apply, small r hr,
      Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    split_ifs with h0
    · subst h0; exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩

/-! ### The rotation polynomial for an arbitrary function -/

/-- **Definition** ([Klu22, §4], `a_rot` for `F-Bootstrap`). `a_rot[0] = F(0)`,
`a_rot[N − y] = −F(⌊y/2h⌋)` for `1 ≤ y < N`, where `N = 2th` so `⌊y/2h⌋ = ⌊t y/N⌋`. -/
noncomputable def lutPoly (N t h t₂ : ℕ) [NeZero N] (F : ZMod t → ZMod t₂) : Rz N :=
  ofCoeffs fun i => if (i : ℕ) = 0 then centered (F 0)
    else -centered (F (((N - i) / (2 * h) : ℕ) : ZMod t))

lemma abs_coeff_lutPoly_le {t h t₂ : ℕ} [NeZero t₂] (F : ZMod t → ZMod t₂) (i : Fin N) :
    |coeff (lutPoly N t h t₂ F) i| ≤ ((t₂ / 2 : ℕ) : ℤ) := by
  rw [lutPoly, coeff_ofCoeffs]
  split_ifs
  · rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _
  · rw [abs_neg, Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le _

/-- **Theorem** ([Klu22, §4]). For `y < N`, `(X^y·a_rot)[0] ≡ F(⌊y/2h⌋) (mod t₂)`. -/
theorem lutPoly_spec {t h t₂ : ℕ} (F : ZMod t → ZMod t₂) {y : ℕ} (hy : y < N) :
    ((coeff (mono N y * lutPoly N t h t₂ F) 0 : ℤ) : ZMod t₂)
      = F ((y / (2 * h) : ℕ) : ZMod t) := by
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · subst h0; simp [mono, lutPoly]
  · rw [coeff_zero_mono_mul _ h0 hy, lutPoly, coeff_ofCoeffs]
    simp only [show N - y ≠ 0 by omega, ite_false, neg_neg, centered_cast]
    rw [show N - (N - y) = y by omega]

/-- **Theorem** ([Klu22, §4], the window read by `a_rot`). If `0 ≤ m`, `0 ≤ y < N` and
`|y − (2h·m + h)| < h`, then `(X^y·a_rot)[0] ≡ F(m) (mod t₂)`. -/
theorem lutPoly_window {t h t₂ : ℕ} (F : ZMod t → ZMod t₂) {m y : ℤ} (hm : 0 ≤ m) (hy0 : 0 ≤ y)
    (hyN : y < N) (hη : |y - (2 * h * m + h)| < h) :
    ((coeff (mono N y.toNat * lutPoly N t h t₂ F) 0 : ℤ) : ZMod t₂) = F (m : ZMod t) := by
  rw [lutPoly_spec F (by omega)]
  have hη' := abs_lt.1 hη
  have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
  have hy' : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
  have lo : m.toNat * (2 * h) ≤ y.toNat := by
    have : ((m.toNat * (2 * h) : ℕ) : ℤ) ≤ ((y.toNat : ℕ) : ℤ) := by
      push_cast; rw [hm', hy']; linarith
    exact_mod_cast this
  have hi : y.toNat < (m.toNat + 1) * (2 * h) := by
    have : ((y.toNat : ℕ) : ℤ) < (((m.toNat + 1) * (2 * h) : ℕ) : ℤ) := by
      push_cast; rw [hm', hy']; linarith
    exact_mod_cast this
  rw [Nat.div_eq_of_lt_le lo hi, ← Int.cast_natCast, hm']

/-! ### The algorithm -/

/-- Steps 1–2: `c_pre = ModSwitch(KSwitch(Ksk, c, d), N) + [⌊N/2t⌋, 0]`. -/
noncomputable def fPre (Lk t : ℕ) {ℓk : ℕ} (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q)
    (c : Rq Q N) (d : Fin N) : LWE.Ciphertext n N :=
  addB (lweModSwitch Q N (kswitch Lk ksk c d)) ((N / (2 * t) : ℕ) : ZMod N)

/-- Steps 3–5: `ĉ_msg`, the sign of the phase of `c_pre` modulo `2N`. -/
noncomputable def fMsg (Lk Lb : ℕ) {ℓk ℓb : ℕ} (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q)
    (bk : Fin n → Fin ℓb → Rq P N) (csgn : Rq P N) (cpre : LWE.Ciphertext n N) :
    LWE.Ciphertext n (2 * N) :=
  lweModSwitch Q (2 * N) (kswitch Lk ksk (NTRUnu.modSwitch P Q (blindRotate Lb bk (liftCt cpre) csgn)) 0)

/-- Step 6: `c_in = c_pre + ĉ_msg − [2N/4, 0]`. -/
noncomputable def fIn (Lk Lb t : ℕ) {ℓk ℓb : ℕ} (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q)
    (bk : Fin n → Fin ℓb → Rq P N) (csgn : Rq P N) (c : Rq Q N) (d : Fin N) :
    LWE.Ciphertext n (2 * N) :=
  addB (ctAdd (liftCt (fPre Lk t ksk c d)) (fMsg (Q := Q) Lk Lb ksk bk csgn (fPre Lk t ksk c d)))
    (-((N / 2 : ℕ) : ZMod (2 * N)))

/-- **Algorithm** ([Klu22, Figure 2] `F-Bootstrap`). -/
noncomputable def fbootstrap (Lk Lb t : ℕ) {ℓk ℓb : ℕ}
    (ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q) (bk : Fin n → Fin ℓb → Rq P N)
    (acc csgn : Rq P N) (c : Rq Q N) (d : Fin N) : Rq Q N :=
  NTRUnu.modSwitch P Q (blindRotate Lb bk (fIn Lk Lb t ksk bk csgn c d) acc)

/-! ### Correctness -/

/-- **Theorem** ([Klu22, Theorem 1 proof, "Functional Bootstrap" and "The small modulus LWE
ciphertext"], steps 1–6 of `F-Bootstrap`, worst case). With `N = 2th`, `0 ≤ u_d < t` and
`E_in + E_msg < h`, the phase of `c_in` modulo `2N` is `y = 2h·u_d + h + η` with
`|η| ≤ E_in + E_msg` and `0 ≤ y < N`. The accumulator `c_acc` plays no role here. -/
theorem phase_fIn [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h : ℕ}
    [NeZero t] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG Esgn Bf Ein Esg Emsg : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h) :
    ∃ η : ℤ, |η| ≤ Ein + Emsg ∧ 0 ≤ 2 * h * coeff u d + h + η ∧ 2 * h * coeff u d + h + η < N ∧
      (LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod (2 * N))) (fIn Lk Lb t ksk bk csgn c d)).val
        = (2 * h * coeff u d + h + η).toNat := by
  have hN0 : 0 < N := Nat.pos_of_neZero N
  have ht0 : 0 < t := Nat.pos_of_neZero t
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hNt; omega
    · exact h0
  have : Fact (1 < 2 * N) := ⟨by omega⟩
  have hNz : (N : ℤ) = 2 * t * h := by exact_mod_cast hNt
  have hsc : scale N t = 2 * h := by
    unfold scale; rw [hNt, show 2 * t * h = t * (2 * h) by ring, Nat.mul_div_cancel_left _ ht0]
  have hdiv : N / (2 * t) = h := by
    rw [hNt, Nat.mul_div_cancel_left _ (by omega)]
  have hhalf : N / 2 = t * h := by
    rw [hNt, show 2 * t * h = 2 * (t * h) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hEven : Even N := ⟨t * h, by rw [hNt]; ring⟩
  have hsc1 : scale (2 * N) (2 * N) = 1 := Nat.div_self (by omega)
  -- steps 1–2
  have hu : |coeff u d| ≤ t := by rw [abs_of_nonneg hu0]; exact hut.le
  have h1 := hc.kswitch hLk hQk hk d
  have hμ : coeff (red Q (((scale Q t : ℤ) : Rz N) * u)) d
      = ((scale Q t * coeff u d : ℤ) : ZMod Q) := by
    rw [coeff_red, LTV.coeff_intCast_mul]
  rw [hμ] at h1
  obtain ⟨η₁, hη₁, hη₁b⟩ :=
    h1.modSwitch (p := N) (t := t) (σ := fun j => bit (σ j)) (by omega) hu hEin
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℤ, y = 2 * h * coeff u d + h + η₁ := ⟨_, rfl⟩
  have hph0 : LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod N)) (fPre Lk t ksk c d)
      = ((y₀ : ℤ) : ZMod N) := by
    rw [fPre, phase_addB, hη₁, hsc, hdiv, hy₀]; push_cast; ring
  -- step 3: the phase of `c_pre` read modulo `2N`
  obtain ⟨k, hk'⟩ := phase_liftCt σ (fPre Lk t ksk c d)
  obtain ⟨ph, hph⟩ : ∃ p : ZMod (2 * N),
      p = LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod (2 * N))) (liftCt (fPre Lk t ksk c d)) :=
    ⟨_, rfl⟩
  rw [← hph] at hk'
  -- steps 3–5: the sign ciphertext
  have h3 := hsgn.blindRotate hLb hPb hbk (liftCt (fPre Lk t ksk c d))
  rw [← hph, ← map_mul] at h3
  have hW : mono N ph.val * (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)
      = ((scale P (2 * N) : ℤ) : Rz N) * (mono N ph.val * signPoly N) := by ring
  rw [hW] at h3
  have h4 := h3.modSwitch_lift (t := 2 * N) hQP hf
    (fun i => abs_coeff_mono_mul_le _ abs_coeff_signPoly_le i) hEsg
  have h5 := h4.kswitch hLk hQk hk 0
  rw [coeff_red, LTV.coeff_intCast_mul] at h5
  obtain ⟨η₂, hη₂, hη₂b⟩ := h5.modSwitch (p := 2 * N) (t := 2 * N) (σ := fun j => bit (σ j)) hNQ
    (abs_coeff_mono_mul_le _ abs_coeff_signPoly_le 0) hEmsg
  rw [hsc1, Nat.cast_one, one_mul] at hη₂
  -- bounds
  have hη₂0 : 0 ≤ Emsg := le_trans (abs_nonneg _) hη₂b
  have hη₁h : |η₁| < h := by linarith
  have hud : 2 * (h : ℤ) * coeff u d ≤ 2 * h * (t - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hud0 : 0 ≤ 2 * (h : ℤ) * coeff u d := by positivity
  have hy₀0 : 0 ≤ y₀ := by
    have := (abs_lt.1 hη₁h).1
    linarith
  have hy₀N : y₀ < N := by
    have := (abs_lt.1 hη₁h).2
    rw [hNz]; linarith
  have hval0 : ((LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod N)) (fPre Lk t ksk c d)).val : ℤ)
      = y₀ := by
    rw [hph0]; exact val_intCast_of_lt hy₀0 hy₀N
  rw [hval0] at hk'
  -- `ph.val mod N = y₀`
  have hmod : ((ph.val % N : ℕ) : ℤ) = y₀ := by
    have hv : (ph.val : ℤ) = (y₀ + k * N) % (2 * N : ℕ) := by
      rw [hk', ZMod.val_intCast]
    push_cast
    rw [hv, Int.emod_emod_of_dvd _ ⟨2, by push_cast; ring⟩, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt hy₀0 hy₀N]
  -- step 6: the phase of `c_in`
  have hsgnw := signPoly_spec hEven (ZMod.val_lt ph)
  have hphv : (((ph.val : ℕ) : ℤ) : ZMod (2 * N)) = ph := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hin : LWE.phase (fun j => ((bit (σ j) : ℤ) : ZMod (2 * N))) (fIn Lk Lb t ksk bk csgn c d)
      = ((y₀ + η₂ : ℤ) : ZMod (2 * N)) := by
    rw [fIn, phase_addB, phase_ctAdd, ← hph, fMsg, hη₂, hsgnw, hmod]
    have e1 : (((N / 2 : ℕ) + ((ph.val : ℕ) - y₀) : ℤ) : ZMod (2 * N))
        = ((N / 2 : ℕ) : ZMod (2 * N)) + ph - (y₀ : ZMod (2 * N)) := by
      have hz : ((ph.val : ℕ) : ZMod (2 * N)) = ph := ZMod.natCast_zmod_val ph
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hz]; ring
    rw [e1, hk']
    have e2 : ((y₀ + k * N : ℤ) : ZMod (2 * N)) + (((N / 2 : ℕ) : ZMod (2 * N))
        + ((y₀ + k * N : ℤ) : ZMod (2 * N)) - (y₀ : ZMod (2 * N)) + (η₂ : ZMod (2 * N)))
        + -((N / 2 : ℕ) : ZMod (2 * N)) = ((y₀ + η₂ + (2 * N : ℕ) * k : ℤ) : ZMod (2 * N)) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [e2, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  -- steps 7–8
  have hy₁0 : 0 ≤ y₀ + η₂ := by
    have := (abs_le.1 hη₂b).1
    have := (abs_le.1 hη₁b).1
    linarith
  have hy₁N : y₀ + η₂ < N := by
    have := (abs_le.1 hη₂b).2
    have := (abs_le.1 hη₁b).2
    rw [hNz]; linarith
  have hval : ((y₀ + η₂ : ℤ) : ZMod (2 * N)).val = (y₀ + η₂).toNat := by
    have := val_intCast_of_lt (M := 2 * N) hy₁0 (by push_cast; linarith)
    omega
  have hyy : 2 * (h : ℤ) * coeff u d + h + (η₁ + η₂) = y₀ + η₂ := by rw [hy₀]; ring
  refine ⟨η₁ + η₂, ?_, ?_, ?_, ?_⟩
  · have := abs_add_le η₁ η₂; linarith
  · rw [hyy]; exact hy₁0
  · rw [hyy]; exact hy₁N
  · rw [hyy, hin, hval]

/-- **Theorem** ([Klu22, Theorem 1], `F-Bootstrap`, worst case). -/
theorem isNtru_fbootstrap [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
    [NeZero t] [NeZero t₂] (hNt : N = 2 * t * h) (hQP : Q ≤ P) (hNQ : 2 * N ≤ Q)
    {Lk ℓk Lb ℓb : ℕ} (hLk : 0 < Lk) (hQk : Q ≤ Lk ^ ℓk) (hLb : 0 < Lb) (hPb : P ≤ Lb ^ ℓb)
    {f u a : Rz N} {σ : Fin n → Bool} {c : Rq Q N} {acc csgn : Rq P N}
    {ksk : Fin N → Fin ℓk → LWE.Ciphertext n Q} {bk : Fin n → Fin ℓb → Rq P N}
    {d : Fin N} {E EK EG Eacc Esgn A Bf Ein Esg Emsg Eout : ℤ}
    (hc : IsNtru f c (red Q (((scale Q t : ℤ) : Rz N) * u)) E)
    (hu0 : 0 ≤ coeff u d) (hut : coeff u d < t)
    (hk : IsKsk Lk (fun j => ((bit (σ j) : ℤ) : ZMod Q)) f ksk EK)
    (hbk : ∀ i, IsGadget Lb f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    (hsgn : IsNtru f csgn (red P (((scale P (2 * N) : ℤ) : Rz N) * signPoly N)) Esgn)
    (hacc : IsNtru f acc (red P (((scale P t₂ : ℤ) : Rz N) * a)) Eacc)
    (ha : ∀ i, |coeff a i| ≤ A) (hf : ∀ i, |coeff f i| ≤ Bf)
    (hEin : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (N : ℕ) * (E + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * t ≤ 2 * Q * Ein)
    (hEsg : (P : ℤ) * (N * Bf) + 2 * Q * (Esgn + n * (ℓb * (N * (Lb - 1) * EG)))
      + 2 * P * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * P * Esg)
    (hEmsg : (Q : ℤ) * (1 + ∑ j, |bit (σ j)|) + 2 * (2 * N : ℕ) * (Esg + N * ℓk * (Lk - 1) * EK)
      + 2 * Q * ((3 * (N / 2) : ℕ) : ℤ) ≤ 2 * Q * Emsg)
    (hh : Ein + Emsg < h)
    (hEout : (P : ℤ) * (N * Bf) + 2 * Q * (Eacc + n * (ℓb * (N * (Lb - 1) * EG))) + 2 * P * A
      ≤ 2 * P * Eout) :
    ∃ η : ℤ, |η| ≤ Ein + Emsg ∧ 0 ≤ 2 * h * coeff u d + h + η ∧ 2 * h * coeff u d + h + η < N ∧
      IsNtru f (fbootstrap Lk Lb t ksk bk acc csgn c d)
        (red Q (((scale Q t₂ : ℤ) : Rz N) * (mono N (2 * h * coeff u d + h + η).toNat * a)))
        Eout := by
  obtain ⟨η, hηb, hy0, hyN, hval⟩ := phase_fIn hNt hQP hNQ hLk hQk hLb hPb hc hu0 hut hk hbk
    hsgn hf hEin hEsg hEmsg hh
  refine ⟨η, hηb, hy0, hyN, ?_⟩
  have h7 := hacc.blindRotate hLb hPb hbk (fIn Lk Lb t ksk bk csgn c d)
  rw [hval, ← map_mul] at h7
  have hW' : mono N (2 * h * coeff u d + h + η).toNat * (((scale P t₂ : ℤ) : Rz N) * a)
      = ((scale P t₂ : ℤ) : Rz N) * (mono N (2 * h * coeff u d + h + η).toNat * a) := by ring
  rw [hW'] at h7
  exact h7.modSwitch_lift (t := t₂) hQP hf (fun i => abs_coeff_mono_mul_le _ ha i) hEout

/-- **Theorem** ([Klu22, Theorem 1], `F-Bootstrap` computes any `F`). With `a_rot = lutPoly`,
the constant coefficient of `F-Bootstrap(c, …)` decrypts to `F(m)`, `m = u_d ∈ [0, t)`. -/
theorem dec_fbootstrap [NeZero Q] [Fact (1 < Q)] [NeZero P] [Fact (1 < P)] {t h t₂ : ℕ}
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
      + 2 * P * ((t₂ / 2 : ℕ) : ℤ) ≤ 2 * P * Eout)
    (hdec : 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ)) < Q) :
    dec t₂ f (fbootstrap Lk Lb t ksk bk acc csgn c d) 0 = F ((coeff u d : ℤ) : ZMod t) := by
  obtain ⟨η, hηb, hy0, hyN, e, he, hb⟩ := isNtru_fbootstrap hNt hQP hNQ hLk hQk hLb hPb hc hu0
    hut hk hbk hsgn hacc (abs_coeff_lutPoly_le F) hf hEin hEsg hEmsg hh hEout
  generalize hy : 2 * (h : ℤ) * coeff u d + h + η = y at hy0 hyN he
  have hw : |coeff (mono N y.toNat * lutPoly N t h t₂ F) 0| ≤ ((t₂ / 2 : ℕ) : ℤ) :=
    abs_coeff_mono_mul_le _ (abs_coeff_lutPoly_le F) 0
  have hrot : ((coeff (mono N y.toNat * lutPoly N t h t₂ F) 0 : ℤ) : ZMod t₂)
      = F ((coeff u d : ℤ) : ZMod t) := by
    refine lutPoly_window F hu0 hy0 (by exact_mod_cast hyN) ?_
    rw [← hy, show 2 * (h : ℤ) * coeff u d + h + η - (2 * h * coeff u d + h) = η by ring]
    exact lt_of_le_of_lt hηb hh
  unfold dec YASHE.dec
  rw [he, map_add, Pi.add_apply, coeff_red, coeff_red, LTV.coeff_intCast_mul, ← Int.cast_add]
  apply decodeMSB_correct _ (coeff (mono N y.toNat * lutPoly N t h t₂ F) 0) hrot
  have hr : (0 : ℤ) ≤ scaleRem Q t₂ := by positivity
  set w : Rz N := mono N y.toNat * lutPoly N t h t₂ F
  calc 2 * |(t₂ : ℤ) * coeff e 0 - scaleRem Q t₂ * coeff w 0|
      ≤ 2 * ((t₂ : ℤ) * Eout + scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ)) := by
        have := abs_sub ((t₂ : ℤ) * coeff e 0) (scaleRem Q t₂ * coeff w 0)
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hr] at this
        have h1 : (t₂ : ℤ) * |coeff e 0| ≤ t₂ * Eout :=
          mul_le_mul_of_nonneg_left (hb 0) (by positivity)
        have h2 : (scaleRem Q t₂ : ℤ) * |coeff w 0| ≤ scaleRem Q t₂ * ((t₂ / 2 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left hw hr
        linarith
    _ < Q := hdec

end FheSchemes.NTRU.NTRUnu
