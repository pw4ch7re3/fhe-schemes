/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.YASHE.Defs

/-!
# Correctness and noise growth of YASHE ([LN14, §3.3])

* `dec_eq` : decryption is correct when `2(t·V + r_t(q)·⌊t/2⌋) < q`, the condition of
  [FV12, Lemma 1] (`Lattice/Encoding`); [LN14, §3.3] quotes `‖v‖_∞ < (Δ - r_t(q))/2` from
  [BLLN13, Lemma 1].
* `isCt_enc` : a fresh ciphertext has noise `v = f e + t g s - r_t(q)·f'[m]_t`, so
  `‖v‖_∞ ≤ N(tB_key + 1)B_err + N t B_key B_err + r_t(q)·N B_key ⌊t/2⌋`. [LN14, §3.3] states
  `V = δ t B_key (2B_err + r_t(q)/2)` ([BLLN13, Lemma 2]); our bound has the extra
  `N·B_err` coming from the constant `1` in `f = t f' + 1`.
* `IsCt.add` : `‖v_add‖_∞ ≤ ‖v₁‖_∞ + ‖v₂‖_∞ + r_t(q)` ([LN14, §3.3]); the extra term is
  `-r_t(q)·k` for the carry `[m₁]_t + [m₂]_t = [m₁ + m₂]_t + t k`, `‖k‖_∞ ≤ 1`.
* `IsCt.keySwitch` : if `f² c̃ = Δ[m]_t + v`, then `f·KeySwitch(c̃, γ) = Δ[m]_t + v
  + Σ_j D_j (f e_j + t g s_j)` with `D_j` the digits of `c̃` (the key-switching term of
  [BLLN13, Lemma 4]; with balanced digits the factor `w - 1` below becomes `w/2`).
-/

namespace FheSchemes.NTRU.YASHE

open NegacyclicRing NTRU RLWE

variable {q N t : ℕ} [NeZero N]

/-- **Definition.** The centered lift `[m]_t ∈ R` of `m ∈ R_t`. -/
noncomputable def liftMsg (t : ℕ) (m : Fin N → ZMod t) : Rz N := ofCoeffs fun i => centered (m i)

omit [NeZero N] in
lemma intCast_mul_ofCoeffs (k : ℤ) (v : Fin N → ℤ) :
    (k : Rz N) * ofCoeffs v = ofCoeffs fun i => k * v i := by
  rw [← eq_intCast (AdjoinRoot.of (negacyclicPoly ℤ N)) k, ← ofCoeffs_smul]; rfl

lemma coeff_intCast_mul (k : ℤ) (x : Rz N) (i : Fin N) :
    coeff ((k : Rz N) * x) i = k * coeff x i := by
  rw [← zsmul_eq_mul, coeff_zsmul]

lemma coeff_natCast_mul (k : ℕ) (x : Rz N) (i : Fin N) :
    coeff ((k : Rz N) * x) i = k * coeff x i := by
  rw [← Int.cast_natCast, coeff_intCast_mul]

omit [NeZero N] in
/-- `Δ[m]_t = [Δ·[m]_t]_q`. -/
lemma encodeMSBPoly_eq_red (m : Fin N → ZMod t) :
    encodeMSBPoly (q := q) t m = red q (((scale q t : ℤ) : Rz N) * liftMsg t m) := by
  rw [liftMsg, intCast_mul_ofCoeffs, red_ofCoeffs, encodeMSBPoly]
  rfl

omit [NeZero N] in
lemma red_qCast (x : Rz N) : red q (((q : ℤ) : Rz N) * x) = 0 := by
  rw [map_mul, map_intCast, Int.cast_natCast,
    ← map_natCast (AdjoinRoot.of (negacyclicPoly (ZMod q) N)) q, ZMod.natCast_self, map_zero,
    zero_mul]

omit [NeZero N] in
lemma qCast_eq : ((q : ℤ) : Rz N) = ((t : ℤ) : Rz N) * ((scale q t : ℤ) : Rz N)
    + ((scaleRem q t : ℤ) : Rz N) := by
  rw [← Int.cast_mul, ← Int.cast_add]
  congr 1
  exact_mod_cast (scale_mul_add_scaleRem q t).symm

lemma abs_coeff_liftMsg_le [NeZero t] (m : Fin N → ZMod t) (i : Fin N) :
    |coeff (liftMsg t m) i| ≤ ((t / 2 : ℕ) : ℤ) := by
  rw [liftMsg, coeff_ofCoeffs, Int.abs_eq_natAbs]
  exact_mod_cast natAbs_centered_le (m i)

omit [NeZero N] in
lemma red_secretKey_mul_publicKey {f' g : Rz N} (hf : IsUnit (red q (secretKey t f'))) :
    red q (secretKey t f') * publicKey q t f' g = red q ((t : Rz N) * g) := by
  rw [publicKey, mul_comm, mul_assoc, Ring.inverse_mul_cancel _ hf, mul_one]

lemma abs_coeff_secretKey_le {f' : Rz N} {B : ℤ} (hf : ∀ i, |coeff f' i| ≤ B) (i : Fin N) :
    |coeff (secretKey t f') i| ≤ t * B + 1 := by
  rw [secretKey, map_add, Pi.add_apply, coeff_natCast_mul, ← Int.cast_one, coeff_intCast]
  have h0 : (0 : ℤ) ≤ t := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).2 h0
  have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hf i)) h0
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

/-- **Theorem** (decryption, [LN14, §3.3], [BLLN13, Lemma 1] in the form of
[FV12, Lemma 1]). -/
theorem dec_eq [NeZero q] [NeZero t] [Fact (1 < q)] {f : Rz N} {c : Rq q N}
    {m : Fin N → ZMod t} {V : ℤ} (h : IsCt t f c m V)
    (hV : 2 * ((t : ℤ) * V + scaleRem q t * (t / 2 : ℕ)) < q) : dec t f c = m := by
  obtain ⟨v, hc, hb⟩ := h
  funext i
  unfold dec
  rw [hc, map_add, Pi.add_apply, encodeMSBPoly, coeff_ofCoeffs, coeff_red]
  have : encodeMSB q t (m i) + ((coeff v i : ℤ) : ZMod q)
      = ((scale q t * centered (m i) + coeff v i : ℤ) : ZMod q) := by
    simp [encodeMSB]
  rw [this]
  apply decodeMSB_correct_of_bound
  have : (t : ℤ) * |coeff v i| ≤ t * V := by gcongr; exact hb i
  linarith

/-- **Theorem** (fresh ciphertexts, [LN14, §3.3], [BLLN13, Lemma 2]). The noise of
`Encrypt(h, m)` is `f e + t g s - r_t(q)·f'[m]_t`. -/
theorem isCt_enc [NeZero q] [NeZero t] [Fact (1 < q)] {f' g s e : Rz N} {m : Fin N → ZMod t}
    {Bk Be : ℤ} (hf : IsUnit (red q (secretKey t f'))) (hf' : ∀ i, |coeff f' i| ≤ Bk)
    (hg : ∀ i, |coeff g i| ≤ Bk) (hs : ∀ i, |coeff s i| ≤ Be) (he : ∀ i, |coeff e i| ≤ Be) :
    IsCt t (secretKey t f') (enc t (publicKey q t f' g) m s e) m
      (N * (t * Bk + 1) * Be + N * (t * Bk) * Be
        + scaleRem q t * (N * Bk * ((t / 2 : ℕ) : ℤ))) := by
  set f := secretKey t f'
  set M := liftMsg t m
  set r : ℤ := (scaleRem q t : ℤ)
  set v := f * e + (t : Rz N) * g * s - (r : Rz N) * (f' * M)
  have key : f * (((scale q t : ℤ) : Rz N) * M) + f * e + (t : Rz N) * g * s
      = (((scale q t : ℤ) : Rz N) * M + v) + ((q : ℤ) : Rz N) * (f' * M) := by
    rw [qCast_eq (q := q) (t := t)]; simp only [v, f, secretKey, r]; push_cast; ring
  refine ⟨v, ?_, ?_⟩
  · have hlhs : red q f * enc t (publicKey q t f' g) m s e
        = red q (f * (((scale q t : ℤ) : Rz N) * M) + f * e + (t : Rz N) * g * s) := by
      rw [enc, encodeMSBPoly_eq_red, mul_add, mul_add, ← mul_assoc,
        red_secretKey_mul_publicKey hf]
      simp only [map_add, map_mul]
      rfl
    rw [hlhs, key, map_add, red_qCast, add_zero, map_add, encodeMSBPoly_eq_red]
  · intro i
    have t1 := abs_coeff_mul_le (abs_coeff_secretKey_le (t := t) hf') he i
    have hg' : ∀ j, |coeff ((t : Rz N) * g) j| ≤ t * Bk := fun j => by
      rw [coeff_natCast_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ t)]
      exact mul_le_mul_of_nonneg_left (hg j) (by positivity)
    have t2 := abs_coeff_mul_le hg' hs i
    have t3 := abs_coeff_mul_le hf' (abs_coeff_liftMsg_le m) i
    have hr : (0 : ℤ) ≤ r := by positivity
    have t3' : |coeff ((r : Rz N) * (f' * M)) i| ≤ r * (N * Bk * ((t / 2 : ℕ) : ℤ)) := by
      rw [coeff_intCast_mul, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left t3 hr
    simp only [v, map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    calc _ ≤ |coeff (f * e) i + coeff ((t : Rz N) * g * s) i|
            + |coeff ((r : Rz N) * (f' * M)) i| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (coeff (f * e) i) (coeff ((t : Rz N) * g * s) i)]

/-- **Definition.** The carry `k` with `[m₁]_t + [m₂]_t = [m₁ + m₂]_t + t·k`. -/
noncomputable def carry (t : ℕ) (m m' : Fin N → ZMod t) : Rz N :=
  ofCoeffs fun i => (centered (m i) + centered (m' i) - centered (m i + m' i)) / t

omit [NeZero N] in
lemma liftMsg_add (m m' : Fin N → ZMod t) :
    liftMsg t m + liftMsg t m' = liftMsg t (m + m') + (t : Rz N) * carry t m m' := by
  rw [liftMsg, liftMsg, liftMsg, carry, ← Int.cast_natCast, intCast_mul_ofCoeffs,
    ← ofCoeffs_add, ← ofCoeffs_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  have hdvd : (t : ℤ) ∣ centered (m i) + centered (m' i) - centered (m i + m' i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  rw [Int.mul_ediv_cancel' hdvd]; ring

lemma abs_coeff_carry_le [NeZero t] (m m' : Fin N → ZMod t) (i : Fin N) :
    |coeff (carry t m m') i| ≤ 1 := by
  rw [carry, coeff_ofCoeffs]
  set d := centered (m i) + centered (m' i) - centered (m i + m' i)
  have hdvd : (t : ℤ) ∣ d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [d]; simp
  obtain ⟨k, hk⟩ := hdvd
  have ht : (0 : ℤ) < t := by have := NeZero.ne t; positivity
  rw [hk, Int.mul_ediv_cancel_left _ ht.ne']
  have h1 : |centered (m i)| ≤ ((t / 2 : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le (m i)
  have h2 : |centered (m' i)| ≤ ((t / 2 : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le (m' i)
  have h3 : |centered (m i + m' i)| ≤ ((t / 2 : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_centered_le (m i + m' i)
  have h4 : 2 * ((t / 2 : ℕ) : ℤ) ≤ t := by exact_mod_cast Nat.mul_div_le t 2
  have hd : |d| ≤ 3 * ((t / 2 : ℕ) : ℤ) := by
    simp only [d]
    calc _ ≤ |centered (m i) + centered (m' i)| + |centered (m i + m' i)| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (centered (m i)) (centered (m' i))]
  rw [hk, abs_mul, abs_of_pos ht] at hd
  by_contra hk1
  push Not at hk1
  nlinarith

/-- **Theorem** (homomorphic addition, [LN14, §3.3]). `‖v_add‖_∞ ≤ ‖v₁‖_∞ + ‖v₂‖_∞ + r_t(q)`. -/
theorem IsCt.add [NeZero t] {f : Rz N} {c c' : Rq q N} {m m' : Fin N → ZMod t} {V V' : ℤ}
    (h : IsCt t f c m V) (h' : IsCt t f c' m' V') :
    IsCt t f (YASHE.add c c') (m + m') (V + V' + scaleRem q t) := by
  obtain ⟨v, hv, hb⟩ := h
  obtain ⟨v', hv', hb'⟩ := h'
  set K := carry t m m'
  set r : ℤ := (scaleRem q t : ℤ)
  set Δ : Rz N := ((scale q t : ℤ) : Rz N)
  have key : (Δ * liftMsg t m + v) + (Δ * liftMsg t m' + v')
      = (Δ * liftMsg t (m + m') + (v + v' - (r : Rz N) * K)) + ((q : ℤ) : Rz N) * K := by
    have hl := liftMsg_add (t := t) m m'
    have hq := qCast_eq (q := q) (t := t) (N := N)
    calc _ = Δ * (liftMsg t m + liftMsg t m') + v + v' := by ring
      _ = _ := by rw [hl, hq]; simp only [Δ, r, K]; push_cast; ring
  refine ⟨v + v' - (r : Rz N) * K, ?_, ?_⟩
  · show red q f * (c + c') = _
    rw [mul_add, hv, hv', encodeMSBPoly_eq_red, encodeMSBPoly_eq_red, encodeMSBPoly_eq_red]
    calc _ = red q ((Δ * liftMsg t m + v) + (Δ * liftMsg t m' + v')) := by
          simp only [Δ, map_add]
      _ = red q (Δ * liftMsg t (m + m') + (v + v' - (r : Rz N) * K)) := by
          rw [key, map_add, red_qCast, add_zero]
      _ = _ := by rw [map_add]
  · intro i
    have hr : (0 : ℤ) ≤ r := by positivity
    have hK : |coeff ((r : Rz N) * K) i| ≤ r := by
      rw [coeff_intCast_mul, abs_mul, abs_of_nonneg hr]
      simpa using mul_le_mul_of_nonneg_left (abs_coeff_carry_le m m' i) hr
    rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    calc _ ≤ |coeff v i + coeff v' i| + |coeff ((r : Rz N) * K) i| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (coeff v i) (coeff v' i), hb i, hb' i]

/-- **Theorem** (key switching, [LN14, §2.4] `KeySwitch`, the key-switching term of
[BLLN13, Lemma 4]). If `c̃` decrypts under `f²` with noise `v`, then `⟨WordDecomp(c̃), γ⟩`
decrypts under `f` with noise `v + Σ_j D_j (f e_j + t g s_j)`, of size at most
`V + ℓ N (w - 1)(N(tB_key + 1)B_err + N t B_key B_err)`. -/
theorem IsCt.keySwitch [NeZero q] [Fact (1 < q)] {w ℓ : ℕ} {f' g : Rz N} {e s : Fin ℓ → Rz N}
    {c : Rq q N} {m : Fin N → ZMod t} {V Bk Be : ℤ} (hw : 0 < w) (hℓ : q ≤ w ^ ℓ)
    (hf : IsUnit (red q (secretKey t f'))) (hf' : ∀ i, |coeff f' i| ≤ Bk)
    (hg : ∀ i, |coeff g i| ≤ Bk) (he : ∀ j i, |coeff (e j) i| ≤ Be)
    (hs : ∀ j i, |coeff (s j) i| ≤ Be)
    (h : IsCt t (secretKey t f' * secretKey t f') c m V) :
    IsCt t (secretKey t f')
      (YASHE.keySwitch (w := w) (evalKey w ℓ (publicKey q t f' g) (secretKey t f') e s) c) m
      (V + ℓ * (N * ((w : ℤ) - 1) * (N * (t * Bk + 1) * Be + N * (t * Bk) * Be))) := by
  obtain ⟨v, hv, hb⟩ := h
  set f := secretKey t f'
  set Y : Fin ℓ → Rz N := fun j => f * e j + (t : Rz N) * g * s j
  have hek : ∀ j, red q f * evalKey w ℓ (publicKey q t f' g) f e s j
      = Decomp.powers w ℓ (red q (f * f)) j + red q (Y j) := by
    intro j
    have hfh := red_secretKey_mul_publicKey (g := g) hf
    simp only [evalKey, Decomp.powers, Y]
    calc red q f * ((w : Rq q N) ^ (j : ℕ) * red q f + red q (e j) + publicKey q t f' g * red q (s j))
        = (w : Rq q N) ^ (j : ℕ) * (red q f * red q f) + red q f * red q (e j)
            + (red q f * publicKey q t f' g) * red q (s j) := by ring
      _ = _ := by rw [hfh]; simp only [map_mul, map_add, map_natCast]; ring
  refine ⟨v + ∑ j, Decomp.digitsZ w ℓ c j * Y j, ?_, ?_⟩
  · show red q f * ∑ j, Decomp.digits w ℓ c j * _ = _
    rw [Finset.mul_sum]
    have : ∀ j ∈ Finset.univ, red q f * (Decomp.digits w ℓ c j
          * evalKey w ℓ (publicKey q t f' g) f e s j)
        = Decomp.digits w ℓ c j * Decomp.powers w ℓ (red q (f * f)) j
          + red q (Decomp.digitsZ w ℓ c j * Y j) := by
      intro j _
      rw [mul_left_comm, hek, mul_add, map_mul (red q) (Decomp.digitsZ w ℓ c j),
        Decomp.red_digitsZ]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Decomp.sum_digits_mul_powers hℓ,
      mul_comm, hv, ← map_sum, map_add]
    ring
  · intro i
    have hY : ∀ j k, |coeff (Y j) k| ≤ N * (t * Bk + 1) * Be + N * (t * Bk) * Be := by
      intro j k
      have t1 := abs_coeff_mul_le (abs_coeff_secretKey_le (t := t) hf') (he j) k
      have hg' : ∀ l, |coeff ((t : Rz N) * g) l| ≤ t * Bk := fun l => by
        rw [coeff_natCast_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ t)]
        exact mul_le_mul_of_nonneg_left (hg l) (by positivity)
      have t2 := abs_coeff_mul_le hg' (hs j) k
      simp only [Y, map_add, Pi.add_apply]
      exact le_trans (abs_add_le _ _) (by linarith)
    have hterm : ∀ j, |coeff (Decomp.digitsZ w ℓ c j * Y j) i|
        ≤ N * ((w : ℤ) - 1) * (N * (t * Bk + 1) * Be + N * (t * Bk) * Be) :=
      fun j => abs_coeff_mul_le (Decomp.abs_coeff_digitsZ_le hw ℓ c j) (hY j) i
    have hS : |∑ j, coeff (Decomp.digitsZ w ℓ c j * Y j) i|
        ≤ ∑ _j : Fin ℓ, N * ((w : ℤ) - 1) * (N * (t * Bk + 1) * Be + N * (t * Bk) * Be) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hterm j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS
    rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply]
    linarith [abs_add_le (coeff v i) (∑ j, coeff (Decomp.digitsZ w ℓ c j * Y j) i), hb i]

end FheSchemes.NTRU.YASHE
