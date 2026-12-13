/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.AmortNTRU.MPMul
import FheSchemes.Schemes.NTRU.AmortNTRU.Sparse
import FheSchemes.Schemes.NTRU.NTRUnu.Pack
import FheSchemes.Schemes.NTRU.NTRUnu.TestPoly

/-!
# Lin–Wu amortized NTRU bootstrapping ([LW26, Algorithm 2]), corrected

[LW26, Algorithm 2] refreshes an `n`-coefficient NTRU ciphertext `ct ∈ R_q` with `n`
accumulators in `R̂_Q`:

1. `ā = ⌊2N·ct/q⌉ ∈ ℤ_{2N}^n` (`NTRUnu.modSwitch q (2N)`);
2. `ACC_k ← Δ·tv` with `tv = X^{N/2} Σ_{i<N} X^i`, `Δ = ⌊Q/8⌉`;
3–8. for each nonzero key coefficient `f_{j_t}`: sign selection `ACC_k ← select(ACC_k X^{ā_k},
   ACC_k X^{−ā_k})` by `bsk^sign_t`, then `MPMul` by `X^{d[t]}`;
9. `ACC_k ← ACC_k + Δ Σ_i X^i`;
11–12. `ModSwitch` `Q → q` and external key switching (`NTRUnu.packNtru`).

## The correction

The accumulators of [LW26, Algorithm 1–2] are `ACC.EncS` ciphertexts `h f_Q⁻¹ + Δu`, but the
automorphism key switching of line 3 of Algorithm 1 is only correct on the base-scheme form
`(g + Δu) f_Q⁻¹` ([LW26, Appendix D] assumes `c̃ s̃ = g̃ + Δũ`); on `EncS` it yields
`σ(f_Q)·σ(u)` in place of `f_Q·σ(u)` (`Counterexamples.encS_autKS_counterexample`). And even on
the right form, the automorphism maps `tv·X^u` to `σ(tv)·X^{−u}`, while the list rotation needs
`tv·X^{−u}`; `σ(tv) ≠ tv` (`Counterexamples.autNeg_testVec_ne`). We therefore

* keep every accumulator in the base form `f_Q·ACC_k = Δ X^{u_k} + e` (line 2 starts from a
  public encryption `acc₀` of `Δ = Δ·X^0`, e.g. `NTRUnu.buildAcc` from a gadget encryption of
  `f_Q⁻¹` as in [Klu22, §4.2]);
* apply the test vector after the loop: line 9 becomes `ACC_k ← tv·ACC_k + (Σ_i X^i)·acc₀`.

The rest is [LW26, Algorithm 2] as written.

## Results

* `isNtru_signStep` : lines 4–7.
* `isNtru_bootLoop` : lines 3–8; `ACC_k` encrypts `Δ X^{y_k}` with `y = ā·f mod 2N`
  (`AmortNTRU.Sparse`), noise `E₀ + h(E_sign + ℓ_pos E_rot + E_aut)` ([LW26, §5.4]
  `E_ACC0 + h(E_MPMul + E_sign)`).
* `coeff_testVec_mul_mono` : the constant coefficient of `tv·X^y` is `+1` iff
  `N/2 < y ≤ 3N/2`.
* `dec_amortBoot` : end to end. If `ct` is the output of `NTRU.Nand` ([LW26, Lemma 2] proof:
  `f·ct = (q/8)(5 − 2(a+b)) + e`), the refreshed ciphertext decrypts (at `t = 8`) to
  `2·NAND(a, b)`, i.e. it encrypts `NAND(a, b)` at scale `2⌊q/8⌋ ≈ q/4` as a fresh
  base-scheme ciphertext.
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu RLWE

variable {Q N n : ℕ} [NeZero N] [NeZero n]

lemma IsNtru.noise_nonneg {f : Rz N} {c W : Rq Q N} {E : ℤ} (h : IsNtru f c W E) : 0 ≤ E := by
  obtain ⟨e, -, hb⟩ := h
  exact le_trans (abs_nonneg _) (hb ⟨0, NeZero.pos N⟩)

lemma IsGadget.gnoise_nonneg {L ℓ : ℕ} (hL : 0 < L) {f : Rz N} {C : Fin ℓ → Rq Q N} {V : Rq Q N}
    {E : ℤ} (h : IsGadget L f C V E) : 0 ≤ (ℓ : ℤ) * (N * (L - 1) * E) := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · simp [hℓ]
  have hE := IsNtru.noise_nonneg (h ⟨0, hℓ⟩)
  have : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have : (0 : ℤ) ≤ L - 1 := by linarith
  positivity

/-! ### Lines 4–7: sign selection -/

/-- **Algorithm** ([LW26, Algorithm 2, lines 4–7]). `p = ACC_k X^{ā_k}`, `z = ACC_k X^{−ā_k}`,
`ACC_k ← (z − p) ⊡ bsk^sign + p`. -/
noncomputable def signStep (L : ℕ) {ℓ : ℕ} (C : Fin ℓ → Rq Q N) (ā : Fin n → ZMod (2 * N))
    (acc : Fin n → Rq Q N) : Fin n → Rq Q N :=
  fun k => select L C (red Q (mono N (ā k).val) * acc k) (red Q (mono N (-ā k).val) * acc k)

omit [NeZero n] in
/-- **Theorem** ([LW26, Algorithm 2, lines 4–7] and [LW26, Eq. (4)]). With
`bsk^sign = ACC.EncV(s)`, `s = 1` iff `f_j = −1`, the exponent becomes `u_k + f_j ā_k`. -/
theorem isNtru_signStep [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz N}
    {C : Fin ℓ → Rq Q N} {b : Bool} {EC : ℤ}
    (hC : IsGadget L f C (red Q f * red Q (bit b)) EC) (ā : Fin n → ZMod (2 * N))
    {acc : Fin n → Rq Q N} {Δ : ℤ} {u : Fin n → ZMod (2 * N)} {E : ℤ}
    (hacc : ∀ k, IsNtru f (acc k) (accMsg Q Δ (u k)) E) (k : Fin n) :
    IsNtru f (signStep L C ā acc k)
      (accMsg Q Δ (u k + ((signVal b : ℤ) : ZMod (2 * N)) * ā k)) (E + ℓ * (N * (L - 1) * EC)) := by
  have hp := (hacc k).mul_mono (ā k).val
  have hz := (hacc k).mul_mono (-ā k).val
  rw [red_mono_mul_accMsg] at hp hz
  have := isNtru_select hL hQ hC hp hz
  cases b
  · simpa [signVal, signStep] using this
  · simpa [signVal, signStep, sub_eq_add_neg] using this

/-! ### Lines 3–8: the main loop -/

/-- **Algorithm** ([LW26, Algorithm 2, lines 3–8]), the first `j` iterations, from the initial
accumulator `acc₀` (line 2, corrected). Keys are indexed by `j < h`. -/
noncomputable def bootLoop (L : ℕ) {ℓ ℓp : ℕ} (LK : ℕ) {ℓK : ℕ} (K : Fin ℓK → Rq Q N)
    (bsign : ℕ → Fin ℓ → Rq Q N) (brot : ℕ → Fin ℓp → Fin ℓ → Rq Q N)
    (ā : Fin n → ZMod (2 * N)) (acc₀ : Rq Q N) : ℕ → Fin n → Rq Q N
  | 0 => fun _ => acc₀
  | j + 1 => mpmul L LK K (brot j) (signStep L (bsign j) ā (bootLoop L LK K bsign brot ā acc₀ j))

/-- **Theorem** ([LW26, Algorithm 2, lines 3–8], worst case; [LW26, §5.4]). After `j ≤ h`
iterations `ACC_k` encrypts `Δ X^{U_j[k]}` (`expVec`), with noise at most
`E₀ + j(E_sign + ℓ_pos E_rot + E_aut)`. -/
theorem isNtru_bootLoop [Fact (1 < Q)] {L ℓ ℓp LK ℓK : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ)
    (hLK : 0 < LK) (hQK : Q ≤ LK ^ ℓK) {f : Rz N} {K : Fin ℓK → Rq Q N} {EK : ℤ}
    (hK : IsGadget LK f K (red Q (autNeg f)) EK) {h : ℕ} {d : ℕ → ℕ} {sg : ℕ → Bool}
    (hd : ∀ j < h, d j < n ∧ d j < 2 ^ ℓp)
    {bsign : ℕ → Fin ℓ → Rq Q N} {ES : ℤ}
    (hS : ∀ j < h, IsGadget L f (bsign j) (red Q f * red Q (bit (sg j))) ES)
    {brot : ℕ → Fin ℓp → Fin ℓ → Rq Q N} {EB : ℤ}
    (hB : ∀ j < h, ∀ i, IsGadget L f (brot j i) (red Q f * red Q (bit (vbit (d j) i))) EB)
    (ā : Fin n → ZMod (2 * N)) {acc₀ : Rq Q N} {Δ E₀ : ℤ} (h₀ : IsNtru f acc₀ (accMsg Q Δ 0) E₀) :
    ∀ j ≤ h, ∀ k, IsNtru f (bootLoop L LK K bsign brot ā acc₀ j k)
      (accMsg Q Δ (expVec ā d (fun s => ((signVal (sg s) : ℤ) : ZMod (2 * N))) j k))
      (E₀ + j * (ℓ * (N * (L - 1) * ES) + ℓp * (ℓ * (N * (L - 1) * EB)) +
        ℓK * (N * (LK - 1) * EK))) := by
  intro j
  induction j with
  | zero => intro _ k; simpa [bootLoop, expVec] using h₀
  | succ j ih =>
    intro hj k
    have hjh : j < h := hj
    have hc := fun k' => isNtru_signStep hL hQ (hS j hjh) ā (ih hjh.le) k'
    have := isNtru_mpmul hL hQ hLK hQK hK (hd j hjh).1 (hd j hjh).2 (hB j hjh)
      (IsGadget.gnoise_nonneg hLK hK) (u := expVec ā d (fun s => ((signVal (sg s) : ℤ) : ZMod (2 * N))) j +
        ((signVal (sg j) : ℤ) : ZMod (2 * N)) • ā) (by simpa using hc) k
    refine this.mono_le (le_of_eq ?_)
    push_cast; ring

/-! ### Line 9 (corrected): the test vector -/

/-- **Definition.** `Σ_{i<N} X^i`. -/
noncomputable def ones (N : ℕ) : Rz N := ofCoeffs fun _ => 1

/-- **Definition** ([LW26, Algorithm 2, line 2]). `tv = X^{N/2}·Σ_{i<N} X^i`. -/
noncomputable def testVec (N : ℕ) : Rz N := mono N (N / 2) * ones N

/-- **Algorithm** ([LW26, Algorithm 2, line 9], corrected). `ACC_k ← tv·ACC_k + (Σ X^i)·acc₀`. -/
noncomputable def accFinal (acc₀ acc : Rq Q N) : Rq Q N :=
  red Q (testVec N) * acc + red Q (ones N) * acc₀

lemma l1_le_of_abs_le_one {a : Rz N} (ha : ∀ i, |coeff a i| ≤ 1) : l1 a ≤ N := by
  have : l1 a ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ => ha i
  simpa using this

lemma abs_coeff_ones (i : Fin N) : |coeff (ones N) i| ≤ 1 := by
  rw [ones, coeff_ofCoeffs]; simp

lemma abs_coeff_testVec_mul_mono_le (k : ℕ) (i : Fin N) :
    |coeff (testVec N * mono N k) i| ≤ 1 := by
  rw [testVec, mul_comm, ← mul_assoc, ← mono_add]
  exact abs_coeff_mono_mul_le _ abs_coeff_ones i

/-- **Theorem** ([LW26, Algorithm 2, line 9], corrected). `ACC'_k` encrypts
`Δ·(tv·X^{y} + Σ X^i)` with noise at most `N(E + E₀)`. -/
theorem isNtru_accFinal {f : Rz N} {acc₀ acc : Rq Q N} {Δ E E₀ : ℤ} {y : ZMod (2 * N)}
    (hacc : IsNtru f acc (accMsg Q Δ y) E) (h₀ : IsNtru f acc₀ (accMsg Q Δ 0) E₀) :
    IsNtru f (accFinal acc₀ acc) (red Q ((Δ : Rz N) * (testVec N * mono N y.val + ones N)))
      (N * E + N * E₀) := by
  have hE := IsNtru.noise_nonneg hacc
  have hE₀ := IsNtru.noise_nonneg h₀
  have h1 := (hacc.mul (testVec N)).add (h₀.mul (ones N))
  have ht : l1 (testVec N) ≤ N := l1_le_of_abs_le_one fun i => by
    simpa [mono_zero] using abs_coeff_testVec_mul_mono_le (N := N) 0 i
  have ho : l1 (ones N) ≤ N := l1_le_of_abs_le_one abs_coeff_ones
  have hW : red Q (testVec N) * accMsg Q Δ y + red Q (ones N) * accMsg Q Δ 0
      = red Q ((Δ : Rz N) * (testVec N * mono N y.val + ones N)) := by
    rw [accMsg, accMsg, ZMod.val_zero, mono_zero, ← map_mul, ← map_mul, ← map_add]
    congr 1; ring
  rw [← hW]
  exact h1.mono_le (by nlinarith)

/-- `(X^k·Σ X^i)_0 = +1` iff `k = 0` or `N < k`, for `k < 2N`. -/
lemma coeff_mono_mul_ones_zero {k : ℕ} (hk : k < 2 * N) :
    coeff (mono N k * ones N) 0 = if k = 0 ∨ N < k then 1 else -1 := by
  have h1 : ∀ j < N, coeff (mono N j * ones N) 0 = if j = 0 then 1 else -1 := by
    intro j hj
    rw [coeff_mono_mul, show (0 : Fin N) = ⟨0, NeZero.pos N⟩ from rfl,
      negShift_iterate_apply_nat _ _ j hj, negSign, ones, coeff_ofCoeffs]
    by_cases hj0 : j = 0 <;> simp [hj0]
  by_cases hkN : k < N
  · rw [h1 k hkN]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0]; omega
  · have : mono N k = -mono N (k - N) := by
      rw [show k = N + (k - N) by omega, mono_add, mono_N, Nat.add_sub_cancel_left]; ring
    rw [this, neg_mul, map_neg, Pi.neg_apply, h1 (k - N) (by omega)]
    by_cases hk : k = N
    · subst hk; simp [NeZero.ne k]
    · have : k - N ≠ 0 := by omega
      simp [this]; omega

/-- **Theorem** (the test vector, [LW26, Algorithm 2, line 2]). For even `N`, the constant
coefficient of `tv·X^y` is `+1` if `N/2 < y ≤ 3N/2` and `−1` otherwise (`0 ≤ y < 2N`). -/
theorem coeff_testVec_mul_mono (hN : 2 ∣ N) (y : ZMod (2 * N)) :
    coeff (testVec N * mono N y.val) 0
      = if N / 2 < y.val ∧ y.val ≤ 3 * N / 2 then 1 else -1 := by
  have hy := ZMod.val_lt y
  rw [testVec, mul_right_comm, ← mono_add, mono_mod,
    coeff_mono_mul_ones_zero (Nat.mod_lt _ (by have := NeZero.pos N; omega))]
  obtain ⟨m, hm⟩ := hN
  have key : ((N / 2 + y.val) % (2 * N) = 0 ∨ N < (N / 2 + y.val) % (2 * N)) ↔
      (N / 2 < y.val ∧ y.val ≤ 3 * N / 2) := by
    by_cases hlt : N / 2 + y.val < 2 * N
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  simp only [key]

/-! ### The whole procedure -/

/-- **Algorithm** ([LW26, Algorithm 2], corrected as in the module docstring). Line 1:
`ā = ⌊2N·ct/q⌉`; lines 2–8: `bootLoop` from `acc₀`; line 9: `accFinal`; line 11: `ModSwitch`
`Q → q`; line 12: external key switching `packNtru`. -/
noncomputable def amortBoot (q : ℕ) (L : ℕ) {ℓ ℓp : ℕ} (LK : ℕ) {ℓK : ℕ} (K : Fin ℓK → Rq Q N)
    (h : ℕ) (bsign : ℕ → Fin ℓ → Rq Q N) (brot : ℕ → Fin ℓp → Fin ℓ → Rq Q N) (acc₀ : Rq Q N)
    (LX : ℕ) {ℓX : ℕ} (kskExt : Fin N → Fin ℓX → Rq q n) (ct : Rq q n) : Rq q n :=
  packNtru LX kskExt fun k => NTRUnu.modSwitch Q q
    (accFinal acc₀ (bootLoop L LK K bsign brot (coeff (NTRUnu.modSwitch q (2 * N) ct)) acc₀ h k))

/-- **Theorem** ([LW26, Algorithm 2] corrected, [LW26, Theorem 1] worst case). Let `ct` be the
output of `NTRU.Nand` on `a, b` ([LW26, Lemma 2] proof: `f·ct = (q/8)(5 − 2(a + b)) + e`, here
with `⌊q/8⌋` and the rounding absorbed in `E`), under a sparse ternary key `f` with difference
vector `d` and signs `sg`. With the bootstrapping keys `bsk^sign`, `bsk^rot` (`ACC.EncV` of the
sign bits and of the bits of `d[t]`), `ksk^aut` (`f_Q ksk^aut_i = h_i + σ(f_Q) L^i`),
`ksk^ext` (`f ksk^ext_i = h_i + (f_Q)_i L^i`), a public encryption `acc₀` of `⌊Q/8⌋`, and the
noise conditions below (modulus switching to `2N`, then `Q → q`, then decryption), the refreshed
ciphertext decrypts at `t = 8` to `2·NAND(a, b)` in every coefficient. -/
theorem dec_amortBoot {q : ℕ} [NeZero q] [Fact (1 < q)] [NeZero Q] [Fact (1 < Q)]
    {L ℓ ℓp LK ℓK LX ℓX : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) (hLK : 0 < LK) (hQK : Q ≤ LK ^ ℓK)
    (hLX : 0 < LX) (hqX : q ≤ LX ^ ℓX)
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
    {a b : Fin n → Bool} {ct : Rq q n} {E : ℤ}
    (hct : IsNtru f ct (red q (((scale q 8 : ℤ) : Rz n) *
      ofCoeffs fun k => 5 - 2 * (bit (a k) + bit (b k)))) E)
    (hN : 4 ∣ N) (h2N : 2 * N ≤ q) (hqQ : q ≤ Q) {E₁ E₂ : ℤ}
    (hE₁ : (q : ℤ) * (n * Bf) + 2 * ((2 * N : ℕ) : ℤ) * E + 2 * q * 5 ≤ 2 * q * E₁)
    (hE₁N : 4 * E₁ < N)
    (hE₂ : (Q : ℤ) * (N * BfQ) + 2 * q * (N * (E₀ + h * (ℓ * (N * (L - 1) * ES) +
      ℓp * (ℓ * (N * (L - 1) * EB)) + ℓK * (N * (LK - 1) * EK))) + N * E₀) + 2 * Q * 2
      ≤ 2 * Q * E₂)
    (hdec : 2 * (8 * (E₂ + N * (ℓX * (n * (LX - 1) * EX))) + scaleRem q 8 * 2) < q)
    (k : Fin n) :
    dec 8 f (amortBoot q L LK K h bsign brot acc₀ LX kskExt ct) k
      = if a k && b k then 0 else 2 := by
  have : Fact (1 < 2 * N) := ⟨by have := NeZero.pos N; omega⟩
  set u : Rz n := ofCoeffs fun k => 5 - 2 * (bit (a k) + bit (b k)) with hu_def
  have hcu : ∀ i, coeff u i = 5 - 2 * (bit (a i) + bit (b i)) := fun i => by
    rw [hu_def, coeff_ofCoeffs]
  have hu : ∀ i, |coeff u i| ≤ 5 := fun i => by
    rw [hcu]; cases a i <;> cases b i <;> simp [bit]
  -- line 1: `ā·f = (N/4)·u + e₁` modulo `2N`
  obtain ⟨e₁, he₁, hb₁⟩ := IsNtru.modSwitch_lift (t := 8) h2N hct hBf hu hE₁
  set aP := NTRUnu.modSwitch q (2 * N) ct
  set σ : ℕ → ZMod (2 * N) := fun s => ((signVal (sg s) : ℤ) : ZMod (2 * N))
  set y := expVec (coeff aP) d σ h
  have hy : ofCoeffs y = aP * red (2 * N) f := by
    rw [ofCoeffs_expVec_eq_mul, ofCoeffs_coeff, hf]
  obtain ⟨m, hm⟩ := hN
  have hsc : scale (2 * N) 8 = m := by
    rw [scale, hm]; omega
  have hyk : ∀ i, y i = (((m : ℤ) * coeff u i + coeff e₁ i : ℤ) : ZMod (2 * N)) := fun i => by
    have := congrArg (fun x => coeff x i) hy
    simp only [coeff_ofCoeffs] at this
    rw [this, mul_comm aP, he₁, map_add, Pi.add_apply, coeff_red, coeff_red,
      YASHE.coeff_intCast_mul, hsc]
    push_cast; ring
  have hNm : (N : ℤ) = 4 * m := by exact_mod_cast hm
  have hwin : ∀ i, (N / 2 < (y i).val ∧ (y i).val ≤ 3 * N / 2) ↔ ¬ (a i && b i) = true := by
    intro i
    have hb := abs_le.mp (hb₁ i)
    have hz : 0 ≤ (m : ℤ) * coeff u i + coeff e₁ i ∧
        (m : ℤ) * coeff u i + coeff e₁ i < ((2 * N : ℕ) : ℤ) := by
      rw [hcu]; push_cast
      cases a i <;> cases b i <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith
    have hv : ((y i).val : ℤ) = (m : ℤ) * coeff u i + coeff e₁ i := by
      rw [hyk, ZMod.val_intCast, Int.emod_eq_of_lt hz.1 hz.2]
    rw [hcu] at hv
    have hN2 : N / 2 = 2 * m := by omega
    have hN3 : 3 * N / 2 = 6 * m := by omega
    rw [hN2, hN3]
    have hE1 : E₁ < m := by linarith
    cases ha : a i <;> cases hb' : b i <;>
      simp only [bit, ha, hb', Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true,
        Bool.and_self, not_false_eq_true, not_true_eq_false, iff_true, iff_false] at hv ⊢ <;>
      omega
  -- lines 2–9
  have hacc : ∀ i, IsNtru fQ (accFinal acc₀ (bootLoop L LK K bsign brot (coeff aP) acc₀ h i))
      (red Q (((scale Q 8 : ℤ) : Rz N) * (testVec N * mono N (y i).val + ones N)))
      (N * (E₀ + h * (ℓ * (N * (L - 1) * ES) + ℓp * (ℓ * (N * (L - 1) * EB)) +
        ℓK * (N * (LK - 1) * EK))) + N * E₀) := fun i =>
    isNtru_accFinal (isNtru_bootLoop hL hQ hLK hQK hK hd hS hB (coeff aP) h₀ h le_rfl i) h₀
  have hw : ∀ i j, |coeff (testVec N * mono N (y i).val + ones N) j| ≤ 2 := fun i j => by
    rw [map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _) (by
      linarith [abs_coeff_testVec_mul_mono_le (N := N) (y i).val j, abs_coeff_ones (N := N) j])
  -- line 11
  have hms := fun i => (hacc i).modSwitch_lift (t := 8) hqQ hBfQ (hw i) hE₂
  -- line 12 and decryption
  have hdec' := dec_packNtru hLX hqX hX hms (fun i => hw i 0) hdec k
  rw [amortBoot]
  rw [hdec', map_add, Pi.add_apply, coeff_testVec_mul_mono ⟨2 * m, by omega⟩, ones, coeff_ofCoeffs]
  by_cases hab : (a k && b k) = true
  · have : ¬ (N / 2 < (y k).val ∧ (y k).val ≤ 3 * N / 2) := fun h' => (hwin k).mp h' hab
    simp only [this, hab, ↓reduceIte]; norm_num
  · have : N / 2 < (y k).val ∧ (y k).val ≤ 3 * N / 2 := (hwin k).mpr hab
    simp only [this, hab, ↓reduceIte, and_self, Bool.false_eq_true]; norm_num

end FheSchemes.NTRU.AmortNTRU
