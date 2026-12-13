import FheSchemes.Schemes.TFHE.SampleExtract
import FheSchemes.Schemes.TFHE.KeySwitch
import FheSchemes.Schemes.TFHE.Bootstrapping.Rounding
import FheSchemes.Schemes.TFHE.Bootstrapping.TestVector

/-!
# Gate bootstrapping  ([CGGI20, §6.1, Algorithms 9–10, Theorems 6.2–6.3])

```
Algorithm 9 Bootstrapping TLWE-to-TLWE
Input: μ₁ ∈ T, c = (a, b) ∈ TLWE_{K,η}(x · 1/2), x ∈ B, BK_{K→K̄} = (BK_i)_{i ∈ [[1,n]]}
1: μ = μ₁/2 ∈ T (pick one of the two possible values)
2: b̃ = ⌊2N̄ b⌉, ã_i = ⌊2N̄ a_i⌉
3: v := (1 + X + … + X^{N̄-1}) · X^{N̄/2} · μ ∈ T_N̄[X]
4: ACC ← BlindRotate((0, v), (ã_1, …, ã_n, b̃), (BK_1, …, BK_n))
5: return (0, μ) + SampleExtract(ACC)

Algorithm 10 Gate Bootstrapping
1: c̄ ← BootstrappingTLWEtoTLWE(μ₁, c, BK)
2: return PublicKeySwitchingTLWEtoTLWE(c̄, id, KS)
```

[CGGI20, Theorem 6.2]: the output is a TLWE sample of `0` if `|φ_K(c)| < 1/4` and of `μ₁` otherwise,
with `‖Err‖∞ ≤ n (k̄+1) ℓ̄ N̄ β̄ A_BK + n (1 + k̄ N̄) ε̄`. The statement there assumes the input
coefficients are multiples of `1/(2N̄)` (so `δ = 0`); its proof handles general inputs with the
margin `δ = (n+1)/(4N̄)` of equation (2). We prove the general-input version:
* `bootstrapTLWE_of_near_zero` : `‖φ_K(c)‖ < 1/4 - δ` ⟹ sample of `0`;
* `bootstrapTLWE_of_near_half` : `‖φ_K(c) - 1/2‖ < 1/4 - δ` ⟹ sample of `μ₁`;
* `bootstrapTLWE_bit` : Algorithm 9's interface, input `TLWE_{K,η}(x/2)` with `η < 1/4 - δ`,
  output a sample of `x · μ₁`;
* `gateBootstrap_bit` : [CGGI20, Theorem 6.3] (Algorithm 10), adding the key-switching error
  `n̄ / (2 B^t) + n̄ t (B-1) A_KS` (`= n̄ 2^{-(t+1)} + t n̄ A_KS` for `B = 2`), `n̄ = k̄ N̄`.

Remark (relation to FHEW): the refresh procedure of [DM15, §4, Definition 1, Algorithm 1,
Theorem 8] accumulates `b + ∑ a_i s_i` in a homomorphic accumulator and extracts its most
significant bit; [CGGI20, §6.1] replaces the accumulator by the blind rotation of a test vector
(Algorithm 4) and the GSW internal product by the external product. DM15's own accumulator
(§5, Ring-GSW over `ℤ_Q`) is in `Variants/DM15` (Algorithm 1, Fact 9), `Variants/DM15MsbExtract`
(Algorithm 2) and `Variants/DM15Invertible` (invertibility part of the proof of Fact 12).

Remark (checked against the text): the last paragraph of the proof of Theorem 6.2 swaps the two
cases ("the message is equal to `μ₁`" when `|φ| < 1/4 - δ`); the theorem statement (and the
NAND construction after Theorem 6.3) has small phase ↦ `0`, which is what is proved here. We also
need `N̄` even, as in the paper (`N̄` is a power of 2, Definition 3.2).
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Torus

variable {n N kbar ℓ : ℕ} [NeZero N] {g : Fin ℓ → TN N}

/-- **Definition.** `μ₁ / 2`, one of the two halves of `μ₁` ([CGGI20, Algorithm 9 line 1]). -/
noncomputable def half (μ₁ : Torus) : Torus := ((lift μ₁ / 2 : ℝ) : Torus)

theorem half_add_half (μ₁ : Torus) : half μ₁ + half μ₁ = μ₁ := by
  rw [half, ← AddCircle.coe_add, add_halves, coe_lift]

/-- **Algorithm.** [CGGI20, Algorithm 9] (Bootstrapping TLWE-to-TLWE). -/
noncomputable def bootstrapTLWE (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (μ₁ : Torus)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (c : Fin (n + 1) → Torus) :
    Fin (kbar * N + 1) → Torus :=
  let μ := half μ₁
  let bt := roundScale (2 * N) (c (Fin.last n))
  let at_ : Fin n → ℤ := fun i => roundScale (2 * N) (c i.castSucc)
  let ACC := blindRotate (monoAction N) D (trivialSample (testVector N μ)) at_ bt BK
  trivialSample μ + sampleExtract 0 ACC

/-- **Definition.** The noise bound of [CGGI20, Theorem 6.2]: `n ((k̄+1) ℓ̄ κ A_BK + (1 + k̄ N̄) ε̄)`
(`κ = N̄ β̄` for the canonical decomposition). -/
noncomputable def bootstrapNoise (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (n : ℕ) (ABK : ℝ) :
    ℝ :=
  n * ((kbar + 1) * ℓ * D.κ * ABK + (1 + kbar * N) * D.ε)

/-- **Theorem.** Shared part of Theorem 6.2: the output encrypts `μ + (±μ)`, the sign being read off
`φ̃ = b̃ - ∑ ã_i K_i`. -/
theorem bootstrapTLWE_isSample (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (μ₁ : Torus)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (c : Fin (n + 1) → Torus) :
    IsSample Kbar (bootstrapTLWE D μ₁ BK c)
      (half μ₁ + if Even ((roundedPhase N K c - (N / 2 : ℕ)) / N) then half μ₁ else -half μ₁)
      (bootstrapNoise D n ABK) := by
  have hBR := IsSample.blindRotate (monoAction N) D (s := trlweKey Kbar) (κs := N)
    (by positivity) (norm_trlweKey_smul_le Kbar hKbar) (IsSample.trivial _ (testVector N (half μ₁)))
    (fun i => roundScale (2 * N) (c i.castSucc)) (roundScale (2 * N) (c (Fin.last n))) K hK hBK
  have hSE := hBR.sampleExtract 0
  have h3 := (IsSample.trivial Kbar (half μ₁)).add hSE
  have hmsg : ((monoAction N).mono (-(roundScale (2 * N) (c (Fin.last n)) -
      ∑ i, K i * roundScale (2 * N) (c i.castSucc))) • testVector N (half μ₁)).coeff 0 =
      if Even ((roundedPhase N K c - (N / 2 : ℕ)) / N) then half μ₁ else -half μ₁ :=
    coeff_zero_mono_neg_smul_testVector (half μ₁) (roundedPhase N K c)
  rw [hmsg] at h3
  refine h3.mono (le_of_eq ?_)
  simp [bootstrapNoise]

/-- **Theorem.** `(r + N m) / N = m` for `0 ≤ r < N`. -/
theorem ediv_add_mul_eq {N r m : ℤ} (hN : 0 < N) (h0 : 0 ≤ r) (h1 : r < N) :
    (r + N * m) / N = m := by
  rw [Int.add_mul_ediv_left _ _ hN.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

/-- **Theorem.** From a torus bound to an integer one: `‖z/(2N)‖ < 1/4 ⟹ ∃ q, 2 |z - 2Nq| < N`. -/
theorem exists_of_norm_lt_quarter {N : ℕ} (hN : 0 < N) {z : ℤ}
    (h : ‖(((z : ℝ) / (2 * N) : ℝ) : Torus)‖ < 1 / 4) :
    ∃ q : ℤ, 2 * |z - 2 * N * q| < N := by
  rw [norm_coe_eq] at h
  refine ⟨round ((z : ℝ) / (2 * N)), ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set q := round ((z : ℝ) / (2 * N))
  have : |(z : ℝ) - 2 * N * q| = 2 * N * |(z : ℝ) / (2 * N) - q| := by
    have e : (z : ℝ) - 2 * N * q = (2 * N) * ((z : ℝ) / (2 * N) - q) := by field_simp
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * N by positivity)]
  have hr : 2 * |(z : ℝ) - 2 * N * q| < N := by rw [this]; nlinarith [abs_nonneg ((z : ℝ) / (2 * N) - q)]
  exact_mod_cast hr

theorem norm_roundedPhase_lt {N : ℕ} (hN : 0 < N) (K : Fin n → ℤ) (hK : ∀ i, K i = 0 ∨ K i = 1)
    (c : Fin (n + 1) → Torus) {x : Torus}
    (h : ‖phase K c - x‖ < 1 / 4 - (n + 1) / (4 * N)) :
    ‖(((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus) - x‖ < 1 / 4 := by
  have h1 := norm_phase_sub_roundedPhase_le hN K hK c
  calc ‖(((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus) - x‖
      = ‖(phase K c - x) - (phase K c - (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus))‖ := by
        congr 1; abel
    _ ≤ ‖phase K c - x‖ + ‖phase K c - (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus)‖ :=
        norm_sub_le _ _
    _ < 1 / 4 := by linarith

/-- **Theorem.** [CGGI20, Theorem 6.2], small phase: if `‖φ_K(c)‖ < 1/4 - δ`, Algorithm 9 outputs a sample of
`0` under `K̄` with error `≤ n (k̄+1) ℓ̄ N̄ β̄ A_BK + n (1 + k̄ N̄) ε̄`. -/
theorem bootstrapTLWE_of_near_zero (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (hN : Even N)
    (μ₁ : Torus) {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) {c : Fin (n + 1) → Torus}
    (hc : ‖phase K c‖ < 1 / 4 - (n + 1) / (4 * N)) :
    IsSample Kbar (bootstrapTLWE D μ₁ BK c) 0 (bootstrapNoise D n ABK) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have key := bootstrapTLWE_isSample D μ₁ hK hKbar hBK c
  obtain ⟨q, hq⟩ := exists_of_norm_lt_quarter hN0
    (by simpa using norm_roundedPhase_lt hN0 K hK c (x := 0) (by simpa using hc))
  obtain ⟨h, hh⟩ := hN
  set z := roundedPhase N K c
  have hdiv : (z - (N / 2 : ℕ)) / N = 2 * q - 1 := by
    have hN2 : ((N / 2 : ℕ) : ℤ) = h := by omega
    have hNh : (N : ℤ) = h + h := by exact_mod_cast hh
    rw [hN2, show z - (h : ℤ) = (z - 2 * (N * q) + h) + N * (2 * q - 1) by rw [hNh]; ring]
    have hq' : 2 * |z - 2 * ((N : ℤ) * q)| < N := by rw [← mul_assoc]; exact hq
    generalize (N : ℤ) * q = P at hq'
    rcases abs_cases (z - 2 * P) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hq' <;>
      exact ediv_add_mul_eq (by omega) (by omega) (by omega)
  rw [hdiv, if_neg (by rw [Int.not_even_iff_odd]; exact ⟨q - 1, by ring⟩), add_neg_cancel] at key
  exact key

/-- **Theorem.** [CGGI20, Theorem 6.2], phase near `1/2`: if `‖φ_K(c) - 1/2‖ < 1/4 - δ`, Algorithm 9 outputs a
sample of `μ₁` under `K̄` with the same error bound. -/
theorem bootstrapTLWE_of_near_half (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (hN : Even N)
    (μ₁ : Torus) {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) {c : Fin (n + 1) → Torus}
    (hc : ‖phase K c - ((1 / 2 : ℝ) : Torus)‖ < 1 / 4 - (n + 1) / (4 * N)) :
    IsSample Kbar (bootstrapTLWE D μ₁ BK c) μ₁ (bootstrapNoise D n ABK) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have key := bootstrapTLWE_isSample D μ₁ hK hKbar hBK c
  set z := roundedPhase N K c
  have h1 := norm_roundedPhase_lt hN0 K hK c hc
  have h2 : (((z : ℝ) / (2 * N) : ℝ) : Torus) - ((1 / 2 : ℝ) : Torus) =
      ((((z - N : ℤ) : ℝ) / (2 * N) : ℝ) : Torus) := by
    rw [← AddCircle.coe_sub]; congr 1; push_cast; field_simp
  rw [h2] at h1
  obtain ⟨q, hq⟩ := exists_of_norm_lt_quarter hN0 h1
  obtain ⟨h, hh⟩ := hN
  have hdiv : (z - (N / 2 : ℕ)) / N = 2 * q := by
    have hN2 : ((N / 2 : ℕ) : ℤ) = h := by omega
    have hNh : (N : ℤ) = h + h := by exact_mod_cast hh
    rw [hN2, show z - (h : ℤ) = (z - N - 2 * (N * q) + h) + N * (2 * q) by rw [hNh]; ring]
    have hq' : 2 * |z - N - 2 * ((N : ℤ) * q)| < N := by rw [← mul_assoc]; exact hq
    generalize (N : ℤ) * q = P at hq'
    rcases abs_cases (z - N - 2 * P) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hq' <;>
      exact ediv_add_mul_eq (by omega) (by omega) (by omega)
  rw [hdiv, if_pos (even_two_mul q), half_add_half] at key
  exact key

/-- **Theorem.** Algorithm 9's interface: for `x ∈ {0, 1}` and `c ∈ TLWE_{K,η}(x/2)` with
`η < 1/4 - (n+1)/(4N̄)`, the output is a TLWE sample of `x · μ₁` under `K̄`. -/
theorem bootstrapTLWE_bit (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (hN : Even N)
    (μ₁ : Torus) {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK)
    {x : ℤ} (hx : x = 0 ∨ x = 1) {c : Fin (n + 1) → Torus} {η : ℝ}
    (hc : IsSample K c (x • ((1 / 2 : ℝ) : Torus)) η) (hη : η < 1 / 4 - (n + 1) / (4 * N)) :
    IsSample Kbar (bootstrapTLWE D μ₁ BK c) (x • μ₁) (bootstrapNoise D n ABK) := by
  rcases hx with rfl | rfl
  · rw [zero_smul]
    exact bootstrapTLWE_of_near_zero D hN μ₁ hK hKbar hBK
      (lt_of_le_of_lt (by simpa [IsSample] using hc) hη)
  · rw [one_smul]
    exact bootstrapTLWE_of_near_half D hN μ₁ hK hKbar hBK
      (lt_of_le_of_lt (by simpa [IsSample] using hc) hη)

/-- **Algorithm.** [CGGI20, Algorithm 10] (Gate bootstrapping): Algorithm 9 followed by the TLWE-to-TLWE key
switch (Algorithm 2 with `f = id`, base `B`, `t` digits) back to the key `K`. -/
noncomputable def gateBootstrap (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (μ₁ : Torus)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (B t : ℕ)
    (KS : Fin (kbar * N) → Fin t → Fin (n + 1) → Torus) (c : Fin (n + 1) → Torus) :
    Fin (n + 1) → Torus :=
  keySwitch B t KS (bootstrapTLWE D μ₁ BK c)

/-- **Theorem.** [CGGI20, Theorem 6.3] (worst case), for Algorithm 10 with input `c ∈ TLWE_{K,η}(x/2)`,
`x ∈ B`, `η < 1/4 - (n+1)/(4N̄)`: the output is a TLWE sample of `x · μ₁` under `K` with
`‖Err‖∞ ≤ n (k̄+1) ℓ̄ N̄ β̄ A_BK + n (1 + k̄ N̄) ε̄ + n̄/(2B^t) + n̄ t (B-1) A_KS`, `n̄ = k̄ N̄`. -/
theorem gateBootstrap_bit (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (hN : Even N)
    (μ₁ : Torus) {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK)
    (B : ℕ) (hB : 0 < B) (t : ℕ) {KS : Fin (kbar * N) → Fin t → Fin (n + 1) → Torus}
    {AKS : ℝ} (hKS : ∀ i j, IsSample K (KS i j) (Kbar i • Gadget.gadgetVal B j) AKS)
    {x : ℤ} (hx : x = 0 ∨ x = 1) {c : Fin (n + 1) → Torus} {η : ℝ}
    (hc : IsSample K c (x • ((1 / 2 : ℝ) : Torus)) η) (hη : η < 1 / 4 - (n + 1) / (4 * N)) :
    IsSample K (gateBootstrap D μ₁ BK B t KS c) (x • μ₁)
      (bootstrapNoise D n ABK + (kbar * N : ℕ) * (1 / (2 * (B : ℝ) ^ t)) +
        (kbar * N : ℕ) * t * ((B : ℝ) - 1) * AKS) :=
  (bootstrapTLWE_bit D hN μ₁ hK hKbar hBK hx hc hη).keySwitch B hB t hKbar hKS

end TFHE

end FheSchemes
