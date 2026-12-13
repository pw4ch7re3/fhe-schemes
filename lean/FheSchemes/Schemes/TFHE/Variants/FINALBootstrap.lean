/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.TFHE.Variants.FINALCanonical
import FheSchemes.Schemes.TFHE.Bootstrapping.GateBootstrapping

/-!
# FINAL: the complete bootstrapping algorithm  ([BIPPS22, Algorithm 2, §5, §5.1])

[BIPPS22, Algorithm 2] on `T_N[X]` (torus reading of `ℤ_q`, `Δ = 1/4`, `⌊Q/8⌉ = 1/8`):

1. `(c₀, …, c_n) ← ⌊2N·ct⌉` (`finalRound`);
2. `ACC ← (1/8)·X^{N/2}·∑_{i<N} X^i` (the test vector `testVector N (1/8)`);
3. –5. `ACC ← ACC ⊡ CMux_i(c_i)` with the bootstrapping keys of Algorithm 1 for the entries
   `f_i` of `col₀(F)` (`finalAccumulate`);
6. `ACC ← ACC + (1/8)·∑_{i<N} X^i` (`allConst`);
7. `ACC ← ModSwitch(ACC)`;
8. `ct′ ← KeySwitch(ACC, ksk)`.

* `norm_phase0_sub_le` : line 1 for a ternary `col₀(F)`: the integer `∑ c_i f_i` is within
  `(n+1)/(4N)` of the phase `ct·col₀(F)` (as for [CGGI20, eq. (2)]; [BIPPS22, eq. (2)] states
  `q/(4N)·|ct·col₀(F)|` per component).
* `coeff_zero_mono_smul_testVector_bit` : for a phase within `1/4` of `x/2`, the constant term
  of `X^{∑ c_i f_i}·T(X)/8` is `(2x − 1)/8` ([BIPPS22, §5.1]: "the constant term of `msg(ACC)`
  is `−⌊Q/8⌉` … `⌊Q/8⌉`").
* `four_smul_finalMsg` : every coefficient of the line-6 message is `0` or `1/4`, so
  `4·msg = 0` and `f·msg = msg` for `f = 1 + 4f′` ([BIPPS22, Lemma 3, Lemma 7]).
* `isMntru_finalBootstrap` : [BIPPS22, §5.1 and Theorem 1] (worst case): if `ct` encrypts
  `x ∈ {0,1}` as `x/2` with noise `< 1/4 − (n+1)/(4N)`, Algorithm 2 outputs a base-scheme
  ciphertext of `x/4` (`Δ = ⌊q/4⌉`), with noise
  `N ℓ_k κ_k A_ksk + W ε_k + (n+1)(4 ℓ κ η_bsk + κ_f ε) + κ_f/(2q)`.
  [BIPPS22] gives the average-case "Heuristic" (3); this is its worst-case counterpart.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Torus

variable {N : ℕ} [NeZero N] {n : ℕ}

/-- **Algorithm** ([BIPPS22, Algorithm 2 line 1]). `c_i = ⌊2N·ct_i⌉`. -/
noncomputable def finalRound (N : ℕ) (ct : Fin (n + 1) → Torus) : Fin (n + 1) → ℤ :=
  fun i => roundScale (2 * N) (ct i)

/-- **Definition.** The all-`μ` polynomial `μ·∑_{i<N} X^i` ([BIPPS22, Algorithm 2 line 6]). -/
noncomputable def allConst (N : ℕ) [NeZero N] (μ : Torus) : TN N :=
  (∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) • const μ

/-- **Algorithm** ([BIPPS22, Algorithm 2]). -/
noncomputable def finalBootstrap {ℓ ℓk : ℕ} {g : Fin ℓ → TN N}
    (D : ScalarDecomp ℤ[X] (TN N) ℓ g) {gk : Fin ℓk → Torus} (Dk : ScalarDecomp ℤ Torus ℓk gk)
    (q : ℕ) (bsk0 bsk1 : Fin (n + 1) → Fin ℓ → TN N)
    (ksk : Fin N → Fin ℓk → Fin (n + 1) → Torus) (ct : Fin (n + 1) → Torus) :
    Fin (n + 1) → Torus :=
  ntruToMntru Dk (fun (x : TN N) (i : Fin N) => x.coeff i) ksk
    (modSwitch q (finalAccumulate (monoAction N) D bsk0 bsk1 (finalRound N ct)
      (testVector N ((1 / 8 : ℝ) : Torus)) + allConst N ((1 / 8 : ℝ) : Torus)))

/-! ### Line 1 -/

omit [NeZero N] in
/-- **Theorem** (line 1). `‖ct·col₀(F) − (∑ c_i f_i)/(2N)‖ ≤ (n+1)/(4N)` for a ternary
`col₀(F)`. -/
theorem norm_phase0_sub_le (hN : 0 < N) (F : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hF : ∀ i, F i 0 = -1 ∨ F i 0 = 0 ∨ F i 0 = 1) (ct : Fin (n + 1) → Torus) :
    ‖vecMulZ ct F 0 - ((((∑ i, finalRound N ct i * F i 0 : ℤ) : ℝ) / (2 * N) : ℝ) : Torus)‖
      ≤ (n + 1) / (4 * N) := by
  have h2N : 0 < 2 * N := by omega
  set r : Torus → Torus := fun x => (((roundScale (2 * N) x : ℝ) / ((2 * N : ℕ) : ℝ) : ℝ) : Torus)
  have hr : ∀ x, ‖x - r x‖ ≤ 1 / (4 * N) := fun x => by
    rw [← norm_neg, neg_sub]
    have := norm_roundScale_sub_le h2N x
    simpa [r, show (2 : ℝ) * (2 * N) = 4 * N by ring] using this
  have hcoe : ((((∑ i, finalRound N ct i * F i 0 : ℤ) : ℝ) / (2 * N) : ℝ) : Torus)
      = ∑ i, F i 0 • r (ct i) := by
    simp only [finalRound, r]
    push_cast
    rw [Finset.sum_div, Torus.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_div_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [hcoe, vecMulZ, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖F i 0 • (ct i - r (ct i))‖ ≤ ∑ _i : Fin (n + 1), 1 / (4 * (N : ℝ)) :=
        Finset.sum_le_sum fun i _ => by
          rcases hF i with h | h | h <;> simp only [h, zero_smul, one_smul, neg_smul, norm_neg,
            norm_zero]
          · exact hr _
          · positivity
          · exact hr _
    _ = _ := by simp; ring

/-! ### The message after the loop -/

/-- **Theorem** ([BIPPS22, §5.1]). If `‖z/(2N) − x/2‖ < 1/4` for `x ∈ {0, 1}`, the constant
term of `X^z·T(X)·μ` is `μ` for `x = 1` and `−μ` for `x = 0`. -/
theorem coeff_zero_mono_smul_testVector_bit (hN : Even N) (μ : Torus) {x : ℤ}
    (hx : x = 0 ∨ x = 1) {z : ℤ}
    (h : ‖(((z : ℝ) / (2 * N) : ℝ) : Torus) - x • ((1 / 2 : ℝ) : Torus)‖ < 1 / 4) :
    (NegacyclicPoly.mono N z • testVector N μ).coeff 0 = if x = 1 then μ else -μ := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [show z = -(-z) by ring, coeff_zero_mono_neg_smul_testVector]
  obtain ⟨h2, hh⟩ := hN
  have hN2 : ((N / 2 : ℕ) : ℤ) = h2 := by omega
  have hNh : (N : ℤ) = h2 + h2 := by exact_mod_cast hh
  rcases hx with rfl | rfl
  · rw [zero_smul, sub_zero] at h
    obtain ⟨p, hp⟩ := exists_of_norm_lt_quarter hN0 h
    have hdiv : (-z - (N / 2 : ℕ)) / N = 2 * (-p) - 1 := by
      rw [hN2, show -z - (h2 : ℤ) = (-(z - 2 * (N * p)) + h2) + N * (2 * (-p) - 1) by
        rw [hNh]; ring]
      have hq' : 2 * |z - 2 * ((N : ℤ) * p)| < N := by rw [← mul_assoc]; exact hp
      generalize (N : ℤ) * p = P at hq'
      rcases abs_cases (z - 2 * P) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hq' <;>
        exact ediv_add_mul_eq (by omega) (by omega) (by omega)
    rw [hdiv]; simp
  · rw [one_smul] at h
    have h2' : (((z : ℝ) / (2 * N) : ℝ) : Torus) - ((1 / 2 : ℝ) : Torus) =
        ((((z - N : ℤ) : ℝ) / (2 * N) : ℝ) : Torus) := by
      rw [← AddCircle.coe_sub]; congr 1; push_cast; field_simp
    rw [h2'] at h
    obtain ⟨p, hp⟩ := exists_of_norm_lt_quarter hN0 h
    have hdiv : (-z - (N / 2 : ℕ)) / N = 2 * (-p - 1) := by
      rw [hN2, show -z - (h2 : ℤ) = (-(z - N - 2 * (N * p)) + h2) + N * (2 * (-p - 1)) by
        rw [hNh]; ring]
      have hq' : 2 * |z - N - 2 * ((N : ℤ) * p)| < N := by rw [← mul_assoc]; exact hp
      generalize (N : ℤ) * p = P at hq'
      rcases abs_cases (z - N - 2 * P) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hq' <;>
        exact ediv_add_mul_eq (by omega) (by omega) (by omega)
    rw [hdiv]; simp

/-- Every coefficient of `X^k·T(X)·μ` is `±μ`. -/
theorem coeff_mono_smul_testVector (μ : Torus) (k : ℤ) (i : Fin N) :
    (NegacyclicPoly.mono N k • testVector N μ).coeff i = μ ∨
      (NegacyclicPoly.mono N k • testVector N μ).coeff i = -μ := by
  set w : TN N := (∑ j ∈ Finset.range N, (X : ℤ[X]) ^ j) • const μ
  have hv : testVector N μ = (X ^ (N / 2) : ℤ[X]) • w := by
    rw [testVector, mul_comm, mul_smul]
  have hvc : ∀ i : Fin N, (testVector N μ).coeff i = aext w ((i : ℤ) - (N / 2 : ℕ)) := by
    intro i; rw [hv, X_pow_smul_coeff]
  rw [mono_smul_coeff, aext_of_forall hvc, aext_of_const (sum_X_pow_smul_const_coeff μ)]
  split_ifs
  · left; rfl
  · right; rfl

/-- **Theorem** ([BIPPS22, Lemma 3, Lemma 7]). The line-6 message has coefficients in
`{0, 1/4}`, so `4·msg = 0`. -/
theorem four_smul_finalMsg (k : ℤ) :
    (4 : ℤ[X]) • (NegacyclicPoly.mono N k • testVector N ((1 / 8 : ℝ) : Torus)
      + allConst N ((1 / 8 : ℝ) : Torus)) = 0 := by
  rw [show (4 : ℤ[X]) = C (4 : ℤ) by simp, C_smul]
  ext i
  rw [zsmul_coeff, add_coeff, zero_coeff, allConst, sum_X_pow_smul_const_coeff]
  rcases coeff_mono_smul_testVector ((1 / 8 : ℝ) : Torus) k i with h | h <;> rw [h]
  · rw [← two_smul ℤ, smul_smul, ← AddCircle.coe_zsmul]
    norm_num
  · rw [neg_add_cancel, smul_zero]

/-! ### Correctness -/

/-- **Theorem** ([BIPPS22, Algorithm 2, §5.1, Theorem 1], worst case). -/
theorem isMntru_finalBootstrap (hN : Even N) {ℓ ℓk : ℕ} {g : Fin ℓ → TN N}
    (D : ScalarDecomp ℤ[X] (TN N) ℓ g) {gk : Fin ℓk → Torus} (Dk : ScalarDecomp ℤ Torus ℓk gk)
    {q : ℕ} (hq : 0 < q) {f f' : ℤ[X]} (hf4 : f = 1 + 4 * f') {κf : ℝ} (hκf : 0 ≤ κf)
    (hfκ : ∀ m : TN N, ‖f • m‖ ≤ κf * ‖m‖) {W : ℝ} (hW : ∑ i : Fin N, |(phiCol0 f i : ℝ)| ≤ W)
    {F : Fin (n + 1) → Fin (n + 1) → ℤ} (hF : ∀ i, F i 0 = -1 ∨ F i 0 = 0 ∨ F i 0 = 1)
    {bsk0 bsk1 : Fin (n + 1) → Fin ℓ → TN N} {ηb : ℝ}
    (h0 : ∀ i, IsNgsVec f g (bsk0 i) (bskMsg0 (F i 0) : ℤ[X]) ηb)
    (h1 : ∀ i, IsNgsVec f g (bsk1 i) (bskMsg1 (F i 0) : ℤ[X]) ηb)
    {ksk : Fin N → Fin ℓk → Fin (n + 1) → Torus} {A : ℝ}
    (hksk : ∀ i p, IsMntru F (ksk i p) (phiCol0 f i • gk p) A)
    {x : ℤ} (hx : x = 0 ∨ x = 1) {ct : Fin (n + 1) → Torus} {η : ℝ}
    (hct : IsMntru F ct (x • ((1 / 2 : ℝ) : Torus)) η) (hη : η < 1 / 4 - (n + 1) / (4 * N)) :
    IsMntru F (finalBootstrap D Dk q bsk0 bsk1 ksk ct) (x • ((1 / 4 : ℝ) : Torus))
      (N * ℓk * Dk.κ * A + W * Dk.ε
        + ((0 + (n + 1 : ℕ) * (ℓ * D.κ * (4 * ηb) + κf * D.ε)) + κf * (1 / (2 * q)))) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set z : ℤ := ∑ i, finalRound N ct i * F i 0
  -- lines 2–5
  have hacc := IsNtruSample.finalAccumulate (monoAction N) D hκf hfκ
    (IsNtruSample.self f (testVector N ((1 / 8 : ℝ) : Torus))) (finalRound N ct) (fun i => F i 0)
    hF h0 h1
  -- line 6
  have h6 := hacc.add_const (allConst N ((1 / 8 : ℝ) : Torus))
  -- line 7
  have h7 := IsNtruSample.modSwitch hκf hfκ hq h6
  -- line 8
  have h8 := IsMntru.ntruToMntru_canonical Dk hW hksk h7
  have hz : (monoAction N).mono (∑ i, finalRound N ct i * F i 0) = NegacyclicPoly.mono N z := rfl
  rw [hz] at h8
  -- the message
  have hmsg : coeffZero (f • (NegacyclicPoly.mono N z • testVector N ((1 / 8 : ℝ) : Torus)
      + allConst N ((1 / 8 : ℝ) : Torus))) = x • ((1 / 4 : ℝ) : Torus) := by
    rw [hf4, smul_eq_self_of_four f' _ (four_smul_finalMsg z)]
    show (NegacyclicPoly.mono N z • testVector N ((1 / 8 : ℝ) : Torus)).coeff 0
      + (allConst N ((1 / 8 : ℝ) : Torus)).coeff 0 = _
    rw [allConst, sum_X_pow_smul_const_coeff]
    have hph : ‖(((z : ℝ) / (2 * N) : ℝ) : Torus) - x • ((1 / 2 : ℝ) : Torus)‖ < 1 / 4 := by
      have e1 := norm_phase0_sub_le hN0 F hF ct
      have e2 : ‖vecMulZ ct F 0 - x • ((1 / 2 : ℝ) : Torus)‖ ≤ η := by
        simpa [atZero] using hct 0
      calc ‖(((z : ℝ) / (2 * N) : ℝ) : Torus) - x • ((1 / 2 : ℝ) : Torus)‖
          = ‖(vecMulZ ct F 0 - x • ((1 / 2 : ℝ) : Torus))
              - (vecMulZ ct F 0 - (((z : ℝ) / (2 * N) : ℝ) : Torus))‖ := by congr 1; abel
        _ ≤ ‖vecMulZ ct F 0 - x • ((1 / 2 : ℝ) : Torus)‖
              + ‖vecMulZ ct F 0 - (((z : ℝ) / (2 * N) : ℝ) : Torus)‖ := norm_sub_le _ _
        _ < 1 / 4 := by linarith
    rw [coeff_zero_mono_smul_testVector_bit hN _ hx hph]
    rcases hx with rfl | rfl
    · simp only [show (0 : ℤ) ≠ 1 by decide, ite_false, neg_add_cancel, zero_smul]
    · simp only [ite_true, one_smul, ← AddCircle.coe_add]
      norm_num
  rw [hmsg] at h8
  exact h8

end TFHE

end FheSchemes
