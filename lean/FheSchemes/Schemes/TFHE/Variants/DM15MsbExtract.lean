import FheSchemes.Schemes.TFHE.Variants.DM15
import FheSchemes.Schemes.TFHE.SampleExtract

/-!
# FHEW most-significant-bit extraction  ([DM15, §5.1, Algorithm 2, §5.2])

For `q = 2N` (`Y = X`), DM15 extract `msb(v)` from an accumulator `ACC` encrypting `Y^v`:
take the row `[a, b₁]` of `ACC` that carries `u Y^v` in its `b` column, apply the testing vector
`t = −(1, 1, …, 1)` to the coefficient vectors (`a^t ← t^t · a⃗`, `b₀ ← t^t · b⃗₁`) and add `u`
(Algorithm 2, lines 1–2). Since the coefficients of `X^v` sum to `(−1)^{msb(v)}`, the result
encrypts `u − (−1)^{msb(v)} u = 2u · msb(v)` ([DM15, §5.1]).

In the torus reading (`T_N[X]`, `R = ℤ[X]`):

* `IsTGSW.row_last` : the row `(k, p)` of a TGSW sample of `μ` is a TLWE sample of `μ · g_p`.
* `sum_coeff_mono_smul_const` : `∑_i (X^v · γ)_i = γ` if `0 ≤ v < N`, `−γ` if `N ≤ v < 2N`.
* `dm15MsbExtract u c = (0, u) − ∑_i SampleExtract_i(c)`: the coefficient-sum functional
  `t^t · (·)` applied to a TRLWE sample, plus `u`; `IsSample.dm15MsbExtract` (error `≤ N η`,
  `‖t‖₁ = N`).
* `IsSample.dm15MsbExtract_acc` : lines 1–2 of Algorithm 2 on the canonical gadget
  `g_p = 1/B^{p+1}`: with `u = g_p`, the output encrypts `0` if `v < N` and `2 g_p` otherwise,
  with error `≤ N η` (worst case; DM15 analyse subgaussian errors, Lemma 11).

Lines 3–4 (key switching, modulus switching) are `TFHE/KeySwitch` (`IsSample.keySwitch`) and
rounding to `(1/q)ℤ`; they are not re-stated here.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Gadget

section Abstract

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}

/-- **Theorem.** The row `(k, p)` of a TGSW sample of `μ` with error `≤ η` is a TLWE sample of
`μ · g_p` with error `≤ η` (it is `[a, a·z + e] + μ g_p e_{k}`). -/
theorem IsTGSW.row_last {s : Fin k → R} {g : Fin ℓ → M} {C : TGSWSample M k ℓ} {μ : R} {η : ℝ}
    (h : IsTGSW s g C μ η) (p : Fin ℓ) : IsSample s (C (Fin.last k, p)) (μ • g p) η := by
  have := h (Fin.last k, p)
  unfold IsSample at this ⊢
  have hg : phase s (gadgetRow g (Fin.last k, p)) = g p := by
    simp [gadgetRow, phase_apply, Fin.castSucc_ne_last]
  rwa [map_sub, map_smul, hg, sub_zero] at this

end Abstract

variable {N : ℕ} [NeZero N] {k : ℕ}

theorem sum_aext_const_sub (γ : Torus) {b : ℤ} (h0 : 0 ≤ b) (hb : b < N) :
    ∑ i : Fin N, aext (const γ : TN N) ((i : ℤ) - b) = γ := by
  set j : Fin N := ⟨b.toNat, by omega⟩
  have hj : ((j : ℕ) : ℤ) = b := by simp [j, Int.toNat_of_nonneg h0]
  have : ∀ i : Fin N, aext (const γ : TN N) ((i : ℤ) - b) =
      ((X ^ (j : ℕ) : ℤ[X]) • (const γ : TN N)).coeff i := fun i => by
    rw [X_pow_smul_coeff, hj]
  simp only [this, X_pow_smul_const_coeff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Theorem.** [DM15, §5.1]: the coefficients of `X^v · γ` sum to `(−1)^{msb(v)} γ` for
`0 ≤ v < 2N`. -/
theorem sum_coeff_mono_smul_const (γ : Torus) {v : ℤ} (h0 : 0 ≤ v) (hv : v < 2 * N) :
    ∑ i : Fin N, (NegacyclicPoly.mono N v • (const γ : TN N)).coeff i = if v < N then γ else -γ := by
  simp only [mono_smul_coeff]
  split_ifs with hN
  · exact sum_aext_const_sub γ h0 hN
  · have : ∀ i : Fin N, aext (const γ : TN N) ((i : ℤ) - v) =
        -aext (const γ : TN N) ((i : ℤ) - (v - N)) := fun i => by
      rw [show (i : ℤ) - v = ((i : ℤ) - (v - N)) - N by ring, aext_sub_N]
    simp only [this, Finset.sum_neg_distrib]
    rw [sum_aext_const_sub γ (by omega) (by omega)]

/-- **Algorithm.** [DM15, Algorithm 2, lines 1–2]: `c = (t^t · a⃗, t^t · b⃗ + u)` with
`t = −(1, …, 1)`, i.e. `(0, u) − ∑_i SampleExtract_i(c)`. -/
noncomputable def dm15MsbExtract (u : Torus) (c : Fin (k + 1) → TN N) : Fin (k * N + 1) → Torus :=
  trivialSample u - ∑ i : Fin N, sampleExtract i c

/-- **Theorem.** The coefficient-sum functional on TRLWE samples (worst case; our bound): a
sample of `μ` with error `≤ η` becomes an LWE sample of `u − ∑_i μ_i` with error `≤ N η`. -/
theorem IsSample.dm15MsbExtract {K : Fin (k * N) → ℤ} {c : Fin (k + 1) → TN N} {μ : TN N}
    {η : ℝ} (h : IsSample (trlweKey K) c μ η) (u : Torus) :
    IsSample K (TFHE.dm15MsbExtract u c) (u - ∑ i : Fin N, μ.coeff i) (N * η) := by
  unfold IsSample at *
  have hph : phase K (TFHE.dm15MsbExtract u c) = u - ∑ i : Fin N, (phase (trlweKey K) c).coeff i := by
    simp only [TFHE.dm15MsbExtract, map_sub, map_sum, phase_trivialSample, phase_sampleExtract]
  rw [hph, show u - ∑ i : Fin N, (phase (trlweKey K) c).coeff i - (u - ∑ i : Fin N, μ.coeff i) =
      -∑ i : Fin N, (phase (trlweKey K) c - μ).coeff i by
    simp only [sub_coeff, Finset.sum_sub_distrib]; abel, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin N, ‖(phase (trlweKey K) c - μ).coeff i‖ ≤ ∑ _i : Fin N, η :=
        Finset.sum_le_sum fun i _ => (norm_coeff_le _ _).trans h
    _ = N * η := by simp

/-- **Theorem.** [DM15, Algorithm 2 lines 1–2, §5.1] on the canonical gadget (worst case; our
bound): if `ACC` is a TGSW sample of `X^v` (`0 ≤ v < 2N`) with error `≤ η`, then
`dm15MsbExtract g_p (ACC_{(k,p)})` is an LWE sample of `2 g_p · msb(v)` (`0` for `v < N`,
`g_p + g_p` otherwise) with error `≤ N η`. -/
theorem IsSample.dm15MsbExtract_acc {K : Fin (k * N) → ℤ} {B ℓ : ℕ} {acc : TGSWSample (TN N) k ℓ}
    {v : ℤ} (h0 : 0 ≤ v) (hv : v < 2 * N) {η : ℝ}
    (hacc : IsTGSW (trlweKey K) (gadget B ℓ) acc (NegacyclicPoly.mono N v) η) (p : Fin ℓ) :
    IsSample K (TFHE.dm15MsbExtract (gadgetVal B p) (acc (Fin.last k, p)))
      (if v < N then 0 else gadgetVal B p + gadgetVal B p) (N * η) := by
  have h := (hacc.row_last p).dm15MsbExtract (gadgetVal B p)
  rw [show (gadget B ℓ p : TN N) = const (gadgetVal B p) from rfl,
    sum_coeff_mono_smul_const _ h0 hv] at h
  convert h using 2
  split_ifs <;> abel

end TFHE

end FheSchemes
