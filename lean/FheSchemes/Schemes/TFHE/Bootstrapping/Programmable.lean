import FheSchemes.Schemes.TFHE.Bootstrapping.GateBootstrapping

/-!
# Programmable bootstrapping  ([CJP21, §4.1–4.2, Appendix B, Remark 1])

Chillotti–Joye–Paillier observe that the test polynomial `𝓋` of the TFHE bootstrapping
([CGGI20, Algorithm 9 line 3]) may be any look-up table: with `v_i = T[i]`, blind rotation by
`μ̃* = b̃ − ∑ s_j ã_j` (CJP21 Appendix B.1, Algorithm 1) followed by sample extraction (B.2)
returns a sample of the constant coefficient of `X^{−μ̃*} · 𝓋`, i.e. `T[μ̃*]` for
`0 ≤ μ̃* < N`, and `−T[μ̃* − N]` for `N ≤ μ̃* < 2N` (negacyclic extension, Remark 1). Key
switching (B.3) brings the result back to the input key.

* `lutPoly T` : the test polynomial `𝓋 = ∑ T[i] X^i` ([CJP21, §4.2]).
* `pbs`, `IsSample.pbs` : blind rotation of `(0, 𝓋)` and sample extraction; the output encrypts
  `aext 𝓋 μ̃*` (the `2N`-antiperiodic extension of the coefficients) with the bootstrapping error
  of [CGGI20, Theorem 6.2]. No restriction on `𝓋`.
* `aext_lutPoly_of_lt` : `aext 𝓋 z = T[z mod 2N]` when `z mod 2N < N`.
* `IsSample.pbs_of_window` : [CJP21, §4.2] "up to the drift": if every integer `z` with
  `‖z/(2N) − μ‖ < ρ` gives `aext 𝓋 z = y` (the table is constant, equal to `y`, on the window
  around the plaintext `μ`) and `‖φ_K(c) − μ‖ < ρ − (n+1)/(4N)` (input error plus drift
  `(n+1)/(4N)`, [CGGI20, eq. (2)]), the output encrypts `y`.
* `pbsKS`, `IsSample.pbsKS_of_window` : followed by key switching (B.3).

Remark (checked against the text): with the encoding of [CJP21, §3.1] (`μ = (q/p) m`, one
padding bit) and `v_i = T[i] = Encode′ ∘ f ∘ Decode ∘ Upper(q i / 2N)`, the window around
`m = 0` contains negative `μ̃*`, where the rotation reads `−v_{N + μ̃*}` (the entry for the
padding-bit value `q/2`), not `v_0`. The window hypothesis of `IsSample.pbs_of_window` makes the
requirement explicit: it holds for `m = 0` only if the table is negacyclic there (Remark 1) or the
plaintexts are offset into `(0, 1/2)`. Our bounds are worst-case; CJP21 give no noise analysis
beyond "a careful choice of the parameters".
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Torus

variable {n N kbar ℓ : ℕ} [NeZero N] {g : Fin ℓ → TN N}

/-- **Definition.** [CJP21, §4.2]: the test polynomial `𝓋 = v_0 + ⋯ + v_{N−1} X^{N−1}` with
`v_i = T[i]`. -/
def lutPoly (T : Fin N → Torus) : TN N := ofFun T

/-- **Algorithm.** [CJP21, §4.1, Appendix B.1–B.2] programmable bootstrapping (without key
switching): `ACC ← BlindRotate((0, 𝓋), ã, b̃, bsk)`, return `SampleExtract(ACC)`. -/
noncomputable def pbs (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (c : Fin (n + 1) → Torus) :
    Fin (kbar * N + 1) → Torus :=
  let bt := roundScale (2 * N) (c (Fin.last n))
  let at_ : Fin n → ℤ := fun i => roundScale (2 * N) (c i.castSucc)
  sampleExtract 0 (blindRotate (monoAction N) D (trivialSample v) at_ bt BK)

/-- **Theorem.** [CJP21, §4.1–4.2] (worst case; our bound): the output of `pbs` encrypts the
constant coefficient of `X^{−μ̃*} 𝓋`, i.e. `aext 𝓋 μ̃*` with `μ̃* = b̃ − ∑ K_i ã_i`, with the error
`n ((k̄+1) ℓ̄ κ A_BK + (1 + k̄ N̄) ε̄)` of [CGGI20, Theorem 6.2]. -/
theorem IsSample.pbs (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (c : Fin (n + 1) → Torus) :
    IsSample Kbar (TFHE.pbs D v BK c) (aext v (roundedPhase N K c)) (bootstrapNoise D n ABK) := by
  have hBR := IsSample.blindRotate (monoAction N) D (s := trlweKey Kbar) (κs := N)
    (by positivity) (norm_trlweKey_smul_le Kbar hKbar) (IsSample.trivial _ v)
    (fun i => roundScale (2 * N) (c i.castSucc)) (roundScale (2 * N) (c (Fin.last n))) K hK hBK
  have hSE := hBR.sampleExtract 0
  have hmsg : ((monoAction N).mono (-(roundScale (2 * N) (c (Fin.last n)) -
      ∑ i, K i * roundScale (2 * N) (c i.castSucc))) • v).coeff 0 =
      aext v (roundedPhase N K c) := by
    change (NegacyclicPoly.mono N _ • v).coeff 0 = _
    rw [mono_smul_coeff]
    simp [roundedPhase]
  rw [hmsg] at hSE
  refine hSE.mono (le_of_eq ?_)
  simp [bootstrapNoise]

/-- **Theorem.** `aext 𝓋 z = T[z mod 2N]` when `0 ≤ z mod 2N < N`. -/
theorem aext_lutPoly_of_lt (T : Fin N → Torus) {z : ℤ} (i : Fin N)
    (hz : z % (2 * N) = i) : aext (lutPoly T) z = T i := by
  have hN : (0 : ℤ) < 2 * N := by have := N_pos (N := N); omega
  have : z = (i : ℤ) + 2 * N * (z / (2 * N)) := by
    have := Int.emod_add_mul_ediv z (2 * N); rw [hz] at this; linarith
  rw [this, aext_add_two_mul, aext_of_mem]
  rfl

/-- **Theorem.** [CJP21, §4.2] (worst case; our bound): if the extended table equals `y` on the
window `{z : ‖z/(2N) − μ‖ < ρ}` and the input phase is within `ρ − (n+1)/(4N)` of `μ`, then
`pbs` outputs a sample of `y`. -/
theorem IsSample.pbs_of_window (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK)
    {μ y : Torus} {ρ : ℝ}
    (hT : ∀ z : ℤ, ‖(((z : ℝ) / (2 * N) : ℝ) : Torus) - μ‖ < ρ → aext v z = y)
    {c : Fin (n + 1) → Torus} (hc : ‖phase K c - μ‖ < ρ - (n + 1) / (4 * N)) :
    IsSample Kbar (TFHE.pbs D v BK c) y (bootstrapNoise D n ABK) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := norm_phase_sub_roundedPhase_le hN0 K hK c
  have hz : ‖(((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus) - μ‖ < ρ := by
    calc ‖(((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus) - μ‖
        = ‖(phase K c - μ) - (phase K c - (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus))‖ := by
          congr 1; abel
      _ ≤ ‖phase K c - μ‖ + ‖phase K c - (((roundedPhase N K c : ℝ) / (2 * N) : ℝ) : Torus)‖ :=
          norm_sub_le _ _
      _ < ρ := by linarith
  have key := IsSample.pbs D v hK hKbar hBK c
  rwa [hT _ hz] at key

/-- **Algorithm.** [CJP21, §4.1, Appendix B.3]: programmable bootstrapping followed by key
switching back to the input key. -/
noncomputable def pbsKS (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (B t : ℕ)
    (KS : Fin (kbar * N) → Fin t → Fin (n + 1) → Torus) (c : Fin (n + 1) → Torus) :
    Fin (n + 1) → Torus :=
  keySwitch B t KS (TFHE.pbs D v BK c)

/-- **Theorem.** [CJP21, §4.2] with key switching (worst case; our bound): the output is a sample
of `y` under the input key, adding the key-switching error of [CGGI20, Theorem 4.1]. -/
theorem IsSample.pbsKS_of_window (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK)
    (B : ℕ) (hB : 0 < B) (t : ℕ) {KS : Fin (kbar * N) → Fin t → Fin (n + 1) → Torus}
    {AKS : ℝ} (hKS : ∀ i j, IsSample K (KS i j) (Kbar i • Gadget.gadgetVal B j) AKS)
    {μ y : Torus} {ρ : ℝ}
    (hT : ∀ z : ℤ, ‖(((z : ℝ) / (2 * N) : ℝ) : Torus) - μ‖ < ρ → aext v z = y)
    {c : Fin (n + 1) → Torus} (hc : ‖phase K c - μ‖ < ρ - (n + 1) / (4 * N)) :
    IsSample K (TFHE.pbsKS D v BK B t KS c) y
      (bootstrapNoise D n ABK + (kbar * N : ℕ) * (1 / (2 * (B : ℝ) ^ t)) +
        (kbar * N : ℕ) * t * ((B : ℝ) - 1) * AKS) :=
  (IsSample.pbs_of_window D v hK hKbar hBK hT hc).keySwitch B hB t hKbar hKS

end TFHE

end FheSchemes
