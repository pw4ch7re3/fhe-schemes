import FheSchemes.Schemes.TFHE.BlindRotate
import FheSchemes.Common.Gadget

/-!
# AP (FHEW) blind rotation  ([MP21, §3.1, Figure 1, Figure 3]; [DM15, §4])

The AP/FHEW update ([MP21, Figure 3]) encrypts a secret `t` as
`E(t) = {Z_{j,v} = RGSW(X^{v B_r^j t}) | j < d_r, v ∈ ℤ_{B_r}}` and updates, for `c ∈ ℤ_q`,

```
Update(c, {Z_{j,v}}):  for j = 0 .. d_r − 1:
                          c_j = ⌊c / B_r^j⌋ mod B_r
                          if c_j > 0:  ACC ← ACC ⋄ Z_{j,c_j}
```

`ACC ⋄ Z` is the RLWE × RGSW product, i.e. the external product `Z ⊡ ACC`
([CGGI20, Definition 3.12]). The digits are `Gadget.digit B_r 0 c j`; for `0 ≤ c < B_r^{d_r}`
they recompose `c` (`Gadget.recompose_exact`), so the update multiplies the accumulator by
`X^{c t}`. The bootstrapping loop ([MP21, Figure 1]) runs it with `c_i = −a_i mod q`
(here: any representative in `[0, B_r^{d_r})`, which the caller supplies), starting from the
noiseless `Init = (0, X^b · v)` ([MP21, Figure 2]).

MP21 analyses the noise through variances only; the bounds below are our worst-case
counterparts in the `IsSample` reading of [CGGI20, Definition 3.4].
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

/-- **Algorithm.** [MP21, Figure 3] (Update): multiply the accumulator by `X^{c t}` using the
base-`B_r` digits of `c` and the keys `Z j v = RGSW(X^{v B_r^j t})`. -/
def apUpdate (D : GadgetDecomp R M k ℓ g) (Br : ℤ) (dr : ℕ) (c : ℤ)
    (Z : Fin dr → ℤ → TGSWSample M k ℓ) (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  Fin.foldl dr (fun acc j =>
    if 0 < Gadget.digit Br 0 c j then extProd D (Z j (Gadget.digit Br 0 c j)) acc else acc) acc

/-- Error growth of one AP external product (our bound). -/
abbrev apStepNoise (D : GadgetDecomp R M k ℓ g) (κs AZ : ℝ) : ℝ :=
  (k + 1) * ℓ * D.κ * AZ + (1 + k * κs) * D.ε

theorem apStepNoise_nonneg (D : GadgetDecomp R M k ℓ g) {κs AZ : ℝ} (hκs : 0 ≤ κs)
    (hAZ : 0 ≤ AZ) : 0 ≤ apStepNoise D κs AZ := by
  have := D.κ_nonneg; have := D.ε_nonneg
  unfold apStepNoise; positivity

/-- **Theorem.** The first `dr` digits of the AP update (any `c`): the accumulator moves from
`μ` to `X^{(∑_{j<dr} c_j B_r^j) t} μ` with error `≤ η + dr ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.apUpdate_partial (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η)
    {Br : ℤ} (hBr : 0 < Br) (c t : ℤ) {AZ : ℝ} (hAZ : 0 ≤ AZ) {dr : ℕ}
    {Z : Fin dr → ℤ → TGSWSample M k ℓ}
    (hZ : ∀ j v, 0 < v → v < Br → IsTGSW s g (Z j v) (X.mono (v * Br ^ (j : ℕ) * t)) AZ) :
    IsSample s (TFHE.apUpdate D Br dr c Z acc)
      (X.mono ((∑ j ∈ Finset.range dr, Gadget.digit Br 0 c j * Br ^ j) * t) • μ)
      (η + dr * apStepNoise D κs AZ) := by
  induction dr with
  | zero => simpa [TFHE.apUpdate, X.mono_zero_smul] using hacc
  | succ dr ih =>
    have ih' := ih (Z := fun j => Z j.castSucc) (fun j v h0 h1 => hZ j.castSucc v h0 h1)
    unfold TFHE.apUpdate at ih' ⊢
    rw [Fin.foldl_succ_last]
    have hA := ih'
    have hN := apStepNoise_nonneg D hκs hAZ
    simp only [Fin.val_last, Fin.coe_castSucc]
    rw [Finset.sum_range_succ]
    obtain ⟨hd0, hd1⟩ := Gadget.digit_zero_mem Br c hBr dr
    by_cases hpos : 0 < Gadget.digit Br 0 c dr
    · rw [if_pos hpos]
      have key := IsSample.extProd D hκs hs (hZ (Fin.last dr) _ hpos hd1) zero_le_one
        (fun m => by rw [one_mul]; exact X.norm_mono_smul_le _ _) hA
      rw [X.mono_smul_mono_smul] at key
      simp only [Fin.val_last] at key
      convert key using 1
      · congr 2; ring
      · push_cast; unfold apStepNoise; ring
    · rw [if_neg hpos]
      have h0 : Gadget.digit Br 0 c dr = 0 := by omega
      rw [h0, zero_mul, add_zero]
      exact hA.mono (by push_cast; nlinarith)

/-- **Theorem.** Correctness of the AP update [MP21, Figure 3] (worst case; our bound): for
`0 ≤ c < B_r^{d_r}` the accumulator moves from `μ` to `X^{c t} μ`, with error
`≤ η + d_r ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.apUpdate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η)
    {Br : ℤ} (hBr : 0 < Br) {dr : ℕ} {c : ℤ} (hc0 : 0 ≤ c) (hc1 : c < Br ^ dr) (t : ℤ)
    {AZ : ℝ} (hAZ : 0 ≤ AZ) {Z : Fin dr → ℤ → TGSWSample M k ℓ}
    (hZ : ∀ j v, 0 < v → v < Br → IsTGSW s g (Z j v) (X.mono (v * Br ^ (j : ℕ) * t)) AZ) :
    IsSample s (TFHE.apUpdate D Br dr c Z acc) (X.mono (c * t) • μ)
      (η + dr * apStepNoise D κs AZ) := by
  have key := IsSample.apUpdate_partial X D hκs hs hacc hBr c t hAZ hZ
  rwa [← Gadget.recompose_exact Br c hBr dr hc0 hc1] at key

/-- **Algorithm.** AP accumulation over `n` secrets ([MP21, Figure 1] with [MP21, Figure 3]):
`ACC ←⁺ c_i · E(t_i)` for `i = 1..n`. -/
def apAccumulate (D : GadgetDecomp R M k ℓ g) (Br : ℤ) (dr : ℕ) {n : ℕ} (c : Fin n → ℤ)
    (Z : Fin n → Fin dr → ℤ → TGSWSample M k ℓ) (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  Fin.foldl n (fun acc i => apUpdate D Br dr (c i) (Z i) acc) acc

/-- **Theorem.** Correctness of AP accumulation (worst case; our bound): with representatives
`0 ≤ c_i < B_r^{d_r}`, the accumulator moves from `μ` to `X^{∑ c_i t_i} μ` with error
`≤ η + n d_r ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.apAccumulate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η)
    {Br : ℤ} (hBr : 0 < Br) {dr n : ℕ} (c : Fin n → ℤ) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i < Br ^ dr) (t : Fin n → ℤ) {AZ : ℝ} (hAZ : 0 ≤ AZ)
    {Z : Fin n → Fin dr → ℤ → TGSWSample M k ℓ}
    (hZ : ∀ i j v, 0 < v → v < Br →
      IsTGSW s g (Z i j v) (X.mono (v * Br ^ (j : ℕ) * t i)) AZ) :
    IsSample s (TFHE.apAccumulate D Br dr c Z acc) (X.mono (∑ i, c i * t i) • μ)
      (η + n * (dr * apStepNoise D κs AZ)) := by
  induction n with
  | zero => simpa [TFHE.apAccumulate, X.mono_zero_smul] using hacc
  | succ n ih =>
    have ih' := ih (fun i => c i.castSucc) (fun i => hc0 _) (fun i => hc1 _)
      (fun i => t i.castSucc) (Z := fun i => Z i.castSucc) (fun i => hZ i.castSucc)
    unfold TFHE.apAccumulate at ih' ⊢
    rw [Fin.foldl_succ_last]
    have key := IsSample.apUpdate X D hκs hs ih' hBr (hc0 (Fin.last n)) (hc1 (Fin.last n))
      (t (Fin.last n)) hAZ (hZ (Fin.last n))
    rw [X.mono_smul_mono_smul] at key
    convert key using 1
    · rw [Fin.sum_univ_castSucc, add_comm]
    · push_cast; ring

/-- **Theorem.** AP blind rotation as used in bootstrapping ([MP21, Figure 1, Figure 2,
Figure 3]; worst case, our bound): from `Init = (0, X^b · v)` and representatives
`c_i ≡ −a_i`, the result is a sample of `X^{b + ∑ c_i t_i} · v` with error
`≤ n d_r ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. When `X^{2N} = 1` acts trivially and
`c_i ≡ −a_i (mod 2N)`, this is `X^{b − ⟨a, t⟩} · v`. -/
theorem IsSample.apBlindRotate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    (v : M) (b : ℤ) {Br : ℤ} (hBr : 0 < Br) {dr n : ℕ} (c : Fin n → ℤ) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i < Br ^ dr) (t : Fin n → ℤ) {AZ : ℝ} (hAZ : 0 ≤ AZ)
    {Z : Fin n → Fin dr → ℤ → TGSWSample M k ℓ}
    (hZ : ∀ i j v, 0 < v → v < Br →
      IsTGSW s g (Z i j v) (X.mono (v * Br ^ (j : ℕ) * t i)) AZ) :
    IsSample s (TFHE.apAccumulate D Br dr c Z (trivialSample (X.mono b • v)))
      (X.mono (b + ∑ i, c i * t i) • v) (n * (dr * apStepNoise D κs AZ)) := by
  have key := IsSample.apAccumulate X D hκs hs (IsSample.trivial s (X.mono b • v)) hBr c hc0
    hc1 t hAZ hZ
  rwa [X.mono_smul_mono_smul, zero_add, add_comm (∑ i, c i * t i)] at key

end TFHE

end FheSchemes
