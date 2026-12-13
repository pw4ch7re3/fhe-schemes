import FheSchemes.Schemes.TFHE.BlindRotate
import FheSchemes.Common.Gadget

/-!
# The FHEW Ring-GSW accumulator  ([DM15, §4, §5.1–5.2, Algorithm 1, Fact 9])

Ducas–Micciancio keep the whole accumulator as a Ring-GSW ciphertext
`ACC = [a, a·z + e] + u Y^v G` and add encrypted exponents with the GSW product:

* `Init` (`ACC ← v`): the noiseless `u Y^v G` ([DM15, §5.1]); here `Y^v • H`.
* `Incr` (`ACC ←⁺ C`): decompose `u⁻¹ ACC = ∑ B_g^{i-1} D_i` and set `ACC := [D_1, …, D_dg] · C`
  ([DM15, §5.1]). Row by row this is the external product `C ⊡ ACC_r` of [CGGI20, Def. 3.12],
  which is how we define it (`dm15Incr`).
* Fact 9: `ACC ←⁺ C` turns encryptions of `m` and `m′` into an encryption of `m + m′` with error
  `Y^{m′} e + D · e′` (`IsTGSW.dm15Incr`, worst case).
* Algorithm 1 (Refresh), accumulator part: `ACC ← b + q/4`, then for every `i` and every base-`B_r`
  digit `a_{i,j}` of `−a_i`, `ACC ←⁺ K_{i, a_{i,j}, j}` with `K_{i,c,j} = E(c s_i B_r^j)`
  (`IsTGSW.dm15Accumulate`): the accumulator encrypts `Y^{b + q/4 − ⟨a, s⟩}`.

The invertibility part of the proof of [DM15, Fact 12] (decomposed accumulators `D^{(i)}` stay
invertible, via [DM15, Lemmas 3–4]) is in `Variants/DM15Invertible`, on `R_Q` with `Q = B_g^{d_g}`.
`msbExtract` (Algorithm 2) is in `Variants/DM15MsbExtract`; its key and modulus switching are
those of `TFHE/KeySwitch` and Lemma 5. Our bounds are worst-case; DM15 states subgaussian parameters.
The exponent ring element `Y^v` is the abstract `MonoAction` (for DM15, `Y = X^{2N/q}`).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

theorem MonoAction.mono_smul_mono_smul_pi (X : MonoAction R M) (a b : ℤ) (v : Fin (k + 1) → M) :
    X.mono a • X.mono b • v = X.mono (a + b) • v := by
  funext j; simp [X.mono_smul_mono_smul]

/-- **Algorithm.** `Init` of [DM15, §5.1]: the noiseless accumulator `Y^v · H`. -/
def dm15Init (X : MonoAction R M) (g : Fin ℓ → M) (v : ℤ) : TGSWSample M k ℓ :=
  fun r => X.mono v • gadgetRow g r

theorem IsTGSW.dm15Init (X : MonoAction R M) (s : Fin k → R) (g : Fin ℓ → M) (v : ℤ) :
    IsTGSW s g (TFHE.dm15Init X g v) (X.mono v) 0 := by
  intro r; simp [TFHE.dm15Init, IsSample]

/-- **Algorithm.** `Incr` of [DM15, §5.1]: `ACC := [D_1 … D_dg] · C`, i.e. the external product
`C ⊡ ACC_r` on every row `r` of the accumulator. -/
def dm15Incr (D : GadgetDecomp R M k ℓ g) (acc C : TGSWSample M k ℓ) : TGSWSample M k ℓ :=
  fun r => extProd D C (acc r)

/-- **Theorem.** [DM15, Fact 9] (worst case; our bound): if `ACC` encrypts `Y^m` with error
`≤ η` and `C` encrypts `Y^{m′}` with error `≤ η_C`, then `ACC ←⁺ C` encrypts `Y^{m + m′}` with
error `≤ η + (k+1) ℓ κ η_C + (1 + k κs) ε`. -/
theorem IsTGSW.dm15Incr (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc C : TGSWSample M k ℓ} {m m' : ℤ} {η ηC : ℝ}
    (hacc : IsTGSW s g acc (X.mono m) η) (hC : IsTGSW s g C (X.mono m') ηC) :
    IsTGSW s g (TFHE.dm15Incr D acc C) (X.mono (m' + m))
      (η + ((k + 1) * ℓ * D.κ * ηC + (1 + k * κs) * D.ε)) := by
  intro r
  -- row `r` of `ACC` is a TLWE sample of `Y^m · φ(H_r)`
  have hrow : IsSample s (acc r) (X.mono m • phase s (gadgetRow g r)) η := by
    have := hacc r; unfold IsSample at this ⊢
    rwa [map_sub, map_smul, sub_zero] at this
  have key := IsSample.extProd D hκs hs hC zero_le_one
    (fun w => by rw [one_mul]; exact X.norm_mono_smul_le _ _) hrow
  rw [X.mono_smul_mono_smul] at key
  unfold IsSample at key ⊢
  rw [sub_zero, map_sub, map_smul]
  refine key.trans (le_of_eq ?_)
  ring

/-- **Algorithm.** The accumulator loop of [DM15, Algorithm 1]: for `i = 1..n` and
`j = 0..d_r − 1`, `ACC ←⁺ K_{i, c_{i,j}, j}` where `c_{i,j}` are the base-`B_r` digits of `c_i`
(`c_i ≡ −a_i`, a representative in `[0, B_r^{d_r})` supplied by the caller). -/
def dm15Accumulate (D : GadgetDecomp R M k ℓ g) (Br : ℤ) (dr : ℕ) {n : ℕ} (c : Fin n → ℤ)
    (K : Fin n → ℤ → Fin dr → TGSWSample M k ℓ) (acc : TGSWSample M k ℓ) : TGSWSample M k ℓ :=
  Fin.foldl n (fun acc i =>
    Fin.foldl dr (fun acc j => dm15Incr D acc (K i (Gadget.digit Br 0 (c i) j) j)) acc) acc

/-- Error growth of one `Incr` (our bound). -/
abbrev dm15IncrNoise (D : GadgetDecomp R M k ℓ g) (κs AK : ℝ) : ℝ :=
  (k + 1) * ℓ * D.κ * AK + (1 + k * κs) * D.ε

theorem IsTGSW.dm15Digits (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {Br : ℤ} (hBr : 0 < Br) (c t : ℤ) {AK : ℝ} {dr : ℕ} {K : ℤ → Fin dr → TGSWSample M k ℓ}
    (hK : ∀ v (j : Fin dr), 0 ≤ v → v < Br → IsTGSW s g (K v j) (X.mono (v * t * Br ^ (j : ℕ))) AK)
    {acc : TGSWSample M k ℓ} {m : ℤ} {η : ℝ} (hacc : IsTGSW s g acc (X.mono m) η) :
    IsTGSW s g (Fin.foldl dr (fun acc j => TFHE.dm15Incr D acc (K (Gadget.digit Br 0 c j) j)) acc)
      (X.mono ((∑ j ∈ Finset.range dr, Gadget.digit Br 0 c j * Br ^ j) * t + m))
      (η + dr * dm15IncrNoise D κs AK) := by
  induction dr with
  | zero => simpa using hacc
  | succ dr ih =>
    have ih' := ih (K := fun v j => K v j.castSucc) (fun v j h0 h1 => hK v j.castSucc h0 h1)
    rw [Fin.foldl_succ_last]
    obtain ⟨hd0, hd1⟩ := Gadget.digit_zero_mem Br c hBr dr
    have key := IsTGSW.dm15Incr X D hκs hs ih' (hK _ (Fin.last dr) hd0 hd1)
    simp only [Fin.val_last] at key
    have hm : (∑ j ∈ Finset.range (dr + 1), Gadget.digit Br 0 c j * Br ^ j) * t + m =
        Gadget.digit Br 0 c dr * t * Br ^ dr +
          ((∑ j ∈ Finset.range dr, Gadget.digit Br 0 c j * Br ^ j) * t + m) := by
      rw [Finset.sum_range_succ]; ring
    rw [hm]
    intro r
    exact (key r).mono (le_of_eq (by push_cast; ring))

/-- **Theorem.** Accumulator part of [DM15, Algorithm 1] and Theorem 8 (worst case; our bound):
from `ACC ← v₀` and keys `K_{i,c,j} = E(c s_i B_r^j)` with error `≤ A_K`, using representatives
`0 ≤ c_i < B_r^{d_r}`, the accumulator encrypts `Y^{v₀ + ∑ c_i s_i}` with error
`≤ n d_r ((k+1) ℓ κ A_K + (1 + k κs) ε)`. With `v₀ = b + q/4` and `c_i ≡ −a_i (mod q)` this is
`Y^{b + q/4 − ⟨a, s⟩}`, as in the proof of [DM15, Theorem 8]. -/
theorem IsTGSW.dm15Accumulate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {Br : ℤ} (hBr : 0 < Br) {dr n : ℕ} (c : Fin n → ℤ) (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i < Br ^ dr) (sk : Fin n → ℤ) {AK : ℝ}
    {K : Fin n → ℤ → Fin dr → TGSWSample M k ℓ}
    (hK : ∀ i v (j : Fin dr), 0 ≤ v → v < Br →
      IsTGSW s g (K i v j) (X.mono (v * sk i * Br ^ (j : ℕ))) AK)
    (v₀ : ℤ) :
    IsTGSW s g (TFHE.dm15Accumulate D Br dr c K (TFHE.dm15Init X g v₀))
      (X.mono (v₀ + ∑ i, c i * sk i)) (n * (dr * dm15IncrNoise D κs AK)) := by
  induction n with
  | zero => simpa [TFHE.dm15Accumulate] using IsTGSW.dm15Init X s g v₀
  | succ n ih =>
    have ih' := ih (fun i => c i.castSucc) (fun i => hc0 _) (fun i => hc1 _)
      (fun i => sk i.castSucc) (K := fun i => K i.castSucc) (fun i => hK i.castSucc)
    unfold TFHE.dm15Accumulate at ih' ⊢
    rw [Fin.foldl_succ_last]
    have key := IsTGSW.dm15Digits X D hκs hs hBr (c (Fin.last n)) (sk (Fin.last n))
      (hK (Fin.last n)) ih'
    rw [← Gadget.recompose_exact Br _ hBr dr (hc0 _) (hc1 _)] at key
    have hm : v₀ + ∑ i, c i * sk i =
        c (Fin.last n) * sk (Fin.last n) + (v₀ + ∑ i : Fin n, c i.castSucc * sk i.castSucc) := by
      rw [Fin.sum_univ_castSucc]; ring
    rw [hm]
    intro r
    exact (key r).mono (le_of_eq (by push_cast; ring))

end TFHE

end FheSchemes
