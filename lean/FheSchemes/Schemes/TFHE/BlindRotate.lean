import FheSchemes.Schemes.TFHE.CMux

/-!
# Blind rotation  ([CGGI20, §4.3, Algorithm 4, Theorem 4.3])

```
Algorithm 4 BlindRotate
Input: a TRLWE sample c of v ∈ T_N[X]; integers a_1, …, a_p, b ∈ ℤ/2Nℤ;
       TRGSW samples C_1, …, C_p of s_1, …, s_p ∈ B
Output: a TRLWE sample of X^{-ρ} · v,  ρ = b - ∑ s_i a_i mod 2N
3: ACC ← X^{-b} • c
4: for i = 1 to p:  ACC ← CMux(C_i, X^{a_i} · ACC, ACC)
6: return ACC
```

The rotation `X^m` (`m ∈ ℤ`) is abstracted as a map `mono : ℤ → R` that acts additively
(`X^a X^b v = X^{a+b} v`), trivially for `m = 0`, and without increasing norms. For
`T_N[X]` this is `NegacyclicPoly.mono N` (see `NegacyclicPoly.mono_smul_mono_smul`,
`mono_zero_smul`, `norm_mono_smul_le`).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

/-- **Definition.** Hypotheses on the monomials `X^m`, `m ∈ ℤ`, acting on `M`. -/
structure MonoAction (R M : Type*) [CommRing R] [SeminormedAddCommGroup M] [Module R M] where
  /-- `m ↦ X^m`. -/
  mono : ℤ → R
  mono_smul_mono_smul : ∀ a b (v : M), mono a • mono b • v = mono (a + b) • v
  mono_zero_smul : ∀ v : M, mono 0 • v = v
  norm_mono_smul_le : ∀ a (v : M), ‖mono a • v‖ ≤ ‖v‖

theorem MonoAction.norm_mono_sub_one_smul_le (X : MonoAction R M) (m : ℤ) (v : M) :
    ‖(X.mono m - 1) • v‖ ≤ 2 * ‖v‖ := by
  rw [sub_smul, one_smul]
  calc ‖X.mono m • v - v‖ ≤ ‖X.mono m • v‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + ‖v‖ := add_le_add (X.norm_mono_smul_le _ _) le_rfl
    _ = 2 * ‖v‖ := by ring

/-- **Algorithm.** [CGGI20, Algorithm 4] (BlindRotate). -/
def blindRotate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {p : ℕ}
    (c : Fin (k + 1) → M) (a : Fin p → ℤ) (b : ℤ) (C : Fin p → TGSWSample M k ℓ) :
    Fin (k + 1) → M :=
  Fin.foldl p (fun acc i => cmux D (C i) (X.mono (a i) • acc) acc) (X.mono (-b) • c)

/-- **Theorem.** [CGGI20, Theorem 4.3] (worst case). Given a TRLWE sample `c` of `v` with error `≤ η` and
TRGSW samples `C_i` of bits `s_i ∈ {0,1}` with errors `≤ A_C`, BlindRotate outputs a sample of
`X^{-ρ} · v`, `ρ = b - ∑ s_i a_i`, with error `≤ η + p ((k+1) ℓ N β A_C + (1 + kN) ε)`. -/
theorem IsSample.blindRotate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {p : ℕ} {c : Fin (k + 1) → M} {v : M} {η : ℝ} (hc : IsSample s c v η)
    (a : Fin p → ℤ) (b : ℤ) (bits : Fin p → ℤ) (hbits : ∀ i, bits i = 0 ∨ bits i = 1)
    {C : Fin p → TGSWSample M k ℓ} {AC : ℝ} (hC : ∀ i, IsTGSW s g (C i) (bits i : R) AC) :
    IsSample s (TFHE.blindRotate X D c a b C)
      (X.mono (-(b - ∑ i, bits i * a i)) • v)
      (η + p * ((k + 1) * ℓ * D.κ * AC + (1 + k * κs) * D.ε)) := by
  induction p with
  | zero =>
    simp only [TFHE.blindRotate, Fin.foldl_zero, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero, CharP.cast_eq_zero, zero_mul, add_zero]
    unfold IsSample at *
    rw [map_smul, ← smul_sub]
    exact (X.norm_mono_smul_le _ _).trans hc
  | succ p ih =>
    have ih' := ih (fun i => a i.castSucc) (fun i => bits i.castSucc)
      (fun i => hbits i.castSucc) (fun i => hC i.castSucc)
    unfold TFHE.blindRotate
    rw [Fin.foldl_succ_last]
    set acc := Fin.foldl p (fun acc i => TFHE.cmux D (C i.castSucc) (X.mono (a i.castSucc) • acc) acc)
      (X.mono (-b) • c)
    set m := X.mono (-(b - ∑ i : Fin p, bits i.castSucc * a i.castSucc)) • v
    have hacc : IsSample s acc m
        (η + p * ((k + 1) * ℓ * D.κ * AC + (1 + k * κs) * D.ε)) := ih'
    have hrot : IsSample s (X.mono (a (Fin.last p)) • acc) (X.mono (a (Fin.last p)) • m)
        (η + p * ((k + 1) * ℓ * D.κ * AC + (1 + k * κs) * D.ε)) := by
      unfold IsSample at *
      rw [map_smul, ← smul_sub]
      exact (X.norm_mono_smul_le _ _).trans hacc
    have hbitR : (bits (Fin.last p) : R) = 0 ∨ (bits (Fin.last p) : R) = 1 := by
      rcases hbits (Fin.last p) with h | h <;> simp [h]
    have key := IsSample.cmux D hκs hs hbitR (hC (Fin.last p)) hrot hacc
    rw [max_self] at key
    convert key using 1
    · -- the message
      rw [Fin.sum_univ_castSucc]
      rcases hbits (Fin.last p) with h | h
      · simp only [h, zero_mul, add_zero, Int.cast_zero, zero_smul, m]
      · simp only [h, one_mul, Int.cast_one, one_smul, m, add_sub_cancel, X.mono_smul_mono_smul]
        congr 1; ring_nf
    · push_cast; ring

end TFHE

end FheSchemes
