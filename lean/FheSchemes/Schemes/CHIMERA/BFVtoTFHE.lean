/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CHIMERA.Slots
import FheSchemes.Schemes.TFHE.KeySwitch

/-!
# Public functional switching B/FV → TFHE  ([BGGJ20, §3.1, Algorithm 1, Proposition 2])

```
Algorithm 1 Public Functional Switching B/FV to TFHE
Input: TRLWE c = (a(X), b(X)) encoding N slots mod p with key K ∈ 𝔹, F ∈ M_N(ℤ),
       KS_{i,j} ∈ TLWE_S(K_i / 2^j), S ∈ 𝔹
1: F' = F · VDM mod p
2: B = F'(b(X))
3: for i ∈ 0 → N − 1: A_i = F'(X^i a(X)); decompose A_i = ∑_j A_{i,j} 2^{−j}
7: return (0, B) − ∑_i ∑_j A_{i,j} · KS_{i,j}
```

This is the functional key switch of [BGGJ20, Theorem 2] ([CGGI20, Algorithm 2]) for the
`ℤ`-linear map `F'` on coefficient vectors; the phase of `(a, b)` under `K = ∑ K_i X^i` has
coefficient vector `b − ∑_i K_i (X^i a)`, which is what makes the `A_i` appear. The switching keys
are TRLWE samples of the constants `K_i / B^{j+1}` (the paper's base `2`, here a base `B` with `t`
unsigned digits per coefficient; the digit polynomials `A_{i,j}` have coefficients in `[0, B)`).

* `bfvToTfhe`, `IsSample.bfvToTfhe` : Algorithm 1 and [BGGJ20, Proposition 2] (worst case; our bound
  `κ η + N/(2B^t) + N t · N(B−1) A_KS`, where `κ` bounds the row `ℓ₁` norms of `F'`, at most
  `N p/2` as in the paper; the variance bound `(Np/2)² Var + α²(ℓN² + N/4)` is its average-case
  analogue).
* `bfvToTfhe_slots` : with `F' ≡ F · VDM (mod p)` and the input message `∑ (u_j/p) X^j` (slots
  `z = VDM u`), the output message is `∑ ((F z)_i / p) X^i`, i.e. `μ' = f(z)/p`.
-/

namespace FheSchemes

namespace CHIMERA

open TFHE Gadget Polynomial Matrix

variable {N : ℕ} [NeZero N]

/-- **Algorithm** ([BGGJ20, Algorithm 1, line 5]). The `j`-th digit polynomial of `v`. -/
noncomputable def digitPoly (B t : ℕ) (v : TN N) (j : Fin t) : ℤ[X] :=
  NegacyclicPoly.ofCoeffs fun m => torusDecomp B 0 t (v.coeff m) j

/-- **Algorithm** ([BGGJ20, Algorithm 1]). -/
noncomputable def bfvToTfhe (B t : ℕ) (F' : Matrix (Fin N) (Fin N) ℤ)
    (KS : Fin N → Fin t → Fin 2 → TN N) (c : Fin 2 → TN N) : Fin 2 → TN N :=
  trivialSample (imap F' (c 1).coeff) -
    ∑ i : Fin N, ∑ j, digitPoly B t (imap F' ((X ^ (i : ℕ) : ℤ[X]) • c 0).coeff) j • KS i j

theorem phase_one (K : Fin 1 → ℤ[X]) (c : Fin 2 → TN N) : phase K c = c 1 - K 0 • c 0 := by
  rw [phase_apply]; simp [Fin.last]

/-- `(∑ K_i X^i) · a` has coefficient vector `∑_i K_i (X^i a)`. -/
theorem coeff_ofCoeffs_smul (Kc : Fin N → ℤ) (a : TN N) :
    (NegacyclicPoly.ofCoeffs Kc • a).coeff = ∑ i : Fin N, Kc i • ((X ^ (i : ℕ) : ℤ[X]) • a).coeff := by
  funext m
  rw [NegacyclicPoly.ofCoeffs_smul, NegacyclicPoly.sum_coeff, Finset.sum_apply]
  simp

/-- **Theorem** ([BGGJ20, Proposition 2], worst case). -/
theorem IsSample.bfvToTfhe (B : ℕ) (hB : 0 < B) (t : ℕ) {Kc : Fin N → ℤ}
    (hKc : ∀ i, Kc i = 0 ∨ Kc i = 1) {S : Fin 1 → ℤ[X]} {F' : Matrix (Fin N) (Fin N) ℤ} {κ : ℝ}
    (hF : RowBound F' κ) {KS : Fin N → Fin t → Fin 2 → TN N} {AKS : ℝ}
    (hKS : ∀ i j, IsSample S (KS i j) (NegacyclicPoly.const (Kc i • gadgetVal B j)) AKS)
    {c : Fin 2 → TN N} {μ : TN N} {η : ℝ}
    (hc : IsSample (fun _ => NegacyclicPoly.ofCoeffs Kc) c μ η) :
    IsSample S (CHIMERA.bfvToTfhe B t F' KS c) (imap F' μ.coeff)
      (κ * η + N * (1 / (2 * (B : ℝ) ^ t)) + N * t * (N * ((B : ℝ) - 1) * AKS)) := by
  set A : Fin N → TN N := fun i => imap F' ((X ^ (i : ℕ) : ℤ[X]) • c 0).coeff
  set d : Fin N → Fin t → ℤ[X] := fun i j => digitPoly B t (A i) j
  set At : Fin N → TN N := fun i =>
    NegacyclicPoly.ofFun fun m => ∑ j, torusDecomp B 0 t ((A i).coeff m) j • gadgetVal B j
  set e : Fin N → Fin t → TN N := fun i j =>
    phase S (KS i j) - NegacyclicPoly.const (Kc i • gadgetVal B j)
  have hconst : ∀ i, ∑ j, d i j • NegacyclicPoly.const (N := N) (Kc i • gadgetVal B j) =
      Kc i • At i := by
    intro i; ext m
    simp only [NegacyclicPoly.sum_coeff, d, digitPoly, NegacyclicPoly.ofCoeffs_smul_const,
      NegacyclicPoly.zsmul_coeff, At, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hph : imap F' (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c).coeff =
      imap F' (c 1).coeff - ∑ i, Kc i • A i := by
    rw [phase_one]
    rw [show (c 1 - NegacyclicPoly.ofCoeffs Kc • c 0).coeff =
        (c 1).coeff - (NegacyclicPoly.ofCoeffs Kc • c 0).coeff from rfl, imap_sub,
      coeff_ofCoeffs_smul, imap_sum]
    simp only [imap_zsmul]
    rfl
  have hid : phase S (CHIMERA.bfvToTfhe B t F' KS c) - imap F' μ.coeff =
      imap F' (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c - μ).coeff +
        ∑ i, Kc i • (A i - At i) - ∑ i, ∑ j, d i j • e i j := by
    have hk : ∀ i j, phase S (KS i j) = e i j + NegacyclicPoly.const (Kc i • gadgetVal B j) :=
      fun i j => (sub_add_cancel _ _).symm
    have hsub : (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c - μ).coeff =
        (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c).coeff - μ.coeff := rfl
    rw [hsub, imap_sub, hph]
    simp only [CHIMERA.bfvToTfhe, map_sub, phase_trivialSample, map_sum, map_smul, hk, smul_add,
      Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib]
    have hc2 : ∀ i : Fin N, ∑ j, digitPoly B t (imap F' ((X ^ (i : ℕ) : ℤ[X]) • c 0).coeff) j •
        NegacyclicPoly.const (N := N) (Kc i • gadgetVal B j) = Kc i • At i := hconst
    simp only [hc2]
    abel
  unfold IsSample
  rw [hid]
  have h0 : ‖imap F' (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c - μ).coeff‖ ≤ κ * η :=
    (norm_imap_le hF _).trans (mul_le_mul_of_nonneg_left hc hF.1)
  have hε : ∀ i, ‖Kc i • (A i - At i)‖ ≤ 1 / (2 * (B : ℝ) ^ t) := by
    intro i
    have hcoeff : ‖A i - At i‖ ≤ 1 / (2 * (B : ℝ) ^ t) := by
      refine NegacyclicPoly.norm_le_of_forall (by positivity) fun m => ?_
      have h1 := torusDecomp_spec B hB 0 t ((A i).coeff m)
      rw [← norm_neg, neg_sub] at h1
      simpa [At] using h1
    rcases hKc i with h | h <;> simp only [h, zero_smul, one_smul, norm_zero]
    · positivity
    · exact hcoeff
  have he : ∀ i j, ‖d i j • e i j‖ ≤ N * ((B : ℝ) - 1) * AKS := by
    intro i j
    have hA : ‖e i j‖ ≤ AKS := hKS i j
    refine (NegacyclicPoly.norm_ofCoeffs_smul_le_of_bound _ (β := (B : ℝ) - 1) (fun m => ?_)
      (e i j)).trans ?_
    · have hd := torusDecomp_zero_mem B hB t ((A i).coeff m) j
      rw [abs_of_nonneg (by exact_mod_cast hd.1)]
      have : torusDecomp B 0 t ((A i).coeff m) j ≤ (B : ℤ) - 1 := by omega
      exact_mod_cast this
    · have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := by
        have : (1 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      exact mul_le_mul_of_nonneg_left hA (mul_nonneg (by positivity) hB1)
  have h1 : ‖∑ i, Kc i • (A i - At i)‖ ≤ N * (1 / (2 * (B : ℝ) ^ t)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Kc i • (A i - At i)‖ ≤ ∑ _i : Fin N, 1 / (2 * (B : ℝ) ^ t) :=
          Finset.sum_le_sum fun i _ => hε i
      _ = _ := by simp
  have h2 : ‖∑ i, ∑ j, d i j • e i j‖ ≤ N * t * (N * ((B : ℝ) - 1) * AKS) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, d i j • e i j‖ ≤ ∑ _i : Fin N, ∑ _j : Fin t, N * ((B : ℝ) - 1) * AKS :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => he i j)
      _ = _ := by simp; ring
  have h3 := norm_add_le (imap F' (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c - μ).coeff)
    (∑ i, Kc i • (A i - At i))
  calc _ ≤ ‖imap F' (phase (fun _ => NegacyclicPoly.ofCoeffs Kc) c - μ).coeff +
          ∑ i, Kc i • (A i - At i)‖ + ‖∑ i, ∑ j, d i j • e i j‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

omit [NeZero N] in
/-- **Theorem** ([BGGJ20, §3.1], message of Algorithm 1). If `F' ≡ F · VDM (mod p)`, the
message `∑ (u_j / p) X^j` (slots `z = VDM u`) becomes `∑ ((F z)_i / p) X^i`. -/
theorem bfvToTfhe_slots {p : ℕ} [NeZero p] (r : Fin N → ZMod p) (F F' : Matrix (Fin N) (Fin N) ℤ)
    (hF' : F'.map (Int.cast : ℤ → ZMod p) = F.map (Int.cast : ℤ → ZMod p) * vdm r)
    (u : Fin N → ZMod p) :
    imap F' (encP p u).coeff = encP p (F.map (Int.cast : ℤ → ZMod p) *ᵥ slots r u) := by
  have := imap_encP (p := p) F' u
  rw [hF', ← Matrix.mulVec_mulVec] at this
  exact this

end CHIMERA

end FheSchemes
