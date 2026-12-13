import FheSchemes.Schemes.TFHE.Variants.RingKeySwitch

/-!
# FINAL: NTRU-based accumulator (NGS)  ([BIPPS22, §4, §5, Algorithm 2])

Bonte–Iliashenko–Park–Pereira–Smart, "FINAL: Faster FHE instantiated with NTRU
and LWE" [BIPPS22]. Their accumulator scheme NGS (§4) has secret `f = 1 + 4f′` and

* scalar ciphertexts `c = g/f + Δ·m ∈ R_Q` (§4.1, `NGS.EncS`),
* vector ciphertexts `𝐜 = 𝐠/f + 𝐠_B·m ∈ R_Q^ℓ` (§4.1, `NGS.EncVec`, gadget `𝐠_B = (B^0, …)`),
* the external product `c ⊡ 𝐜 = g⁻¹(c) · 𝐜` (§4.2),
* the ternary CMux `CMux_i(c_i) = 𝟏 + (X^{c_i} − 1)·bsk_{i,0} + (X^{−c_i} − 1)·bsk_{i,1}` with
  keys chosen by eq. (1) from `f_i ∈ {−1, 0, 1}` (§5), which encrypts `X^{c_i f_i}`,
* the accumulator loop of Algorithm 2 (lines 2–6).

**Reading of the noise.** We work over an abstract `R`-module `M` (as for TFHE) and measure
the noise of `c` as a sample of `μ` by `f · (c − μ)`, i.e. the `g` in `c = g/f + μ`; for a
vector ciphertext by `f · (𝐜 − 𝐠_B v)` ([BIPPS22, Definition 5]). [BIPPS22, Definition 4] uses
`c·f − Δ·m` instead; the two differ by `Δ·m·(f − 1) = 4Δ f′ m`, which Lemma 3 of the paper
accounts for (it vanishes on the torus for `Δ = 1/4`). Our reading makes the plaintext test
vector of Algorithm 2 line 2 a noiseless "sample", as the paper uses it. The paper's analysis is
average-case (variances); the bounds below are our worst-case counterparts.

Not formalized here: the matrix-NTRU base scheme (§3), modulus switching (§4.4) and the
key switching to the base scheme (§4.5).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {ℓ : ℕ}

/-- **Definition.** [BIPPS22, §4.1] scalar NGS ciphertext, worst-case noise reading:
`c = g/f + μ` with `‖g‖ = ‖f · (c − μ)‖ ≤ η`. -/
def IsNtruSample (f : R) (c μ : M) (η : ℝ) : Prop := ‖f • (c - μ)‖ ≤ η

/-- **Definition.** [BIPPS22, §4.1, Definition 5] vector NGS ciphertext of `v ∈ R`:
`𝐜 = 𝐠/f + 𝐠_B v` with `‖f · (𝐜_p − v 𝐠_{B,p})‖ ≤ η` for every `p`. -/
def IsNgsVec (f : R) (g : Fin ℓ → M) (C : Fin ℓ → M) (v : R) (η : ℝ) : Prop :=
  ∀ p, ‖f • (C p - v • g p)‖ ≤ η

theorem IsNtruSample.mono {f : R} {c μ : M} {η θ : ℝ} (h : IsNtruSample f c μ η) (hle : η ≤ θ) :
    IsNtruSample f c μ θ := le_trans h hle

/-- **Theorem.** A plaintext `μ` is a noiseless sample of itself (Algorithm 2, line 2). -/
theorem IsNtruSample.self (f : R) (μ : M) : IsNtruSample f μ μ 0 := by
  simp [IsNtruSample]

/-- **Theorem.** Adding a plaintext (Algorithm 2, line 6) adds it to the message. -/
theorem IsNtruSample.add_const {f : R} {c μ : M} {η : ℝ} (h : IsNtruSample f c μ η) (w : M) :
    IsNtruSample f (c + w) (μ + w) η := by
  unfold IsNtruSample at *; rwa [add_sub_add_right_eq_sub]

/-- **Algorithm.** [BIPPS22, §4.2] external product `c ⊡ 𝐜 = g⁻¹(c) · 𝐜`. -/
def ngsExtProd {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g) (c : M) (C : Fin ℓ → M) : M :=
  ∑ p, D.dec c p • C p

/-- **Theorem.** [BIPPS22, Lemma 4] (worst case; our bound). If `c` is a scalar sample of `μ`
with noise `≤ η` and `𝐜` a vector sample of `v` with noise `≤ η_C`, where `v` acts with operator
norm `≤ L` (`L = 1` for the monomials `±X^k` of the set `𝓜`) and `f` with operator norm `≤ κ_f`,
then `c ⊡ 𝐜` is a scalar sample of `v μ` with noise `≤ ℓ κ η_C + L η + L κ_f ε`
(`ε = 0` for the exact decomposition of the paper). -/
theorem IsNtruSample.ngsExtProd {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g) {f : R} {κf : ℝ}
    (hκf : 0 ≤ κf) (hf : ∀ m : M, ‖f • m‖ ≤ κf * ‖m‖) {c μ : M} {η : ℝ} (hc : IsNtruSample f c μ η)
    {C : Fin ℓ → M} {v : R} {ηC : ℝ} (hC : IsNgsVec f g C v ηC) {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ m : M, ‖v • m‖ ≤ L * ‖m‖) :
    IsNtruSample f (TFHE.ngsExtProd D c C) (v • μ) (ℓ * D.κ * ηC + L * η + L * (κf * D.ε)) := by
  unfold IsNtruSample at *
  set δ : M := (∑ p, D.dec c p • g p) - c with hδ
  have key : f • (TFHE.ngsExtProd D c C - v • μ) =
      ∑ p, D.dec c p • (f • (C p - v • g p)) + v • (f • (c - μ)) + v • (f • δ) := by
    have hC' : ∀ p, C p = (C p - v • g p) + v • g p := fun p => by abel
    have hsum : TFHE.ngsExtProd D c C =
        ∑ p, D.dec c p • (C p - v • g p) + v • (c + δ) := by
      rw [TFHE.ngsExtProd]
      conv_lhs => arg 2; ext p; rw [hC' p, smul_add]
      rw [Finset.sum_add_distrib, hδ, add_sub_cancel, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _
    rw [hsum]
    simp only [smul_add, smul_sub, Finset.smul_sum,
      show ∀ p (x : M), f • D.dec c p • x = D.dec c p • f • x from fun p x => smul_comm _ _ _,
      show ∀ x : M, f • v • x = v • f • x from fun x => smul_comm _ _ _]
    abel
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ p, ‖D.dec c p • (f • (C p - v • g p))‖ ≤ ∑ _p : Fin ℓ, D.κ * ηC :=
          Finset.sum_le_sum fun p _ =>
            (D.norm_dec_smul_le _ _ _).trans (mul_le_mul_of_nonneg_left (hC p) D.κ_nonneg)
      _ = ℓ * D.κ * ηC := by simp; ring
  · exact (hv _).trans (mul_le_mul_of_nonneg_left hc hL)
  · refine (hv _).trans (mul_le_mul_of_nonneg_left ((hf _).trans ?_) hL)
    exact mul_le_mul_of_nonneg_left (D.norm_sum_sub_le c) hκf

/-- **Algorithm.** The ternary CMux of [BIPPS22, §5]:
`CMux_i(c_i) = 𝟏 + (X^{c_i} − 1)·bsk_{i,0} + (X^{−c_i} − 1)·bsk_{i,1}`, where `𝟏 = 𝐠_B` is the
trivial noiseless vector encryption of `1`. -/
def ngsCMux (X : MonoAction R M) (g : Fin ℓ → M) (bsk0 bsk1 : Fin ℓ → M) (c : ℤ) :
    Fin ℓ → M :=
  g + (X.mono c - 1) • bsk0 + (X.mono (-c) - 1) • bsk1

/-- **Definition.** The bootstrapping-key messages of [BIPPS22, eq. (1)]:
`f_i = 1 ↦ (1, 0)`, `f_i = 0 ↦ (0, 0)`, `f_i = −1 ↦ (0, 1)`. -/
def bskMsg0 (fi : ℤ) : ℤ := if fi = 1 then 1 else 0
/-- See `bskMsg0`. -/
def bskMsg1 (fi : ℤ) : ℤ := if fi = -1 then 1 else 0

/-- **Theorem.** [BIPPS22, §5]: `CMux_i(c_i)` is a vector encryption of `X^{c_i f_i}`
(worst case; our bound `2 η_0 + 2 η_1`, cf. the paper's `4 Var(err(bsk))`). -/
theorem IsNgsVec.ngsCMux (X : MonoAction R M) {f : R} {g : Fin ℓ → M} {fi : ℤ}
    (hfi : fi = -1 ∨ fi = 0 ∨ fi = 1) {bsk0 bsk1 : Fin ℓ → M} {η0 η1 : ℝ}
    (h0 : IsNgsVec f g bsk0 (bskMsg0 fi : R) η0) (h1 : IsNgsVec f g bsk1 (bskMsg1 fi : R) η1)
    (c : ℤ) :
    IsNgsVec f g (TFHE.ngsCMux X g bsk0 bsk1 c) (X.mono (c * fi)) (2 * η0 + 2 * η1) := by
  intro p
  set e0 := bsk0 p - (bskMsg0 fi : R) • g p
  set e1 := bsk1 p - (bskMsg1 fi : R) • g p
  have key : TFHE.ngsCMux X g bsk0 bsk1 c p - X.mono (c * fi) • g p =
      (X.mono c - 1) • e0 + (X.mono (-c) - 1) • e1 := by
    simp only [TFHE.ngsCMux, Pi.add_apply, Pi.smul_apply, e0, e1, smul_sub]
    rcases hfi with rfl | rfl | rfl
    · simp only [bskMsg0, bskMsg1, mul_neg_one, show (-1 : ℤ) ≠ 1 by decide, ite_false,
        ite_true, Int.cast_zero, Int.cast_one, zero_smul, one_smul, smul_zero, sub_zero, sub_smul]
      abel
    · simp only [bskMsg0, bskMsg1, mul_zero, X.mono_zero_smul, show (0 : ℤ) ≠ 1 by decide,
        show (0 : ℤ) ≠ -1 by decide, ite_false, Int.cast_zero, zero_smul, smul_zero, sub_zero]
      abel
    · simp only [bskMsg0, bskMsg1, mul_one, show (1 : ℤ) ≠ -1 by decide, ite_false, ite_true,
        Int.cast_zero, Int.cast_one, zero_smul, one_smul, smul_zero, sub_zero, sub_smul]
      abel
  rw [key, smul_add, smul_comm f, smul_comm f]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (X.norm_mono_sub_one_smul_le _ _).trans (by linarith [h0 p])
  · exact (X.norm_mono_sub_one_smul_le _ _).trans (by linarith [h1 p])

/-- **Algorithm.** [BIPPS22, Algorithm 2, lines 2–5]: starting from the plaintext test vector
`acc₀`, `ACC ← ACC ⊡ CMux_i(c_i)` for `i = 0..n−1`. -/
def finalAccumulate (X : MonoAction R M) {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g) {n : ℕ}
    (bsk0 bsk1 : Fin n → Fin ℓ → M) (c : Fin n → ℤ) (acc : M) : M :=
  Fin.foldl n (fun acc i => ngsExtProd D acc (ngsCMux X g (bsk0 i) (bsk1 i) (c i))) acc

/-- **Theorem.** Correctness of the FINAL accumulator ([BIPPS22, §5.1]; worst case, our
bound): with ternary key coefficients `f_i` and keys as in eq. (1) with noise `≤ η_bsk`,
the accumulator moves from `μ` to `X^{∑ c_i f_i} μ` with noise
`≤ η + n (4 ℓ κ η_bsk + κ_f ε)`. -/
theorem IsNtruSample.finalAccumulate (X : MonoAction R M) {g : Fin ℓ → M}
    (D : ScalarDecomp R M ℓ g) {f : R} {κf : ℝ} (hκf : 0 ≤ κf) (hf : ∀ m : M, ‖f • m‖ ≤ κf * ‖m‖)
    {acc μ : M} {η : ℝ} (hacc : IsNtruSample f acc μ η) {n : ℕ} (c : Fin n → ℤ)
    (fs : Fin n → ℤ) (hfs : ∀ i, fs i = -1 ∨ fs i = 0 ∨ fs i = 1)
    {bsk0 bsk1 : Fin n → Fin ℓ → M} {ηb : ℝ}
    (h0 : ∀ i, IsNgsVec f g (bsk0 i) (bskMsg0 (fs i) : R) ηb)
    (h1 : ∀ i, IsNgsVec f g (bsk1 i) (bskMsg1 (fs i) : R) ηb) :
    IsNtruSample f (TFHE.finalAccumulate X D bsk0 bsk1 c acc) (X.mono (∑ i, c i * fs i) • μ)
      (η + n * (ℓ * D.κ * (4 * ηb) + κf * D.ε)) := by
  induction n with
  | zero => simpa [TFHE.finalAccumulate, X.mono_zero_smul] using hacc
  | succ n ih =>
    have ih' := ih (fun i => c i.castSucc) (fun i => fs i.castSucc) (fun i => hfs _)
      (bsk0 := fun i => bsk0 i.castSucc) (bsk1 := fun i => bsk1 i.castSucc)
      (fun i => h0 _) (fun i => h1 _)
    unfold TFHE.finalAccumulate at ih' ⊢
    rw [Fin.foldl_succ_last]
    have hcm := IsNgsVec.ngsCMux X (hfs (Fin.last n)) (h0 (Fin.last n)) (h1 (Fin.last n))
      (c (Fin.last n))
    have key := IsNtruSample.ngsExtProd D hκf hf ih' hcm zero_le_one
      (fun m => by rw [one_mul]; exact X.norm_mono_smul_le _ _)
    rw [X.mono_smul_mono_smul] at key
    convert key using 1
    · rw [Fin.sum_univ_castSucc, add_comm]
    · push_cast; ring

end TFHE

end FheSchemes
