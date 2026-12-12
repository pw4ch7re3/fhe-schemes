import FheSchemes.Schemes.TFHE.BlindRotate

/-!
# GINX blind rotation with subset-sum keys  ([MP21, §3.1, Figure 1, Figure 4])

Micciancio–Polyakov [MP21] describe FHEW and TFHE bootstrapping with one accumulator
(`ACC[v]`, [MP21, Figure 2]) and two update procedures. The GINX/TFHE update
([MP21, Figure 4]) encrypts a secret `t = ∑_{u ∈ U} u · x_u` (`x_u ∈ {0,1}`) as
`E′(t) = {Z_u = RGSW(x_u) | u ∈ U}` and updates

```
Update′(c, {Z_u}):  for u ∈ U:  ACC ← ACC + (X^{u·c} − 1) (ACC ⋄ Z_u)
```

with a single external product per `u`. For `U = {1}` this is the binary-key blind rotation of
[CGGI20, Algorithm 4]; `U = {1, −1}` covers ternary keys ([MP21, §3.1]).

The bootstrapping loop ([MP21, Figure 1]) starts from `ACC ← b` and runs
`ACC ←⁺ c_i · E(s_i)` with `c_i = −a_i`, so the accumulator ends at `X^{b − ⟨a, s⟩}` times the
initial polynomial. (Note the sign convention: [CGGI20, Algorithm 4] rotates by
`X^{−(b − ⟨a, s⟩)}` instead.)

MP21 analyses the noise only through variances (§5). The bounds below are our worst-case
counterparts, proved in the `IsSample` reading of [CGGI20, Definition 3.4]; they are not stated
in MP21.
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}
  {g : Fin ℓ → M}

/-- **Algorithm.** One GINX step ([MP21, Figure 4], loop body):
`ACC ← ACC + (X^m − 1) (ACC ⋄ Z)`, where `ACC ⋄ Z` is the external product `Z ⊡ ACC`
([CGGI20, Definition 3.12]). -/
def ginxStep (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) (m : ℤ) (Z : TGSWSample M k ℓ)
    (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  acc + (X.mono m - 1) • extProd D Z acc

/-- **Theorem.** Correctness of one GINX step (worst case; our bound). If `ACC` is a sample of
`μ` with error `≤ η` and `Z` a TGSW sample of a bit `x` with error `≤ A_Z`, then the step outputs
a sample of `X^{m x} μ` with error `≤ η + 2 ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.ginxStep (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η)
    (m : ℤ) {x : ℤ} (hx : x = 0 ∨ x = 1) {Z : TGSWSample M k ℓ} {AZ : ℝ}
    (hZ : IsTGSW s g Z (x : R) AZ) :
    IsSample s (TFHE.ginxStep X D m Z acc) (X.mono (m * x) • μ)
      (η + 2 * ((k + 1) * ℓ * D.κ * AZ + (1 + k * κs) * D.ε)) := by
  unfold IsSample at *
  have hE := phase_extProd D s Z (x : R) acc
  have h1 := norm_sum_dec_smul_err_le D hZ acc
  have h2 := norm_phase_dec_sub_le D hκs hs acc
  set T1 := ∑ r, D.dec acc r • phase s (Z r - (x : R) • gadgetRow g r)
  set T2 := phase s ((∑ r, D.dec acc r • gadgetRow g r) - acc)
  have hxT2 : ‖(x : R) • T2‖ ≤ ‖T2‖ := by
    rcases hx with rfl | rfl <;> simp
  have key : phase s (TFHE.ginxStep X D m Z acc) - X.mono (m * x) • μ =
      X.mono (m * x) • (phase s acc - μ) + (X.mono m - 1) • (T1 + (x : R) • T2) := by
    rw [TFHE.ginxStep, map_add, map_smul, hE]
    rcases hx with rfl | rfl
    · simp only [mul_zero, X.mono_zero_smul, Int.cast_zero, zero_smul, add_zero]
      abel
    · simp only [mul_one, Int.cast_one, one_smul, sub_smul, smul_add, smul_sub]
      abel
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add ((X.norm_mono_smul_le _ _).trans hacc) ?_)
  refine (X.norm_mono_sub_one_smul_le _ _).trans ?_
  have := norm_add_le T1 ((x : R) • T2)
  nlinarith

/-- **Algorithm.** A sequence of GINX steps with exponents `e_j` and keys `Z_j`. -/
def ginxFold (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {n : ℕ} (e : Fin n → ℤ)
    (Z : Fin n → TGSWSample M k ℓ) (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  Fin.foldl n (fun acc j => ginxStep X D (e j) (Z j) acc) acc

theorem IsSample.ginxFold (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) {n : ℕ}
    (e : Fin n → ℤ) (x : Fin n → ℤ) (hx : ∀ j, x j = 0 ∨ x j = 1)
    {Z : Fin n → TGSWSample M k ℓ} {AZ : ℝ} (hZ : ∀ j, IsTGSW s g (Z j) (x j : R) AZ) :
    IsSample s (TFHE.ginxFold X D e Z acc) (X.mono (∑ j, e j * x j) • μ)
      (η + n * (2 * ((k + 1) * ℓ * D.κ * AZ + (1 + k * κs) * D.ε))) := by
  induction n with
  | zero =>
    simpa [TFHE.ginxFold, X.mono_zero_smul] using hacc
  | succ n ih =>
    have ih' := ih (fun j => e j.castSucc) (fun j => x j.castSucc) (fun j => hx j.castSucc)
      (fun j => hZ j.castSucc)
    unfold TFHE.ginxFold at ih' ⊢
    rw [Fin.foldl_succ_last]
    have key := IsSample.ginxStep X D hκs hs ih' (e (Fin.last n)) (hx (Fin.last n))
      (hZ (Fin.last n))
    rw [X.mono_smul_mono_smul] at key
    convert key using 1
    · rw [Fin.sum_univ_castSucc, add_comm]
    · push_cast; ring

/-- **Algorithm.** GINX accumulation over `n` secrets with subset-sum keys
([MP21, Figure 1] with the update of [MP21, Figure 4]): for `i = 1..n`, for `u ∈ U`,
`ACC ← ACC + (X^{u c_i} − 1) (ACC ⋄ Z_{i,u})`. The pairs `(i, u)` are visited with `i`
outer and `u` inner (`finProdFinEquiv`). -/
def ginxAccumulate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {n r : ℕ}
    (U : Fin r → ℤ) (c : Fin n → ℤ) (Z : Fin n → Fin r → TGSWSample M k ℓ)
    (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  ginxFold X D (fun j => U (finProdFinEquiv.symm j).2 * c (finProdFinEquiv.symm j).1)
    (fun j => Z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) acc

/-- **Theorem.** Correctness of GINX accumulation (worst case; our bound). If the keys are
`Z_{i,u} = RGSW(x_{i,u})` with bits `x_{i,u}` and `t_i = ∑_u u x_{i,u}` ([MP21, §3.1, `E′`]),
the accumulator moves from `μ` to `X^{∑ c_i t_i} μ`, with error
`≤ η + n |U| · 2 ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.ginxAccumulate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) {n r : ℕ}
    (U : Fin r → ℤ) (c : Fin n → ℤ) (t : Fin n → ℤ) (x : Fin n → Fin r → ℤ)
    (hx : ∀ i u, x i u = 0 ∨ x i u = 1) (ht : ∀ i, t i = ∑ u, U u * x i u)
    {Z : Fin n → Fin r → TGSWSample M k ℓ} {AZ : ℝ}
    (hZ : ∀ i u, IsTGSW s g (Z i u) (x i u : R) AZ) :
    IsSample s (TFHE.ginxAccumulate X D U c Z acc) (X.mono (∑ i, c i * t i) • μ)
      (η + (n * r : ℕ) * (2 * ((k + 1) * ℓ * D.κ * AZ + (1 + k * κs) * D.ε))) := by
  have key := IsSample.ginxFold X D hκs hs hacc
    (fun j => U (finProdFinEquiv.symm j).2 * c (finProdFinEquiv.symm j).1)
    (fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun j => hx _ _) (Z := fun j => Z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun j => hZ _ _)
  have hsum : (∑ j, U (finProdFinEquiv.symm j).2 * c (finProdFinEquiv.symm j).1 *
      x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) = ∑ i, c i * t i := by
    rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin n × Fin r => U p.2 * c p.1 * x p.1 p.2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hsum] at key
  exact key

/-- **Theorem.** GINX blind rotation as used in bootstrapping ([MP21, Figure 1, Figure 2,
Figure 4]; worst case, our bound): start from the noiseless accumulator
`Init = (0, X^b · v)` and update with `c_i = −a_i`. The result is a sample of
`X^{b − ∑ a_i t_i} · v` with error `≤ n |U| · 2 ((k+1) ℓ κ A_Z + (1 + k κs) ε)`. -/
theorem IsSample.ginxBlindRotate (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g)
    {s : Fin k → R} {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    (v : M) {n r : ℕ} (U : Fin r → ℤ) (a : Fin n → ℤ) (b : ℤ) (t : Fin n → ℤ)
    (x : Fin n → Fin r → ℤ) (hx : ∀ i u, x i u = 0 ∨ x i u = 1)
    (ht : ∀ i, t i = ∑ u, U u * x i u)
    {Z : Fin n → Fin r → TGSWSample M k ℓ} {AZ : ℝ}
    (hZ : ∀ i u, IsTGSW s g (Z i u) (x i u : R) AZ) :
    IsSample s
      (TFHE.ginxAccumulate X D U (fun i => -a i) Z (trivialSample (X.mono b • v)))
      (X.mono (b - ∑ i, a i * t i) • v)
      ((n * r : ℕ) * (2 * ((k + 1) * ℓ * D.κ * AZ + (1 + k * κs) * D.ε))) := by
  have key := IsSample.ginxAccumulate X D hκs hs (IsSample.trivial s (X.mono b • v)) U
    (fun i => -a i) t x hx ht hZ
  rw [X.mono_smul_mono_smul, zero_add] at key
  convert key using 3
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- **Theorem.** Ternary secrets have subset-sum keys over `U = {1, −1}` ([MP21, §3.1]). -/
theorem ternary_subsetSum (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∃ x : Fin 2 → ℤ, (∀ u, x u = 0 ∨ x u = 1) ∧ t = ∑ u, ![1, -1] u * x u := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨![0, 1], by decide, by simp⟩
  · exact ⟨![0, 0], by decide, by simp⟩
  · exact ⟨![1, 0], by decide, by simp⟩

end TFHE

end FheSchemes
