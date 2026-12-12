import FheSchemes.Schemes.TFHE.BlindRotate

/-!
# Scalar gadget decomposition, BV key switching and automorphisms  ([LMKCDEY23, §2.1])

Building blocks for the automorphism-based blind rotation of [LMKCDEY23] (and, for the
scalar decomposition, for the NTRU accumulator of [BIPPS22, §2.3, §4.2]).

* `ScalarDecomp` : a gadget decomposition `g⁻¹ : M → R^ℓ` of a single element
  ([BIPPS22, §2.3]; [LMKCDEY23, §2.1] `⊙`), with operator bound `κ` and precision `ε`
  (`ε = 0` for the exact integer decomposition of the papers, `ε = 1/(2B^ℓ)` on the torus).
* `ringKeySwitch` : BV key switching [LMKCDEY23, §2.1] ("Key Switching in RLWE"):
  `KeySwitch_{z₁→z₂}((a, b), ksk) = a ⊙ RLWE′_{z₂}(z₁) + (0, b)`.
* `AutAction`, `autoMap`, `autoKS` : the automorphisms `ψ_t : a(X) ↦ a(X^t)` and
  `Auto_t` [LMKCDEY23, §2.1] ("Automorphisms in RLWE"): apply `ψ_t` coefficient-wise, which
  maps a sample under `z` to a sample under `ψ_t(z)` without new error, then key switch back
  to `z` with `ak_t = RLWE′_z(ψ_t(z))`.

Our phase convention is `φ_s(a, b) = b − ⟨s, a⟩` ([CGGI20]); LMKCDEY23 writes
`b = −a z + m + e`, so their `+` in key switching is our `−`. The worst-case bounds are ours;
LMKCDEY23 gives variances.
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ : ℕ}

/-- **Definition.** A scalar gadget decomposition `g⁻¹ : M → R^ℓ` for the gadget
`g = (g_0, …, g_{ℓ-1}) ∈ M^ℓ` ([BIPPS22, §2.3]; the `⊙` product of [LMKCDEY23, §2.1]):
every digit acts with operator norm `≤ κ` and `‖⟨g⁻¹(x), g⟩ − x‖ ≤ ε`. -/
structure ScalarDecomp (R M : Type*) [CommRing R] [SeminormedAddCommGroup M] [Module R M]
    (ℓ : ℕ) (g : Fin ℓ → M) where
  /-- The decomposition `g⁻¹`. -/
  dec : M → Fin ℓ → R
  κ : ℝ
  ε : ℝ
  κ_nonneg : 0 ≤ κ
  norm_dec_smul_le : ∀ x p (m : M), ‖dec x p • m‖ ≤ κ * ‖m‖
  norm_sum_sub_le : ∀ x, ‖(∑ p, dec x p • g p) - x‖ ≤ ε

theorem ScalarDecomp.ε_nonneg {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g) : 0 ≤ D.ε :=
  (norm_nonneg _).trans (D.norm_sum_sub_le 0)

/-- **Algorithm.** BV key switching [LMKCDEY23, §2.1]: from a sample `(a, b)` under the old
key `s′` and a key-switching key `ksk_{i,p} ≈ RLWE_s(s′_i · g_p)`, output
`(0, b) − ∑_i a_i ⊙ ksk_i = (0, b) − ∑_i ∑_p g⁻¹(a_i)_p · ksk_{i,p}`. -/
def ringKeySwitch {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g)
    (ksk : Fin k → Fin ℓ → Fin (k + 1) → M) (c : Fin (k + 1) → M) : Fin (k + 1) → M :=
  trivialSample (c (Fin.last k)) - ∑ i, ∑ p, D.dec (c i.castSucc) p • ksk i p

/-- **Theorem.** Correctness of BV key switching (worst case; our bound, cf. the error
statement "equal to the error of `R ⊙ RLWE′`" in [LMKCDEY23, §2.1]). -/
theorem IsSample.ringKeySwitch {g : Fin ℓ → M} (D : ScalarDecomp R M ℓ g) {s s' : Fin k → R}
    {κs' : ℝ} (hκs' : 0 ≤ κs') (hs' : ∀ i (m : M), ‖s' i • m‖ ≤ κs' * ‖m‖)
    {c : Fin (k + 1) → M} {μ : M} {η : ℝ} (hc : IsSample s' c μ η)
    {ksk : Fin k → Fin ℓ → Fin (k + 1) → M} {Aks : ℝ}
    (hksk : ∀ i p, IsSample s (ksk i p) (s' i • g p) Aks) :
    IsSample s (TFHE.ringKeySwitch D ksk c) μ
      (η + k * ℓ * D.κ * Aks + k * κs' * D.ε) := by
  unfold IsSample at *
  set δ : Fin k → M := fun i => (∑ p, D.dec (c i.castSucc) p • g p) - c i.castSucc with hδ
  set e : Fin k → Fin ℓ → M := fun i p => phase s (ksk i p) - s' i • g p with he
  have h1 : ∀ i, ∑ p, D.dec (c i.castSucc) p • phase s (ksk i p) =
      s' i • (c i.castSucc + δ i) + ∑ p, D.dec (c i.castSucc) p • e i p := by
    intro i
    have : c i.castSucc + δ i = ∑ p, D.dec (c i.castSucc) p • g p := by
      simp only [hδ]; abel
    rw [this, Finset.smul_sum]
    simp only [he, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun p _ => smul_comm (D.dec (c i.castSucc) p) (s' i) (g p))]
    abel
  have key : phase s (TFHE.ringKeySwitch D ksk c) - μ =
      (phase s' c - μ) - ∑ i, s' i • δ i - ∑ i, ∑ p, D.dec (c i.castSucc) p • e i p := by
    rw [TFHE.ringKeySwitch, map_sub, phase_trivialSample, map_sum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), phase_apply s' c]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  have hA : ‖∑ i, ∑ p, D.dec (c i.castSucc) p • e i p‖ ≤ k * ℓ * D.κ * Aks := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ p, D.dec (c i.castSucc) p • e i p‖
        ≤ ∑ _i : Fin k, ∑ _p : Fin ℓ, D.κ * Aks := Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
            (D.norm_dec_smul_le _ _ _).trans (mul_le_mul_of_nonneg_left (hksk i p) D.κ_nonneg))
      _ = k * ℓ * D.κ * Aks := by simp; ring
  have hB : ‖∑ i, s' i • δ i‖ ≤ k * κs' * D.ε := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖s' i • δ i‖ ≤ ∑ _i : Fin k, κs' * D.ε := Finset.sum_le_sum fun i _ =>
          (hs' i _).trans (mul_le_mul_of_nonneg_left (D.norm_sum_sub_le _) hκs')
      _ = k * κs' * D.ε := by simp; ring
  calc ‖phase s' c - μ - ∑ i, s' i • δ i - ∑ i, ∑ p, D.dec (c i.castSucc) p • e i p‖
      ≤ ‖phase s' c - μ‖ + ‖∑ i, s' i • δ i‖ + ‖∑ i, ∑ p, D.dec (c i.castSucc) p • e i p‖ := by
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- **Definition.** Automorphisms `ψ_t` acting on `R` (ring automorphisms) and on `M`,
compatibly with the scalar action and without increasing norms ([LMKCDEY23, §2.1]:
"`ψ_t` is a permutation on the coefficients … a norm-preserving map"). For
`R = ℤ[X]/(X^N+1)` these are `a(X) ↦ a(X^t)`, `t ∈ ℤ_{2N}^*`. -/
structure AutAction (R M : Type*) [CommRing R] [SeminormedAddCommGroup M] [Module R M] where
  /-- The admissible exponents (`t ∈ ℤ_{2N}^*`, i.e. `t` odd when `N` is a power of two). -/
  Adm : ℤ → Prop
  σ : ℤ → R →+* R
  τ : ℤ → M →+ M
  τ_smul : ∀ t, Adm t → ∀ (r : R) (m : M), τ t (r • m) = σ t r • τ t m
  norm_τ_le : ∀ t (m : M), ‖τ t m‖ ≤ ‖m‖

/-- **Algorithm.** `ψ_t` applied to every component of a sample. -/
def autoMap (A : AutAction R M) (t : ℤ) (c : Fin (k + 1) → M) : Fin (k + 1) → M :=
  fun j => A.τ t (c j)

theorem phase_autoMap (A : AutAction R M) {t : ℤ} (ht : A.Adm t) (s : Fin k → R)
    (c : Fin (k + 1) → M) :
    phase (fun i => A.σ t (s i)) (autoMap A t c) = A.τ t (phase s c) := by
  simp [phase_apply, autoMap, map_sub, map_sum, A.τ_smul t ht]

/-- **Theorem.** `ψ_t` maps a sample of `μ` under `s` to a sample of `ψ_t(μ)` under `ψ_t(s)`
with no new error ([LMKCDEY23, §2.1]). -/
theorem IsSample.autoMap (A : AutAction R M) {t : ℤ} (ht : A.Adm t) {s : Fin k → R} {c : Fin (k + 1) → M}
    {μ : M} {η : ℝ} (hc : IsSample s c μ η) :
    IsSample (fun i => A.σ t (s i)) (TFHE.autoMap A t c) (A.τ t μ) η := by
  unfold IsSample at *
  rw [phase_autoMap A ht, ← map_sub]
  exact (A.norm_τ_le _ _).trans hc

/-- **Algorithm.** `Auto_t(c, ak_t)` [LMKCDEY23, §2.1]: `ψ_t`, then key switching from
`ψ_t(z)` back to `z` with `ak_t ≈ RLWE′_z(ψ_t(z))`. -/
def autoKS {g : Fin ℓ → M} (A : AutAction R M) (D : ScalarDecomp R M ℓ g) (t : ℤ)
    (ak : Fin k → Fin ℓ → Fin (k + 1) → M) (c : Fin (k + 1) → M) : Fin (k + 1) → M :=
  ringKeySwitch D ak (autoMap A t c)

/-- **Theorem.** Correctness of `Auto_t` (worst case; our bound). -/
theorem IsSample.autoKS {g : Fin ℓ → M} (A : AutAction R M) (D : ScalarDecomp R M ℓ g)
    {t : ℤ} (ht : A.Adm t) {s : Fin k → R} {κs' : ℝ} (hκs' : 0 ≤ κs')
    (hsσ : ∀ i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖)
    {c : Fin (k + 1) → M} {μ : M} {η : ℝ} (hc : IsSample s c μ η)
    {ak : Fin k → Fin ℓ → Fin (k + 1) → M} {Aak : ℝ}
    (hak : ∀ i p, IsSample s (ak i p) (A.σ t (s i) • g p) Aak) :
    IsSample s (TFHE.autoKS A D t ak c) (A.τ t μ)
      (η + k * ℓ * D.κ * Aak + k * κs' * D.ε) :=
  IsSample.ringKeySwitch D (s' := fun i => A.σ t (s i)) hκs' hsσ (hc.autoMap A ht) hak

end TFHE

end FheSchemes
