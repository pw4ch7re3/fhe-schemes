import FheSchemes.Schemes.TFHE.Variants.FINAL

/-!
# FINAL: matrix-NTRU base scheme and NGS → MNTRU key switching  ([BIPPS22, §3, §4.5])

* `IsMntru` : [BIPPS22, §3] a base ciphertext `c = (g + Δ·(m, 0)) · F⁻¹`, read as
  `‖(c · F) − (μ, 0, …, 0)‖∞ ≤ η` (worst case); decryption uses `c · col₀(F)`.
* `mntruNand`, `IsMntru.nand` : `MNTRU.Nand(c₀, c₁, evk) = evk − c₀ − c₁` ([BIPPS22, §3]).
* `ntruToMntru`, `IsMntru.ntruToMntru` : [BIPPS22, §4.5, Lemma 7] key switching
  `KeySwitch(c, ksk) = y · ksk` with `y = (g⁻¹(c₀), …, g⁻¹(c_{N−1}))` and
  `ksk ≈ (G + P · Φ(f) · E) · F⁻¹`. The key-switching key row `(i, p)` encrypts
  `g_p · Φ(f)_{i,0}`, where `Φ(f)_{i,0} = w_i` is the constant coefficient of `X^i · f`; the
  identity `(f · c)₀ = ∑_i w_i c_i` is a hypothesis here and is proved for `T_N[X]` in
  `Variants/FINALCanonical`.
* `smul_eq_self_of_four` : with `f = 1 + 4f′` and `4μ = 0` (messages `Δ m`, `Δ = 1/4` on the
  torus), `f · μ = μ` ([BIPPS22, Lemma 3, Lemma 7], the `4ε₀ f′ μ` term).

Everything is over an abstract `ℤ`-module `T` (the torus in our reading of `ℤ_q`); the bounds
are our worst-case counterparts of the paper's variances. The decryption rounding of Lemma 2 over `ℤ_q`
is in `Variants/FINALDec`.
-/

namespace FheSchemes

namespace TFHE

variable {T : Type*} [SeminormedAddCommGroup T] {n : ℕ}

/-- **Definition.** `c · F` for `c ∈ T^{n+1}` and an integer matrix `F`. -/
def vecMulZ (c : Fin (n + 1) → T) (F : Fin (n + 1) → Fin (n + 1) → ℤ) : Fin (n + 1) → T :=
  fun j => ∑ i, F i j • c i

theorem vecMulZ_sub (c d : Fin (n + 1) → T) (F : Fin (n + 1) → Fin (n + 1) → ℤ) :
    vecMulZ (c - d) F = vecMulZ c F - vecMulZ d F := by
  funext j; simp [vecMulZ, smul_sub, Finset.sum_sub_distrib]

theorem vecMulZ_sum {ι : Type*} (s : Finset ι) (c : ι → Fin (n + 1) → T)
    (F : Fin (n + 1) → Fin (n + 1) → ℤ) :
    vecMulZ (∑ x ∈ s, c x) F = ∑ x ∈ s, vecMulZ (c x) F := by
  funext j; simp only [vecMulZ, Finset.sum_apply, Finset.smul_sum]; rw [Finset.sum_comm]

theorem vecMulZ_zsmul (a : ℤ) (c : Fin (n + 1) → T) (F : Fin (n + 1) → Fin (n + 1) → ℤ) :
    vecMulZ (a • c) F = a • vecMulZ c F := by
  funext j; simp [vecMulZ, Finset.smul_sum, smul_comm a]

/-- **Definition.** The vector `(μ, 0, …, 0)`. -/
def atZero (n : ℕ) (μ : T) : Fin (n + 1) → T := Pi.single 0 μ

theorem atZero_sub (μ ν : T) : atZero n (μ - ν) = atZero n μ - atZero n ν := by
  simp [atZero, Pi.single_sub]

/-- **Definition.** [BIPPS22, §3] (worst-case reading): `c` is an MNTRU sample of `μ` under
`F` with noise `≤ η` if `‖(c · F)_j − [j = 0] μ‖ ≤ η` for every `j`. -/
def IsMntru (F : Fin (n + 1) → Fin (n + 1) → ℤ) (c : Fin (n + 1) → T) (μ : T) (η : ℝ) : Prop :=
  ∀ j, ‖vecMulZ c F j - atZero n μ j‖ ≤ η

/-- **Algorithm.** `MNTRU.Nand(c₀, c₁, evk) = evk − c₀ − c₁` ([BIPPS22, §3]). -/
def mntruNand (evk c₀ c₁ : Fin (n + 1) → T) : Fin (n + 1) → T := evk - c₀ - c₁

/-- **Theorem.** [BIPPS22, §3] (worst case): `evk − c₀ − c₁` is an MNTRU sample of
`μ_evk − μ₀ − μ₁` with noise `≤ η_evk + η₀ + η₁` (with `μ_evk = 5/8`, `μ_i = m_i / 4`, the
message is `1/8 + NAND(m₀, m₁)/2 − (m₀ − m₁)²/4`, as computed in the paper). -/
theorem IsMntru.nand {F : Fin (n + 1) → Fin (n + 1) → ℤ} {evk c₀ c₁ : Fin (n + 1) → T}
    {μe μ₀ μ₁ : T} {ηe η₀ η₁ : ℝ} (he : IsMntru F evk μe ηe) (h₀ : IsMntru F c₀ μ₀ η₀)
    (h₁ : IsMntru F c₁ μ₁ η₁) :
    IsMntru F (mntruNand evk c₀ c₁) (μe - μ₀ - μ₁) (ηe + η₀ + η₁) := by
  unfold IsMntru at *
  intro j
  have : vecMulZ (mntruNand evk c₀ c₁) F j - atZero n (μe - μ₀ - μ₁) j =
      (vecMulZ evk F j - atZero n μe j) - (vecMulZ c₀ F j - atZero n μ₀ j) -
        (vecMulZ c₁ F j - atZero n μ₁ j) := by
    simp only [mntruNand, vecMulZ_sub, Pi.sub_apply, atZero_sub]; abel
  rw [this]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (he j) (h₀ j)))
    (h₁ j))

/-- **Theorem.** With `f = 1 + 4f′` and `4μ = 0`, `f · μ = μ`. -/
theorem smul_eq_self_of_four {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f' : R) (μ : M) (hμ : (4 : R) • μ = 0) : (1 + 4 * f') • μ = μ := by
  rw [add_smul, one_smul, mul_comm, mul_smul, hμ, smul_zero, add_zero]

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {N ℓ : ℕ}

/-- **Algorithm.** [BIPPS22, §4.5] `KeySwitch(c, ksk) = y · ksk`, `y = (g⁻¹(c_0), …, g⁻¹(c_{N−1}))`:
`∑_i ∑_p g⁻¹(c_i)_p · ksk_{i,p}`. -/
def ntruToMntru {g : Fin ℓ → T} (D : ScalarDecomp ℤ T ℓ g) (co : M → Fin N → T)
    (ksk : Fin N → Fin ℓ → Fin (n + 1) → T) (c : M) : Fin (n + 1) → T :=
  ∑ i, ∑ p, D.dec (co c i) p • ksk i p

/-- **Theorem.** [BIPPS22, Lemma 7] (worst case; our bound). Let `c` be an NGS scalar sample of
`μ` under `f` with noise `≤ η`; let `ev(f · x) = ∑_i w_i co(x)_i` (constant coefficient of
`f · x` from the coefficients of `x`), `‖ev x‖ ≤ ‖x‖`, `∑ |w_i| ≤ W`, and let `ksk_{i,p}` be MNTRU
samples of `w_i g_p` with noise `≤ A`. Then `KeySwitch(c, ksk)` is an MNTRU sample of `ev(f μ)`
(`= μ₀` when `f μ = μ`) with noise `≤ N ℓ κ A + W ε + η`. -/
theorem IsMntru.ntruToMntru {g : Fin ℓ → T} (D : ScalarDecomp ℤ T ℓ g) {f : R}
    (co : M → Fin N → T) (ev : M →+ T) (hev_le : ∀ x, ‖ev x‖ ≤ ‖x‖) (w : Fin N → ℤ)
    (hev : ∀ x, ev (f • x) = ∑ i, w i • co x i) {W : ℝ} (hW : ∑ i, |(w i : ℝ)| ≤ W)
    {F : Fin (n + 1) → Fin (n + 1) → ℤ} {ksk : Fin N → Fin ℓ → Fin (n + 1) → T} {A : ℝ}
    (hksk : ∀ i p, IsMntru F (ksk i p) (w i • g p) A)
    {c μ : M} {η : ℝ} (hc : IsNtruSample f c μ η) :
    IsMntru F (TFHE.ntruToMntru D co ksk c) (ev (f • μ)) (N * ℓ * D.κ * A + W * D.ε + η) := by
  unfold IsMntru at *
  intro j
  set e : Fin N → Fin ℓ → T :=
    fun i p => vecMulZ (ksk i p) F j - atZero n (w i • g p) j with he
  have hE : ‖∑ i, ∑ p, D.dec (co c i) p • e i p‖ ≤ N * ℓ * D.κ * A := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ p, D.dec (co c i) p • e i p‖
        ≤ ∑ _i : Fin N, ∑ _p : Fin ℓ, D.κ * A := Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
            (D.norm_dec_smul_le _ _ _).trans (mul_le_mul_of_nonneg_left (hksk i p j) D.κ_nonneg))
      _ = N * ℓ * D.κ * A := by simp; ring
  have hκW : 0 ≤ W := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hW
  have hval : vecMulZ (TFHE.ntruToMntru D co ksk c) F j =
      ∑ i, ∑ p, D.dec (co c i) p • e i p +
        atZero n (∑ i, w i • ∑ p, D.dec (co c i) p • g p) j := by
    simp only [TFHE.ntruToMntru, vecMulZ_sum, vecMulZ_zsmul, Finset.sum_apply, Pi.smul_apply]
    have h1 : ∀ i p, vecMulZ (ksk i p) F j = e i p + atZero n (w i • g p) j := fun i p => by
      simp [he]
    simp only [h1, smul_add, Finset.sum_add_distrib]
    congr 1
    simp only [atZero, Pi.single_apply]
    split_ifs
    · simp only [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => smul_comm _ _ _
    · simp
  rw [hval]
  by_cases h0 : j = 0
  · subst h0
    simp only [atZero, Pi.single_eq_same]
    set δ : Fin N → T := fun i => (∑ p, D.dec (co c i) p • g p) - co c i
    have hsplit : ∑ i, w i • ∑ p, D.dec (co c i) p • g p =
        ev (f • c) + ∑ i, w i • δ i := by
      rw [hev, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [δ, smul_sub]; abel
    have hfc : ev (f • c) = ev (f • μ) + ev (f • (c - μ)) := by
      rw [← map_add, smul_sub, add_sub_cancel]
    rw [hsplit, hfc]
    have hδ : ‖∑ i, w i • δ i‖ ≤ W * D.ε := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖w i • δ i‖ ≤ ∑ i, |(w i : ℝ)| * D.ε := Finset.sum_le_sum fun i _ => by
            refine (norm_zsmul_le _ _).trans ?_
            rw [Int.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (D.norm_sum_sub_le _) (abs_nonneg _)
        _ = (∑ i, |(w i : ℝ)|) * D.ε := by rw [Finset.sum_mul]
        _ ≤ W * D.ε := mul_le_mul_of_nonneg_right hW D.ε_nonneg
    have hη : ‖ev (f • (c - μ))‖ ≤ η := (hev_le _).trans hc
    calc ‖∑ i, ∑ p, D.dec (co c i) p • e i p + (ev (f • μ) + ev (f • (c - μ)) +
          ∑ i, w i • δ i) - ev (f • μ)‖
        = ‖∑ i, ∑ p, D.dec (co c i) p • e i p + ∑ i, w i • δ i + ev (f • (c - μ))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hE hδ)) hη)
  · simp only [atZero, Pi.single_eq_of_ne h0, add_zero, sub_zero]
    have := D.ε_nonneg
    have := (norm_nonneg _).trans (hc)
    nlinarith
end TFHE

end FheSchemes
