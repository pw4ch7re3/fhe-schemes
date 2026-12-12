import FheSchemes.Schemes.TFHE.Bootstrapping.LWEMultTensor
import FheSchemes.Schemes.TFHE.Variants.RingKeySwitch
import FheSchemes.Schemes.TFHE.SampleExtract
import FheSchemes.Common.NegacyclicMulCoeff

/-!
# LWE multiplication through GLWE  ([CLOT21, §3.1, Algorithms 1–2, Theorems 1–3])

[CLOT21, Algorithm 2] multiplies two LWE ciphertexts by packing each into a GLWE ciphertext of
dimension `(k, N)` (`PackingKS`, Theorem 2), multiplying them with Algorithm 1 (tensor product
and relinearization, Theorem 1) and extracting the constant coefficient. On the torus
(`ℤ_q ≅ q⁻¹ℤ/ℤ`, [CLOT21, Remark 1]) polynomial products of lifts are taken in
`ℝ[X]/(X^N+1)` (`NegacyclicRing ℝ N`) and mapped back coefficient-wise.

* `coeP`, `cliftR`, `smul_coeP` : the bridge `ℝ[X]/(X^N+1) → 𝕋_N[X]`; integer polynomials act
  compatibly, and `coeP` kills integer polynomials (`coeP_eq_zero_of_isInt`).
* `packingKS`, `IsSample.packingKS` : [CLOT21, Theorem 2] with one input placed at index `0`
  (worst case; our bound `η + n/(2B^t) + n t (B−1) A_KSK`, for every coefficient: the
  "filled" and "empty" variances of the paper are bounded alike).
* `glweMult`, `IsSample.glweMult` : [CLOT21, Algorithm 1, Theorem 1] for constant messages
  `m_i u_i / γ` (worst case; our bound
  `γ N ((1+kN)/2 (A₁+A₂) + 3 A₁A₂) + k² ℓ κ A_RLK + k² N² ε`).
* `lweMult`, `IsSample.lweMult`, `lweMultOfPacking` : [CLOT21, Algorithm 2, Theorem 3], and the
  `LWEMult` interface of `TFHE/Bootstrapping/WoP` for inputs under `s'` and `S'` built from
  `s'` (as in [CLOT21, Algorithm 4, Remark 2]).
-/

namespace FheSchemes

namespace TFHE

open Polynomial Torus Gadget

variable {N : ℕ} [NeZero N]

/-- **Theorem.** `aext v (k − j) = ±v_{k−j}` with the sign `negSign k j`. -/
theorem aext_sub_fin {A : Type*} [SeminormedAddCommGroup A] (v : NegacyclicPoly A N) (k j : Fin N) :
    NegacyclicPoly.aext v ((k : ℤ) - j) = negSign k j • v.coeff (k - j) := by
  unfold negSign
  by_cases h : (j : ℕ) ≤ k
  · simp only [h, ↓reduceIte, one_smul]
    have hv : ((k - j : Fin N) : ℕ) = k - j := Fin.sub_val_of_le h
    have : ((k : ℤ) - j) = ((k - j : Fin N) : ℕ) := by rw [hv]; omega
    rw [this]; exact NegacyclicPoly.aext_of_mem v _
  · simp only [h, ↓reduceIte, neg_one_smul]
    have hN := NeZero.pos N
    have hv : ((k - j : Fin N) : ℕ) = N - j + k := by
      rw [Fin.val_sub]; rw [Nat.mod_eq_of_lt (by omega)]
    have : ((k : ℤ) - j) = (((k - j : Fin N) : ℕ) : ℤ) - N := by rw [hv]; omega
    rw [this, NegacyclicPoly.aext_sub_N, NegacyclicPoly.aext_of_mem]

/-- **Theorem.** `(c(X) · v)_k = ∑_j ±c_j v_{k−j}`. -/
theorem ofCoeffs_smul_coeff_eq {A : Type*} [SeminormedAddCommGroup A] (c : Fin N → ℤ)
    (v : NegacyclicPoly A N) (k : Fin N) :
    (NegacyclicPoly.ofCoeffs c • v).coeff k = ∑ j, (negSign k j * c j) • v.coeff (k - j) := by
  rw [NegacyclicPoly.ofCoeffs_smul_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aext_sub_fin, smul_smul]
  congr 1; ring

/-- Real negacyclic polynomials `ℝ[X]/(X^N+1)`. -/
abbrev RN (N : ℕ) := NegacyclicRing ℝ N

/-- **Definition.** Coefficient-wise reduction `ℝ[X]/(X^N+1) → 𝕋_N[X]`. -/
noncomputable def coeP (x : RN N) : TN N :=
  NegacyclicPoly.ofFun fun i => ((NegacyclicRing.coeff x i : ℝ) : Torus)

theorem coeP_coeff (x : RN N) (i : Fin N) :
    (coeP x).coeff i = ((NegacyclicRing.coeff x i : ℝ) : Torus) := rfl

theorem coeP_add (x y : RN N) : coeP (x + y) = coeP x + coeP y := by
  ext i; simp [coeP_coeff, map_add]

theorem coeP_sub (x y : RN N) : coeP (x - y) = coeP x - coeP y := by
  ext i; simp [coeP_coeff, map_sub]

theorem coeP_neg (x : RN N) : coeP (-x) = -coeP x := by
  ext i; simp [coeP_coeff, map_neg]

theorem coeP_zero : coeP (0 : RN N) = 0 := by
  ext i; simp [coeP_coeff]

theorem coeP_sum {ι : Type*} (s : Finset ι) (x : ι → RN N) :
    coeP (∑ i ∈ s, x i) = ∑ i ∈ s, coeP (x i) := by
  ext j; simp [coeP_coeff, map_sum]

/-- **Definition.** The real polynomial `∑ c_j X^j` of an integer coefficient vector. -/
noncomputable def keyR (c : Fin N → ℤ) : RN N := NegacyclicRing.ofCoeffs fun j => (c j : ℝ)

/-- **Theorem.** Integer polynomials act compatibly: `c(X) · coeP x = coeP (c x)`. -/
theorem smul_coeP (c : Fin N → ℤ) (x : RN N) :
    NegacyclicPoly.ofCoeffs c • coeP x = coeP (keyR c * x) := by
  ext k
  rw [ofCoeffs_smul_coeff_eq, coeP_coeff]
  have hx : x = NegacyclicRing.ofCoeffs (NegacyclicRing.coeff x) := (NegacyclicRing.ofCoeffs_coeff x).symm
  have hmul : keyR c * x = NegacyclicRing.ofCoeffs
      (negConv (fun j => (c j : ℝ)) (NegacyclicRing.coeff x)) := by
    conv_lhs => rw [hx]
    rw [keyR, NegacyclicRing.ofCoeffs_mul]
  rw [hmul, NegacyclicRing.coeff_ofCoeffs, negConv_apply_eq_sum, Torus.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeP_coeff, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  push_cast; ring_nf

/-- **Definition.** Coefficient-wise centered lift `𝕋_N[X] → ℝ[X]/(X^N+1)`. -/
noncomputable def cliftR (v : TN N) : RN N := NegacyclicRing.ofCoeffs fun i => clift (v.coeff i)

@[simp] theorem coeP_cliftR (v : TN N) : coeP (cliftR v) = v := by
  ext i; simp [coeP_coeff, cliftR]

/-- **Definition.** A polynomial with integer coefficients. -/
def IsIntP (x : RN N) : Prop := ∀ i, ∃ z : ℤ, NegacyclicRing.coeff x i = z

theorem coeP_eq_zero_of_isInt {x : RN N} (hx : IsIntP x) : coeP x = 0 := by
  ext i; obtain ⟨z, hz⟩ := hx i
  simp [coeP_coeff, hz, coe_intCast]

theorem IsIntP.add {x y : RN N} (hx : IsIntP x) (hy : IsIntP y) : IsIntP (x + y) := fun i => by
  obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
  exact ⟨a + b, by simp [map_add, ha, hb]⟩

theorem IsIntP.mul {x y : RN N} (hx : IsIntP x) (hy : IsIntP y) : IsIntP (x * y) := fun i => by
  choose a ha using hx; choose b hb using hy
  have ex : x = NegacyclicRing.ofCoeffs (NegacyclicRing.coeff x) := (NegacyclicRing.ofCoeffs_coeff x).symm
  have ey : y = NegacyclicRing.ofCoeffs (NegacyclicRing.coeff y) := (NegacyclicRing.ofCoeffs_coeff y).symm
  refine ⟨∑ j, negSign i j * a j * b (i - j), ?_⟩
  rw [ex, ey, NegacyclicRing.ofCoeffs_mul, NegacyclicRing.coeff_ofCoeffs, negConv_apply_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha, hb]

theorem of_eq_ofCoeffs_single (r : ℝ) :
    AdjoinRoot.of (negacyclicPoly ℝ N) r = NegacyclicRing.ofCoeffs (Pi.single 0 r) := by
  rw [NegacyclicRing.ofCoeffs_eq_sum, Finset.sum_eq_single (0 : Fin N)]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem coeff_of (r : ℝ) (i : Fin N) :
    NegacyclicRing.coeff (AdjoinRoot.of (negacyclicPoly ℝ N) r) i = (Pi.single 0 r : Fin N → ℝ) i := by
  rw [of_eq_ofCoeffs_single, NegacyclicRing.coeff_ofCoeffs]

theorem isIntP_of (z : ℤ) : IsIntP (AdjoinRoot.of (negacyclicPoly ℝ N) (z : ℝ)) := fun i => by
  rw [coeff_of]
  by_cases h : i = 0
  · subst h; exact ⟨z, by simp⟩
  · exact ⟨0, by simp [h]⟩

theorem coeP_of (r : ℝ) :
    coeP (AdjoinRoot.of (negacyclicPoly ℝ N) r) = NegacyclicPoly.const ((r : ℝ) : Torus) := by
  ext i
  rw [coeP_coeff, coeff_of, NegacyclicPoly.const_coeff]
  by_cases h : i = 0
  · subst h; simp
  · simp [h]

/-- **Definition.** `a ↦ a · X^0` as an additive map `𝕋 → 𝕋_N[X]`. -/
noncomputable def constHom : Torus →+ TN N where
  toFun := NegacyclicPoly.const
  map_zero' := by ext i; simp [NegacyclicPoly.const_coeff]
  map_add' x y := by ext i; simp only [NegacyclicPoly.const_coeff, NegacyclicPoly.add_coeff]; split_ifs <;> simp

/-! ### Packing key switch -/

variable {d k : ℕ}

/-- **Algorithm.** [CLOT21, §2 `PackingKS`, Theorem 2] with one input at index `0`:
`(0, b) − ∑_i ∑_j dec_j(a_i) · KSK_{i,j}`, `KSK_{i,j} = GLWE_{S'}(s_i / B^{j+1})`. -/
noncomputable def packingKS (B t : ℕ) (KSK : Fin d → Fin t → Fin (k + 1) → TN N)
    (c : Fin (d + 1) → Torus) : Fin (k + 1) → TN N :=
  trivialSample (constHom (c (Fin.last d))) -
    ∑ i, ∑ j, torusDecomp B 0 t (c i.castSucc) j • KSK i j

/-- **Theorem.** [CLOT21, Theorem 2] (worst case; our bound): the packed ciphertext encrypts
`μ · X^0` with error `η + d/(2B^t) + d t (B−1) A_KSK` in every coefficient. -/
theorem IsSample.packingKS (B : ℕ) (hB : 0 < B) (t : ℕ) {K' : Fin d → ℤ}
    (hK' : ∀ i, K' i = 0 ∨ K' i = 1) {S : Fin k → ℤ[X]}
    {KSK : Fin d → Fin t → Fin (k + 1) → TN N} {A : ℝ}
    (hKSK : ∀ i j, IsSample S (KSK i j) (constHom (K' i • gadgetVal B j)) A)
    {c : Fin (d + 1) → Torus} {μ : Torus} {η : ℝ} (hc : IsSample K' c μ η) :
    IsSample S (TFHE.packingKS B t KSK c) (constHom μ)
      (η + d * (1 / (2 * (B : ℝ) ^ t)) + d * t * ((B : ℝ) - 1) * A) := by
  set dd : Fin d → Fin t → ℤ := fun i j => torusDecomp B 0 t (c i.castSucc) j
  set ã : Fin d → Torus := fun i => ∑ j, dd i j • gadgetVal B j
  set e : Fin d → Fin t → TN N := fun i j => phase S (KSK i j) - constHom (K' i • gadgetVal B j)
  have hid : phase S (TFHE.packingKS B t KSK c) - constHom μ =
      constHom (phase K' c - μ) + constHom (∑ i, K' i • (c i.castSucc - ã i)) -
        ∑ i, ∑ j, dd i j • e i j := by
    have hk : ∀ i j, phase S (KSK i j) = e i j + constHom (K' i • gadgetVal B j) := fun i j =>
      (sub_add_cancel _ _).symm
    simp only [TFHE.packingKS, map_sub, phase_trivialSample, map_sum, map_zsmul, hk, smul_add,
      Finset.sum_add_distrib, phase_apply K', ã, smul_sub, Finset.smul_sum]
    have hc' : ∀ i j, K' i • dd i j • constHom (N := N) (gadgetVal B j) =
        torusDecomp B 0 t (c i.castSucc) j • K' i • constHom (gadgetVal B j) :=
      fun i j => smul_comm _ _ _
    simp only [hc', Finset.sum_sub_distrib]
    abel
  unfold IsSample
  rw [hid]
  have hε : ∀ i, ‖K' i • (c i.castSucc - ã i)‖ ≤ 1 / (2 * (B : ℝ) ^ t) := by
    intro i
    have h1 := torusDecomp_spec B hB 0 t (c i.castSucc)
    rw [← norm_neg, neg_sub] at h1
    rcases hK' i with h | h <;> simp only [h, zero_smul, one_smul, norm_zero]
    · positivity
    · exact h1
  have he : ∀ i j, ‖dd i j • e i j‖ ≤ ((B : ℝ) - 1) * A := by
    intro i j
    have hd := torusDecomp_zero_mem B hB t (c i.castSucc) j
    have hdB : |((dd i j : ℤ) : ℝ)| ≤ (B : ℝ) - 1 := by
      rw [abs_of_nonneg (by exact_mod_cast hd.1)]
      have : dd i j ≤ (B : ℤ) - 1 := by have := hd.2; simp only [dd]; omega
      exact_mod_cast this
    have hA : ‖e i j‖ ≤ A := hKSK i j
    have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
    refine (NegacyclicPoly.norm_zsmul_le' _ _).trans ?_
    exact mul_le_mul hdB hA (norm_nonneg _) (by linarith [abs_nonneg ((dd i j : ℤ) : ℝ)])
  have h1 : ‖constHom (N := N) (∑ i, K' i • (c i.castSucc - ã i))‖ ≤ d * (1 / (2 * (B : ℝ) ^ t)) := by
    refine (NegacyclicPoly.norm_const_le _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i, ‖K' i • (c i.castSucc - ã i)‖ ≤ ∑ _i : Fin d, 1 / (2 * (B : ℝ) ^ t) :=
          Finset.sum_le_sum fun i _ => hε i
      _ = _ := by simp
  have h2 : ‖∑ i, ∑ j, dd i j • e i j‖ ≤ d * t * ((B : ℝ) - 1) * A := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, dd i j • e i j‖ ≤ ∑ _i : Fin d, ∑ _j : Fin t, ((B : ℝ) - 1) * A :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => he i j)
      _ = _ := by simp; ring
  have h0 : ‖constHom (N := N) (phase K' c - μ)‖ ≤ η := (NegacyclicPoly.norm_const_le _).trans hc
  calc ‖constHom (phase K' c - μ) + constHom (∑ i, K' i • (c i.castSucc - ã i)) -
        ∑ i, ∑ j, dd i j • e i j‖
      ≤ ‖constHom (N := N) (phase K' c - μ) + constHom (∑ i, K' i • (c i.castSucc - ã i))‖ +
          ‖∑ i, ∑ j, dd i j • e i j‖ := norm_sub_le _ _
    _ ≤ ‖constHom (N := N) (phase K' c - μ)‖ +
          ‖constHom (N := N) (∑ i, K' i • (c i.castSucc - ã i))‖ +
          ‖∑ i, ∑ j, dd i j • e i j‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

/-! ### GLWE multiplication -/

/-- **Theorem.** Merging symmetric terms, in any additive group. -/
theorem sum_symG {M : Type*} [AddCommGroup M] {n : ℕ} (f : Fin n → Fin n → M) :
    ∑ i, ∑ j, (if i = j then f i i else if j < i then f i j + f j i else 0) =
      ∑ i, ∑ j, f i j := by
  have hsplit : ∀ i j, (if i = j then f i i else if j < i then f i j + f j i else 0) =
      ((if i = j then f i j else 0) + (if j < i then f i j else 0)) +
        (if j < i then f j i else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · by_cases h' : j < i <;> simp [h, h']
  have hswap : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) :=
    Finset.sum_comm
  simp only [hsplit, Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne', not_lt.2 h.le]

/-- The key `S_i = ∑_j s_{i,j} X^j`. -/
noncomputable def keyP (sc : Fin k → Fin N → ℤ) (i : Fin k) : ℤ[X] :=
  NegacyclicPoly.ofCoeffs (sc i)

/-- **Definition.** The real phase `B̂ − ∑ S_i Â_i ∈ ℝ[X]/(X^N+1)`. -/
noncomputable def phiR (sc : Fin k → Fin N → ℤ) (c : Fin (k + 1) → TN N) : RN N :=
  cliftR (c (Fin.last k)) - ∑ i, keyR (sc i) * cliftR (c i.castSucc)

/-- **Theorem.** The phase of a sample whose components are reductions of real polynomials. -/
theorem phase_snoc_coeP (sc : Fin k → Fin N → ℤ) (a : Fin k → RN N) (b : RN N) :
    phase (keyP sc) (Fin.snoc (fun i => coeP (a i)) (coeP b) : Fin (k + 1) → TN N) =
      coeP (b - ∑ i, keyR (sc i) * a i) := by
  rw [phase_apply]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, keyP, smul_coeP, coeP_sub, coeP_sum]

theorem snoc_cliftR (c : Fin (k + 1) → TN N) :
    (Fin.snoc (fun i => coeP (cliftR (c i.castSucc))) (coeP (cliftR (c (Fin.last k)))) :
      Fin (k + 1) → TN N) = c := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

theorem coeP_phiR (sc : Fin k → Fin N → ℤ) (c : Fin (k + 1) → TN N) :
    coeP (phiR sc c) = phase (keyP sc) c := by
  conv_rhs => rw [← snoc_cliftR c]
  rw [phase_snoc_coeP, phiR]

/-- **Definition.** [CLOT21, Algorithm 1 lines 2–7]: `T_i = γ A₁ᵢ A₂ᵢ`, `R_{i,j} = γ (A₁ᵢ A₂ⱼ +
A₁ⱼ A₂ᵢ)` for `j < i`, `0` for `j > i`. -/
noncomputable def quadR (γ : ℕ) (c₁ c₂ : Fin (k + 1) → TN N) (i j : Fin k) : RN N :=
  if i = j then (γ : RN N) * (cliftR (c₁ i.castSucc) * cliftR (c₂ i.castSucc))
  else if j < i then (γ : RN N) * (cliftR (c₁ i.castSucc) * cliftR (c₂ j.castSucc) +
    cliftR (c₁ j.castSucc) * cliftR (c₂ i.castSucc))
  else 0

/-- **Definition.** The quadratic part `(T, R)` indexed by `(i, j) ∈ Fin (k·k)`, for the key
`(S_i S_j)_{(i,j)}` ([CLOT21, Algorithm 1 line 12]). -/
noncomputable def quadP (γ : ℕ) (c₁ c₂ : Fin (k + 1) → TN N) (x : Fin (k * k)) : TN N :=
  coeP (quadR γ c₁ c₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)

/-- **Definition.** The key `(S_i S_j)_{(i,j)}`. -/
noncomputable def quadKeyG (sc : Fin k → Fin N → ℤ) (x : Fin (k * k)) : ℤ[X] :=
  keyP sc (finProdFinEquiv.symm x).1 * keyP sc (finProdFinEquiv.symm x).2

/-- **Definition.** [CLOT21, Algorithm 1 lines 8–11]: `A'_i = γ (A₁ᵢ B₂ + B₁ A₂ᵢ)`,
`B' = γ B₁ B₂`. -/
noncomputable def linCtG (γ : ℕ) (c₁ c₂ : Fin (k + 1) → TN N) : Fin (k + 1) → TN N :=
  Fin.snoc (fun i => coeP ((γ : RN N) * (cliftR (c₁ i.castSucc) * cliftR (c₂ (Fin.last k)) +
      cliftR (c₁ (Fin.last k)) * cliftR (c₂ i.castSucc))))
    (coeP ((γ : RN N) * (cliftR (c₁ (Fin.last k)) * cliftR (c₂ (Fin.last k)))))

/-- **Algorithm.** [CLOT21, Algorithm 1]: tensor product, then relinearization (line 12)
`(A', B') + ∑_{(i,j)} ⟨g⁻¹(Q_{i,j}), RLK_{i,j}⟩` with `RLK_{(i,j),p} = GLWE_S(S_i S_j · g_p)`
and `Q_{i,i} = T_i`, `Q_{i,j} = R_{i,j}`. In our phase convention `b − ⟨S, a⟩` the quadratic
part enters with `+`. -/
noncomputable def glweMult {ℓ : ℕ} {g : Fin ℓ → TN N} (Ds : ScalarDecomp ℤ[X] (TN N) ℓ g) (γ : ℕ)
    (RLK : Fin (k * k) → Fin ℓ → Fin (k + 1) → TN N) (c₁ c₂ : Fin (k + 1) → TN N) :
    Fin (k + 1) → TN N :=
  linCtG γ c₁ c₂ + ∑ x, ∑ p, Ds.dec (quadP γ c₁ c₂ x) p • RLK x p

/-- **Theorem.** Before relinearization the (two-key) phase is exactly `γ Φ̂₁ Φ̂₂` in
`ℝ[X]/(X^N+1)`, reduced to `𝕋_N[X]`. -/
theorem phase_linCtG_add_quad (γ : ℕ) (sc : Fin k → Fin N → ℤ) (c₁ c₂ : Fin (k + 1) → TN N) :
    phase (keyP sc) (linCtG γ c₁ c₂) + ∑ x, quadKeyG sc x • quadP γ c₁ c₂ x =
      coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) := by
  set a : Fin k → RN N := fun i => cliftR (c₁ i.castSucc)
  set a' : Fin k → RN N := fun i => cliftR (c₂ i.castSucc)
  set b := cliftR (c₁ (Fin.last k))
  set b' := cliftR (c₂ (Fin.last k))
  set S : Fin k → RN N := fun i => keyR (sc i)
  have hq : ∑ x, quadKeyG sc x • quadP γ c₁ c₂ x =
      coeP ((γ : RN N) * ∑ i, ∑ j, S i * S j * (a i * a' j)) := by
    have h1 : ∀ x, quadKeyG sc x • quadP γ c₁ c₂ x = coeP (S (finProdFinEquiv.symm x).1 *
        (S (finProdFinEquiv.symm x).2 *
          quadR γ c₁ c₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)) := by
      intro x
      rw [quadKeyG, quadP, mul_smul, keyP, keyP, smul_coeP, smul_coeP]
    simp only [h1]
    rw [← coeP_sum]
    congr 1
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin k × Fin k => S p.1 * (S p.2 * quadR γ c₁ c₂ p.1 p.2))
      (fun x => rfl), Fintype.sum_prod_type]
    have hpt : ∀ i j, S i * (S j * quadR γ c₁ c₂ i j) =
        if i = j then (γ : RN N) * (S i * S i * (a i * a' i)) else if j < i then
          (γ : RN N) * (S i * S j * (a i * a' j)) + (γ : RN N) * (S j * S i * (a j * a' i))
        else 0 := fun i j => by
      unfold quadR
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, a, a']; ring
      · by_cases h' : j < i
        · simp only [h, h', ↓reduceIte, a, a']; ring
        · simp [h, h']
    simp only [hpt]
    rw [sum_symG (fun i j => (γ : RN N) * (S i * S j * (a i * a' j))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hl : phase (keyP sc) (linCtG γ c₁ c₂) =
      coeP ((γ : RN N) * (b * b') - ∑ i, S i * ((γ : RN N) * (a i * b' + b * a' i))) := by
    rw [linCtG, phase_snoc_coeP]
  rw [hq, hl, ← coeP_add]
  congr 1
  simp only [phiR]
  change (γ : RN N) * (b * b') - ∑ i, S i * ((γ : RN N) * (a i * b' + b * a' i)) +
      (γ : RN N) * ∑ i, ∑ j, S i * S j * (a i * a' j) =
    (γ : RN N) * (b - ∑ i, S i * a i) * (b' - ∑ i, S i * a' i)
  have e1 : ∑ i, S i * ((γ : RN N) * (a i * b' + b * a' i)) =
      (γ : RN N) * ((∑ i, S i * a i) * b' + b * ∑ i, S i * a' i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, S i * S j * (a i * a' j) = (∑ i, S i * a i) * ∑ i, S i * a' i := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

/-! ### Coefficient bounds in `ℝ[X]/(X^N+1)` -/

/-- **Theorem.** `|(x y)_j| ≤ N · a · b` when `|x_l| ≤ a` and `|y_l| ≤ b`. -/
theorem abs_coeff_mul_le {x y : RN N} {a b : ℝ} (hx : ∀ l, |NegacyclicRing.coeff x l| ≤ a)
    (hy : ∀ l, |NegacyclicRing.coeff y l| ≤ b) (j : Fin N) :
    |NegacyclicRing.coeff (x * y) j| ≤ N * a * b := by
  have ex : x = NegacyclicRing.ofCoeffs (NegacyclicRing.coeff x) := (NegacyclicRing.ofCoeffs_coeff x).symm
  have ey : y = NegacyclicRing.ofCoeffs (NegacyclicRing.coeff y) := (NegacyclicRing.ofCoeffs_coeff y).symm
  have ha : 0 ≤ a := (abs_nonneg _).trans (hx j)
  rw [ex, ey, NegacyclicRing.ofCoeffs_mul, NegacyclicRing.coeff_ofCoeffs, negConv_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |((negSign j i : ℤ) : ℝ) * NegacyclicRing.coeff x i * NegacyclicRing.coeff y (j - i)|
      ≤ ∑ _i : Fin N, a * b := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_mul]
        have hs : |((negSign j i : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_negSign j i
        rw [hs, one_mul]
        exact mul_le_mul (hx i) (hy _) (abs_nonneg _) ha
    _ = N * a * b := by simp; ring

theorem coeff_cliftR (v : TN N) (l : Fin N) :
    NegacyclicRing.coeff (cliftR v) l = clift (v.coeff l) := by
  rw [cliftR, NegacyclicRing.coeff_ofCoeffs]

theorem coeff_keyR (c : Fin N → ℤ) (l : Fin N) : NegacyclicRing.coeff (keyR c) l = c l := by
  rw [keyR, NegacyclicRing.coeff_ofCoeffs]

/-- **Theorem.** For a binary key, `‖Φ̂‖_∞ ≤ (1 + kN)/2`. -/
theorem abs_coeff_phiR_le {sc : Fin k → Fin N → ℤ} (hsc : ∀ i j, sc i j = 0 ∨ sc i j = 1)
    (c : Fin (k + 1) → TN N) (l : Fin N) :
    |NegacyclicRing.coeff (phiR sc c) l| ≤ (1 + k * N) / 2 := by
  rw [phiR, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, coeff_cliftR]
  have h1 : ∀ i, |NegacyclicRing.coeff (keyR (sc i) * cliftR (c i.castSucc)) l| ≤ N * 1 * (1 / 2) :=
    fun i => abs_coeff_mul_le (fun l' => by
        rw [coeff_keyR]; rcases hsc i l' with h | h <;> simp [h])
      (fun l' => by rw [coeff_cliftR]; exact abs_clift_le _) l
  have h2 : |∑ i, NegacyclicRing.coeff (keyR (sc i) * cliftR (c i.castSucc)) l| ≤ k * (N * 1 * (1 / 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin k, (N : ℝ) * 1 * (1 / 2) := Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by simp
  have h3 := abs_clift_le ((c (Fin.last k)).coeff l)
  have := abs_sub (clift ((c (Fin.last k)).coeff l))
    (∑ i, NegacyclicRing.coeff (keyR (sc i) * cliftR (c i.castSucc)) l)
  have e : (k : ℝ) * (N * 1 * (1 / 2)) = k * N / 2 := by ring
  rw [e] at h2
  linarith

/-- **Theorem.** `‖coeP y‖ ≤ C` whenever all coefficients of `y` are bounded by `C`. -/
theorem norm_coeP_le {y : RN N} {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ l, |NegacyclicRing.coeff y l| ≤ C) : ‖coeP y‖ ≤ C := by
  refine NegacyclicPoly.norm_le_of_forall hC fun l => ?_
  rw [coeP_coeff, norm_coe_eq]
  refine (round_le _ 0).trans ?_
  simpa using hy l

theorem coeff_natCast_mul (γ : ℕ) (y : RN N) (l : Fin N) :
    NegacyclicRing.coeff ((γ : RN N) * y) l = γ * NegacyclicRing.coeff y l := by
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem coeP_add_of_isInt {x y : RN N} (hx : IsIntP x) : coeP (x + y) = coeP y := by
  rw [coeP_add, coeP_eq_zero_of_isInt hx, zero_add]

/-- **Theorem.** A sample of a constant `μ` under `S` splits its real phase as
`Φ̂ = μ + K + E` with `K` integral and `‖E‖_∞ ≤ A`. -/
theorem IsSample.split {sc : Fin k → Fin N → ℤ} {c : Fin (k + 1) → TN N} {μ : ℝ} {A : ℝ}
    (h : IsSample (keyP sc) c (constHom ((μ : ℝ) : Torus)) A) :
    ∃ K E : RN N, IsIntP K ∧ (∀ l, |NegacyclicRing.coeff E l| ≤ A) ∧
      phiR sc c = AdjoinRoot.of (negacyclicPoly ℝ N) μ + K + E := by
  set D := phiR sc c - AdjoinRoot.of (negacyclicPoly ℝ N) μ
  set K : RN N := NegacyclicRing.ofCoeffs fun l => ((round (NegacyclicRing.coeff D l) : ℤ) : ℝ)
  refine ⟨K, D - K, fun l => ⟨round (NegacyclicRing.coeff D l), by
    rw [NegacyclicRing.coeff_ofCoeffs]⟩, fun l => ?_, by simp only [D]; abel⟩
  have hD : coeP D = phase (keyP sc) c - constHom ((μ : ℝ) : Torus) := by
    rw [coeP_sub, coeP_phiR, coeP_of]; rfl
  have hn : ‖(coeP D).coeff l‖ ≤ A := (NegacyclicPoly.norm_coeff_le _ l).trans (hD ▸ h)
  rw [coeP_coeff, norm_coe_eq] at hn
  rw [map_sub, Pi.sub_apply, NegacyclicRing.coeff_ofCoeffs]
  exact hn

/-- **Theorem.** The tensor error ([CLOT21, Theorem 1] before relinearization; worst case, our
bound): for messages `m_i u_i / γ`, `γ Φ̂₁ Φ̂₂` is within
`γ N ((1+kN)/2 (A₁+A₂) + 3 A₁A₂)` of `m₁m₂u₁u₂/γ` in every coefficient. -/
theorem norm_coeP_tensor_sub_le {γ : ℕ} (hγ : 0 < γ) {sc : Fin k → Fin N → ℤ}
    (hsc : ∀ i j, sc i j = 0 ∨ sc i j = 1) {c₁ c₂ : Fin (k + 1) → TN N} {m₁ m₂ u₁ u₂ : ℤ}
    {A₁ A₂ : ℝ}
    (h₁ : IsSample (keyP sc) c₁ (constHom ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ) : Torus)) A₁)
    (h₂ : IsSample (keyP sc) c₂ (constHom ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ) : Torus)) A₂) :
    ‖coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) -
        constHom ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)‖ ≤
      γ * (N * ((1 + k * N) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂))) := by
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  obtain ⟨K₁, E₁, hK₁, hE₁, hΦ₁⟩ := h₁.split
  obtain ⟨K₂, E₂, hK₂, hE₂, hΦ₂⟩ := h₂.split
  set of := AdjoinRoot.of (negacyclicPoly ℝ N)
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (hE₁ 0)
  have hA₂ : 0 ≤ A₂ := (abs_nonneg _).trans (hE₂ 0)
  set P₁ := phiR sc c₁ - E₁
  set P₂ := phiR sc c₂ - E₂
  set R := P₁ * E₂ + E₁ * P₂ + E₁ * E₂
  set I : RN N := of ((m₁ * u₁ : ℤ) : ℝ) * K₂ + K₁ * of ((m₂ * u₂ : ℤ) : ℝ) +
    of ((γ : ℤ) : ℝ) * K₁ * K₂
  have hI : IsIntP I := ((isIntP_of _).mul hK₂ |>.add (hK₁.mul (isIntP_of _))).add
    (((isIntP_of _).mul hK₁).mul hK₂)
  have hγR : (γ : RN N) = of ((γ : ℤ) : ℝ) := by rw [Int.cast_natCast, map_natCast]
  have hγM₁ : (γ : RN N) * of ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ)) = of ((m₁ * u₁ : ℤ) : ℝ) := by
    rw [← map_natCast of γ, ← map_mul]; congr 1; field_simp
  have hγM₂ : (γ : RN N) * of ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ)) = of ((m₂ * u₂ : ℤ) : ℝ) := by
    rw [← map_natCast of γ, ← map_mul]; congr 1; field_simp
  have hM : (γ : RN N) * of ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ)) * of ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ)) =
      of ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ)) := by
    rw [← map_natCast of γ, ← map_mul, ← map_mul]; congr 1; push_cast; field_simp
  have hdec : (γ : RN N) * phiR sc c₁ * phiR sc c₂ =
      of ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ)) + (I + (γ : RN N) * R) := by
    simp only [R, P₁, P₂, I]
    rw [hΦ₁, hΦ₂]
    linear_combination hM + K₂ * hγM₁ + K₁ * hγM₂ + K₁ * K₂ * hγR
  have hc : constHom (N := N) ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus) =
      coeP (of ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ))) := (coeP_of _).symm
  rw [hdec, hc, ← coeP_sub, add_sub_cancel_left, coeP_add_of_isInt hI]
  set Bφ : ℝ := (1 + k * N) / 2
  have hP₁ : ∀ l, |NegacyclicRing.coeff P₁ l| ≤ Bφ + A₁ := fun l => by
    simp only [P₁, map_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_coeff_phiR_le hsc c₁ l) (hE₁ l))
  have hP₂ : ∀ l, |NegacyclicRing.coeff P₂ l| ≤ Bφ + A₂ := fun l => by
    simp only [P₂, map_sub, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (abs_coeff_phiR_le hsc c₂ l) (hE₂ l))
  have hB0 : 0 ≤ Bφ := by positivity
  refine norm_coeP_le (by positivity) fun l => ?_
  rw [coeff_natCast_mul, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have t₁ := abs_coeff_mul_le hP₁ hE₂ l
  have t₂ := abs_coeff_mul_le hE₁ hP₂ l
  have t₃ := abs_coeff_mul_le hE₁ hE₂ l
  simp only [R, map_add, Pi.add_apply]
  calc _ ≤ |NegacyclicRing.coeff (P₁ * E₂) l + NegacyclicRing.coeff (E₁ * P₂) l| +
        |NegacyclicRing.coeff (E₁ * E₂) l| := abs_add_le _ _
    _ ≤ |NegacyclicRing.coeff (P₁ * E₂) l| + |NegacyclicRing.coeff (E₁ * P₂) l| +
        |NegacyclicRing.coeff (E₁ * E₂) l| := by gcongr; exact abs_add_le _ _
    _ ≤ N * (Bφ + A₁) * A₂ + N * A₁ * (Bφ + A₂) + N * A₁ * A₂ := by linarith
    _ = _ := by ring

/-- **Theorem.** [CLOT21, Theorem 1] (worst case; our bound): for a binary GLWE key `S`,
relinearization keys with error `A_RLK` and inputs encrypting the constants `m_i u_i / γ`,
`glweMult` encrypts `m₁m₂u₁u₂/γ` with error
`γ N ((1+kN)/2 (A₁+A₂) + 3 A₁A₂) + k² ℓ κ A_RLK + k² N² ε`. -/
theorem IsSample.glweMult {ℓ : ℕ} {g : Fin ℓ → TN N} (Ds : ScalarDecomp ℤ[X] (TN N) ℓ g)
    {γ : ℕ} (hγ : 0 < γ) {sc : Fin k → Fin N → ℤ} (hsc : ∀ i j, sc i j = 0 ∨ sc i j = 1)
    {RLK : Fin (k * k) → Fin ℓ → Fin (k + 1) → TN N} {ARLK : ℝ}
    (hRLK : ∀ x p, IsSample (keyP sc) (RLK x p) (quadKeyG sc x • g p) ARLK)
    {c₁ c₂ : Fin (k + 1) → TN N} {m₁ m₂ u₁ u₂ : ℤ} {A₁ A₂ : ℝ}
    (h₁ : IsSample (keyP sc) c₁ (constHom ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ) : Torus)) A₁)
    (h₂ : IsSample (keyP sc) c₂ (constHom ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ) : Torus)) A₂) :
    IsSample (keyP sc) (TFHE.glweMult Ds γ RLK c₁ c₂)
      (constHom ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus))
      (γ * (N * ((1 + k * N) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂))) +
        (k * k : ℕ) * ℓ * Ds.κ * ARLK + (k * k : ℕ) * (N * N) * Ds.ε) := by
  set Q := quadP γ c₁ c₂
  set S := quadKeyG sc
  set δ : Fin (k * k) → TN N := fun x => (∑ p, Ds.dec (Q x) p • g p) - Q x with hδ
  set e : Fin (k * k) → Fin ℓ → TN N := fun x p => phase (keyP sc) (RLK x p) - S x • g p with he
  have h1 : ∀ x, ∑ p, Ds.dec (Q x) p • phase (keyP sc) (RLK x p) =
      S x • (Q x + δ x) + ∑ p, Ds.dec (Q x) p • e x p := by
    intro x
    have : Q x + δ x = ∑ p, Ds.dec (Q x) p • g p := by simp only [hδ]; abel
    rw [this, Finset.smul_sum]
    simp only [he, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun p _ => smul_comm (Ds.dec (Q x) p) (S x) (g p))]
    abel
  have key : phase (keyP sc) (TFHE.glweMult Ds γ RLK c₁ c₂) =
      coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) + ∑ x, S x • δ x +
        ∑ x, ∑ p, Ds.dec (Q x) p • e x p := by
    rw [TFHE.glweMult, map_add, map_sum, ← phase_linCtG_add_quad]
    simp only [map_sum, map_smul]
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  unfold IsSample
  rw [key]
  have hT := norm_coeP_tensor_sub_le hγ hsc h₁ h₂
  have hS : ∀ x (m : TN N), ‖S x • m‖ ≤ N * N * ‖m‖ := by
    intro x m
    simp only [S, quadKeyG, keyP, mul_smul]
    refine (norm_binary_smul_le _ (hsc _) _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_binary_smul_le _ (hsc _) _) (Nat.cast_nonneg _)
  have hA : ‖∑ x, ∑ p, Ds.dec (Q x) p • e x p‖ ≤ (k * k : ℕ) * ℓ * Ds.κ * ARLK := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x, ‖∑ p, Ds.dec (Q x) p • e x p‖
        ≤ ∑ _x : Fin (k * k), ∑ _p : Fin ℓ, Ds.κ * ARLK := Finset.sum_le_sum fun x _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
            (Ds.norm_dec_smul_le _ _ _).trans (mul_le_mul_of_nonneg_left (hRLK x p) Ds.κ_nonneg))
      _ = _ := by simp; ring
  have hB : ‖∑ x, S x • δ x‖ ≤ (k * k : ℕ) * (N * N) * Ds.ε := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x, ‖S x • δ x‖ ≤ ∑ _x : Fin (k * k), (N : ℝ) * N * Ds.ε := Finset.sum_le_sum fun x _ =>
          (hS x _).trans (mul_le_mul_of_nonneg_left (Ds.norm_sum_sub_le _) (by positivity))
      _ = _ := by simp; ring
  calc ‖coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) + ∑ x, S x • δ x +
        ∑ x, ∑ p, Ds.dec (Q x) p • e x p -
        constHom ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)‖
      = ‖(coeP ((γ : RN N) * phiR sc c₁ * phiR sc c₂) -
          constHom ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)) + ∑ x, S x • δ x +
          ∑ x, ∑ p, Ds.dec (Q x) p • e x p‖ := by congr 1; abel
    _ ≤ _ := (norm_add₃_le).trans (by linarith)

/-! ### LWE multiplication ([CLOT21, Algorithm 2]) -/

/-- The GLWE key coefficients `s_{i,j} = K̄_{iN+j}` of a flattened key `K̄ ∈ ℤ^{kN}`, so that
`keyP (keyCoeffs K̄) = trlweKey K̄` and sample extraction lands back under `K̄`. -/
def keyCoeffs (Kbar : Fin (k * N) → ℤ) : Fin k → Fin N → ℤ :=
  fun i j => Kbar (finProdFinEquiv (i, j))

omit [NeZero N] in
theorem keyP_keyCoeffs (Kbar : Fin (k * N) → ℤ) : keyP (keyCoeffs Kbar) = trlweKey Kbar := rfl

theorem constHom_coeff_zero (μ : Torus) : (constHom (N := N) μ).coeff 0 = μ := by
  change (NegacyclicPoly.const μ : TN N).coeff 0 = μ
  rw [NegacyclicPoly.const_coeff]; simp

/-- **Algorithm.** [CLOT21, Algorithm 2]: pack both LWE inputs into GLWE ciphertexts
(`PackingKS`, the message in the constant coefficient), multiply them with Algorithm 1, and
extract the constant coefficient. -/
noncomputable def lweMult (B t : ℕ) (KSK : Fin d → Fin t → Fin (k + 1) → TN N) {ℓ : ℕ}
    {g : Fin ℓ → TN N} (Ds : ScalarDecomp ℤ[X] (TN N) ℓ g) (γ : ℕ)
    (RLK : Fin (k * k) → Fin ℓ → Fin (k + 1) → TN N) (c₁ c₂ : Fin (d + 1) → Torus) :
    Fin (k * N + 1) → Torus :=
  sampleExtract 0 (glweMult Ds γ RLK (packingKS B t KSK c₁) (packingKS B t KSK c₂))

/-- The error after packing: `A + d/(2B^t) + d t (B−1) A_KSK` ([CLOT21, Theorem 2]). -/
noncomputable def packErr (d B t : ℕ) (AKSK A : ℝ) : ℝ :=
  A + d * (1 / (2 * (B : ℝ) ^ t)) + d * t * ((B : ℝ) - 1) * AKSK

/-- The error of `glweMult` ([CLOT21, Theorem 1]; our worst-case bound). -/
noncomputable def multErr (k N ℓ γ : ℕ) (κ ε ARLK A₁ A₂ : ℝ) : ℝ :=
  γ * (N * ((1 + k * N) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂))) +
    (k * k : ℕ) * ℓ * κ * ARLK + (k * k : ℕ) * (N * N) * ε

/-- **Theorem.** [CLOT21, Theorem 3] (worst case; our bound): for LWE inputs under a binary key
`K'` encrypting `m_i u_i / γ` with errors `A_i`, `lweMult` outputs an LWE sample under the
flattened GLWE key `K̄` of `m₁m₂u₁u₂/γ` with error
`multErr (packErr A₁) (packErr A₂)`. -/
theorem IsSample.lweMult (B : ℕ) (hB : 0 < B) (t : ℕ) {K' : Fin d → ℤ}
    (hK' : ∀ i, K' i = 0 ∨ K' i = 1) {Kbar : Fin (k * N) → ℤ} (hK : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {KSK : Fin d → Fin t → Fin (k + 1) → TN N} {AKSK : ℝ}
    (hKSK : ∀ i j, IsSample (trlweKey Kbar) (KSK i j) (constHom (K' i • gadgetVal B j)) AKSK)
    {ℓ : ℕ} {g : Fin ℓ → TN N} (Ds : ScalarDecomp ℤ[X] (TN N) ℓ g) {γ : ℕ} (hγ : 0 < γ)
    {RLK : Fin (k * k) → Fin ℓ → Fin (k + 1) → TN N} {ARLK : ℝ}
    (hRLK : ∀ x p, IsSample (trlweKey Kbar) (RLK x p) (quadKeyG (keyCoeffs Kbar) x • g p) ARLK)
    {c₁ c₂ : Fin (d + 1) → Torus} {m₁ m₂ u₁ u₂ : ℤ} {A₁ A₂ : ℝ}
    (h₁ : IsSample K' c₁ ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ) : Torus) A₁)
    (h₂ : IsSample K' c₂ ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ) : Torus) A₂) :
    IsSample Kbar (TFHE.lweMult B t KSK Ds γ RLK c₁ c₂)
      ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)
      (multErr k N ℓ γ Ds.κ Ds.ε ARLK (packErr d B t AKSK A₁) (packErr d B t AKSK A₂)) := by
  have p₁ := IsSample.packingKS B hB t hK' hKSK h₁
  have p₂ := IsSample.packingKS B hB t hK' hKSK h₂
  have hm := IsSample.glweMult (sc := keyCoeffs Kbar) Ds hγ (fun i j => hK _) hRLK p₁ p₂
  have hx := hm.sampleExtract 0
  rw [constHom_coeff_zero] at hx
  exact hx

/-- **Definition.** The `LWEMult` interface of `TFHE/Bootstrapping/WoP` realized by
[CLOT21, Algorithm 2] with input key equal to the flattened GLWE key `K̄` ([CLOT21,
Algorithm 4, Remark 2]): scales `Δ₁ = u₁/γ`, `Δ₂ = u₂/γ`, `Δ = u₁u₂/γ` (any message bounds). -/
noncomputable def lweMultOfPacking (B : ℕ) (hB : 0 < B) (t : ℕ) {Kbar : Fin (k * N) → ℤ}
    (hK : ∀ x, Kbar x = 0 ∨ Kbar x = 1) (KSK : Fin (k * N) → Fin t → Fin (k + 1) → TN N)
    {AKSK : ℝ}
    (hKSK : ∀ i j, IsSample (trlweKey Kbar) (KSK i j) (constHom (Kbar i • gadgetVal B j)) AKSK)
    {ℓ : ℕ} {g : Fin ℓ → TN N} (Ds : ScalarDecomp ℤ[X] (TN N) ℓ g) {γ : ℕ} (hγ : 0 < γ)
    (RLK : Fin (k * k) → Fin ℓ → Fin (k + 1) → TN N) {ARLK : ℝ}
    (hRLK : ∀ x p, IsSample (trlweKey Kbar) (RLK x p) (quadKeyG (keyCoeffs Kbar) x • g p) ARLK)
    (u₁ u₂ : ℤ) (M₁ M₂ : ℕ) : LWEMult Kbar where
  mult := TFHE.lweMult B t KSK Ds γ RLK
  Δ₁ := u₁ • ((((1 : ℝ) / γ : ℝ)) : Torus)
  Δ₂ := u₂ • ((((1 : ℝ) / γ : ℝ)) : Torus)
  Δ := (u₁ * u₂) • ((((1 : ℝ) / γ : ℝ)) : Torus)
  M₁ := M₁
  M₂ := M₂
  E A₁ A₂ := multErr k N ℓ γ Ds.κ Ds.ε ARLK (packErr (k * N) B t AKSK A₁)
    (packErr (k * N) B t AKSK A₂)
  isSample := fun {c₁ c₂ m₁ m₂ A₁ A₂} _ _ h₁ h₂ => by
    rw [zsmul_zsmul_inv] at h₁ h₂
    rw [zsmul_zsmul_inv]
    exact IsSample.lweMult B hB t hK hK hKSK Ds hγ hRLK h₁ h₂

end TFHE

end FheSchemes
