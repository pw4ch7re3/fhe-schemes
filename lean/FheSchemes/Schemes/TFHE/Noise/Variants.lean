import FheSchemes.Schemes.TFHE.Noise.BlindRotate
import FheSchemes.Schemes.TFHE.Variants.LMKCDEYCanonical

/-!
# Average-case noise of the LMKCDEY and FINAL blind rotations
([LMKCDEY23, §4.2, Table 1]; [BIPPS22, §4.3 Lemmas 4–5, Corollary 1, §5])

Both papers add variances step by step ([LMKCDEY23, §4.2]: "the variance `σ_acc²` can be
estimated as `σ_⊙²` multiplied by the number of `⊙` operations"; [BIPPS22, Lemma 5]:
`Var(err(c')) ≤ N ℓ γ² ∑ Var(g_i) + Var(g₀) + 4ς²`). We state the random part in the
subgaussian form of `TFHE/Noise/BlindRotate`, as a process whose step `i` adds coefficient
`k_i` of `∑_r u_r E_r` for fresh row errors `E` and digits `u` chosen from the past. The index
`k_i` and any sign may depend on `i`: later monomial products `X^{s_j}` and automorphisms
`ψ_t` act on earlier errors by signed permutations of the coefficients, fixed once the key and
the input are fixed, and a sign is absorbed into the digits.

* `mixedKernel`, `isSubgaussian_mixedRotateError` : two kinds of steps (external products with
  `R₁` rows, digits `≤ β₁`, `α₁`-subgaussian key errors; key switchings with `R₂`, `β₂`, `α₂`);
  after `n₁ + n₂` steps the error is `√(α₀² + n₁ R₁ N β₁² α₁² + n₂ R₂ N β₂² α₂²)`-subgaussian.
* `isSubgaussian_lmkRotateError` : [LMKCDEY23, Algorithm 3 / §4.2]: `n` products `acc ⊛ brk_j`
  (`R₁ = (k+1) ℓ` rows) and `N − 1` automorphisms (`R₂ = k ℓ'` rows of `ak`).
  *Modelling assumption* (the independence heuristic of [LMKCDEY23, §4.2] and [DM15, MP21]):
  the error of `ak_{±g}` is drawn afresh at each use. In the algorithm the same `ak_g` is used
  `N − 2` times, so this is a heuristic, unlike the `brk_j` (each used once).
* `isSubgaussian_finalRotateError` : [BIPPS22, Algorithm 2 lines 3–5, §5]: `n` NGS products
  with the CMux key `bsk_{i,0} (X^{c_i} − 1) + bsk_{i,1} (X^{−c_i} − 1)`, as `R = 2ℓ` fresh
  rows (both keys used once) with digits `d (X^{±c} − 1)` bounded by `2β`; this gives
  `√(α₀² + 8 n ℓ N β² α²)`, a factor 2 above BIPPS22's `4 n N ℓ γ² Var(bsk)` because we bound
  digits coefficientwise instead of by `‖X^c − 1‖₂² = 2`.
* `isSubgaussian_lmkStepsError` and its instances `isSubgaussian_lmkRoundToOddError`
  ([LMKCDEY23, Algorithm 7]: `n` products, `2m+1` automorphisms, i.e. `N − 1` for
  `g^{N/2} ≡ 1`), `isSubgaussian_lmkNsumError` ([LMKCDEY23, Algorithm 6]: `n + 1` products,
  the extra one with `brk_nsum`), `isSubgaussian_lmkMEError` ([LMKCDEY23, Algorithm 4]:
  `n + [flip] + |{i : α′_i even}|` products) and `isSubgaussian_lmkMEError_le` (the same with
  `≤ (3n+2)/2` products, from `two_mul_card_even_alpha'_le`). This matches the count of
  [LMKCDEY23, §4.2, Table 1] (`σ_acc² = σ_⊙² · #⊙`, a `⊛` being two `⊙`s through its
  `(k+1) ℓ` rows). In Algorithm 4 the key `brk_i` of an even `α′_i` is used twice (in the core
  and in the last loop), so there the independence heuristic also covers `brk`.
* `prob_mixedRotateError_le` : the failure probability.
-/

namespace FheSchemes

namespace TFHE

open PMF

variable {N : ℕ} [NeZero N] {R₁ R₂ : ℕ}

/-- **Definition.** Step `i` of a mixed blind rotation: an external-product step (`typ i`) or a
key-switching step, adding coefficient `idx i` of the fresh contribution. -/
noncomputable def mixedKernel {S : Type*} (typ : ℕ → Bool) (χ₁ χ₂ : PMF ℤ)
    (u₁ : ℕ → S → Fin R₁ → Fin N → ℤ) (next₁ : ℕ → S → (Fin (R₁ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin R₂ → Fin N → ℤ) (next₂ : ℕ → S → (Fin (R₂ * N) → ℤ) → S)
    (idx : ℕ → Fin N) (i : ℕ) (s : S) : PMF (S × ℤ) :=
  if typ i then brKernel χ₁ (u₁ i) (next₁ i) (idx i) s else brKernel χ₂ (u₂ i) (next₂ i) (idx i) s

/-- **Theorem.** Mixed blind rotation, random part (subgaussian form, our statement). -/
theorem isSubgaussian_mixedRotateError {S : Type*} (typ : ℕ → Bool) {χ₁ χ₂ : PMF ℤ}
    {α₁ α₂ β₁ β₂ α₀ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hχ₁ : IsSubgaussian α₁ χ₁) (hχ₂ : IsSubgaussian α₂ χ₂)
    (u₁ : ℕ → S → Fin R₁ → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β₁)
    (next₁ : ℕ → S → (Fin (R₁ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin R₂ → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β₂)
    (next₂ : ℕ → S → (Fin (R₂ * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) {T n₁ n₂ : ℕ}
    (hn₁ : ((Finset.range T).filter fun i => typ i = true).card = n₁) (hT : T = n₁ + n₂) :
    IsSubgaussian (√(α₀ ^ 2 + n₁ * (R₁ * N * β₁ ^ 2 * α₁ ^ 2) + n₂ * (R₂ * N * β₂ ^ 2 * α₂ ^ 2)))
      ((procDist P (mixedKernel typ χ₁ χ₂ u₁ next₁ u₂ next₂ idx) T).map Prod.snd) := by
  set b₁ := β₁ * α₁ * √((R₁ * N : ℕ) : ℝ)
  set b₂ := β₂ * α₂ * √((R₂ * N : ℕ) : ℝ)
  have h := isSubgaussian_procDist_sum (β := fun i => if typ i then b₁ else b₂)
    (K := mixedKernel typ χ₁ χ₂ u₁ next₁ u₂ next₂ idx) hP
    (fun i s => by
      unfold mixedKernel
      by_cases hi : typ i = true
      · simp only [hi, ↓reduceIte]
        rw [brKernel_map_snd]
        exact isSubgaussian_extProdError hα₁ hβ₁ hχ₁ (u₁ i s) (hu₁ i s) (idx i)
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        rw [brKernel_map_snd]
        exact isSubgaussian_extProdError hα₂ hβ₂ hχ₂ (u₂ i s) (hu₂ i s) (idx i)) T
  convert h using 2
  have hsum : ∑ i ∈ Finset.range T, (if typ i then b₁ else b₂) ^ 2 =
      n₁ * b₁ ^ 2 + n₂ * b₂ ^ 2 := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun i => typ i = true)
    rw [Finset.card_range, hn₁] at hc
    have hn₂ : ((Finset.range T).filter fun i => ¬typ i = true).card = n₂ := by omega
    simp_rw [apply_ite (fun x : ℝ => x ^ 2)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hn₁, hn₂, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsum]
  simp only [b₁, b₂, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast; ring

/-- **Theorem.** [LMKCDEY23, Algorithm 3, §4.2] (subgaussian form, our statement, under the
independence heuristic for the automorphism keys): `n` products `acc ⊛ brk_j` with
`(k+1) ℓ` rows and `N − 1` automorphisms with `k ℓ'` rows give
`√(α₀² + n (k+1) ℓ N β² α² + (N − 1) k ℓ' N β'² α'²)`. -/
theorem isSubgaussian_lmkRotateError {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) {n : ℕ}
    (hn : ((Finset.range (n + (N - 1))).filter fun i => typ i = true).card = n) :
    IsSubgaussian (√(α₀ ^ 2 + n * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        ((N - 1 : ℕ) : ℝ) * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx) (n + (N - 1))).map Prod.snd) :=
  isSubgaussian_mixedRotateError typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂ idx hP hn rfl

/-- **Theorem.** [BIPPS22, Algorithm 2 lines 3–5, Lemma 5, §5] (subgaussian form, our
statement): `n` NGS products with the CMux keys, `2ℓ` fresh rows per step and digits
`≤ 2β`, give `√(α₀² + 8 n ℓ N β² α²)`. -/
theorem isSubgaussian_finalRotateError {S : Type*} (ℓ : ℕ) {χ : PMF ℤ} {α β α₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hχ : IsSubgaussian α χ)
    (u : ℕ → S → Fin (2 * ℓ) → Fin N → ℤ) (hu : ∀ i s r j, |(u i s r j : ℝ)| ≤ 2 * β)
    (next : ℕ → S → (Fin (2 * ℓ * N) → ℤ) → S) (k : Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n : ℕ) :
    IsSubgaussian (√(α₀ ^ 2 + 8 * n * ℓ * N * β ^ 2 * α ^ 2))
      ((procDist P (fun i => brKernel χ (u i) (next i) k) n).map Prod.snd) := by
  have h := isSubgaussian_blindRotateError hα (by positivity) hχ u hu next k hP n
  convert h using 3
  push_cast; ring

/-- **Theorem.** Failure probability of the mixed blind rotation (our statement). -/
theorem prob_mixedRotateError_le {S : Type*} (typ : ℕ → Bool) {χ₁ χ₂ : PMF ℤ}
    {α₁ α₂ β₁ β₂ α₀ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hχ₁ : IsSubgaussian α₁ χ₁) (hχ₂ : IsSubgaussian α₂ χ₂)
    (u₁ : ℕ → S → Fin R₁ → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β₁)
    (next₁ : ℕ → S → (Fin (R₁ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin R₂ → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β₂)
    (next₂ : ℕ → S → (Fin (R₂ * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hα₀ : 0 < α₀) (hP : IsSubgaussian α₀ (P.map Prod.snd)) {T n₁ n₂ : ℕ}
    (hn₁ : ((Finset.range T).filter fun i => typ i = true).card = n₁) (hT : T = n₁ + n₂)
    {x : ℝ} (hx : 0 ≤ x) :
    prob ((procDist P (mixedKernel typ χ₁ χ₂ u₁ next₁ u₂ next₂ idx) T).map Prod.snd)
        {z | x ≤ |(z : ℝ)|} ≤
      2 * Real.exp (-(x ^ 2 / (2 * (α₀ ^ 2 + n₁ * (R₁ * N * β₁ ^ 2 * α₁ ^ 2) +
        n₂ * (R₂ * N * β₂ ^ 2 * α₂ ^ 2))))) := by
  have hpos : 0 < α₀ ^ 2 + n₁ * (R₁ * N * β₁ ^ 2 * α₁ ^ 2) + n₂ * (R₂ * N * β₂ ^ 2 * α₂ ^ 2) := by
    positivity
  have h := prob_le_abs_le (isSubgaussian_mixedRotateError typ hα₁ hα₂ hβ₁ hβ₂ hχ₁ hχ₂ u₁ hu₁
    next₁ u₂ hu₂ next₂ idx hP hn₁ hT) (Real.sqrt_pos.mpr hpos) hx
  rwa [Real.sq_sqrt hpos.le] at h

/-! ### LMKCDEY Algorithms 4, 6, 7 -/

/-- **Theorem.** LMKCDEY blind rotation with `n₁` products `acc ⊛ brk` (`(k+1) ℓ` rows) and
`n₂` automorphisms (`k ℓ'` rows), in any order (subgaussian form, our statement, under the
independence heuristic of [LMKCDEY23, §4.2]). -/
theorem isSubgaussian_lmkStepsError {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n₁ n₂ : ℕ)
    (hn : ((Finset.range (n₁ + n₂)).filter fun i => typ i = true).card = n₁) :
    IsSubgaussian (√(α₀ ^ 2 + n₁ * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        n₂ * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx) (n₁ + n₂)).map Prod.snd) :=
  isSubgaussian_mixedRotateError typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂ idx hP hn rfl

/-- **Theorem.** [LMKCDEY23, Algorithm 7, §4.2] (BlindRotateRoundToOdd; subgaussian form, our
statement): `n` products and the `2m + 1` automorphisms of `IsSample.lmkRoundToOdd`. -/
theorem isSubgaussian_lmkRoundToOddError {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n m : ℕ)
    (hn : ((Finset.range (n + (2 * m + 1))).filter fun i => typ i = true).card = n) :
    IsSubgaussian (√(α₀ ^ 2 + n * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        ((2 * m + 1 : ℕ) : ℝ) * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx) (n + (2 * m + 1))).map
        Prod.snd) :=
  isSubgaussian_lmkStepsError k ℓ ℓ' typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂ idx hP
    n (2 * m + 1) hn

/-- **Theorem.** [LMKCDEY23, Algorithm 6, §4.2] (BlindRotateOptim; subgaussian form, our
statement): `n + 1` products (the first with `brk_nsum`) and `2m + 1` automorphisms. -/
theorem isSubgaussian_lmkNsumError {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) (n m : ℕ)
    (hn : ((Finset.range (n + 1 + (2 * m + 1))).filter fun i => typ i = true).card = n + 1) :
    IsSubgaussian (√(α₀ ^ 2 + ((n + 1 : ℕ) : ℝ) * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        ((2 * m + 1 : ℕ) : ℝ) * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx) (n + 1 + (2 * m + 1))).map
        Prod.snd) :=
  isSubgaussian_lmkStepsError k ℓ ℓ' typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂ idx hP
    (n + 1) (2 * m + 1) hn

/-- The number of products in [LMKCDEY23, Algorithm 4]: `n` in the core, one with `brk_nsum`
when the exponents were flipped, one per even `α′_i` in the last loop. -/
def lmkMESteps {n : ℕ} (α : Fin n → ℤ) : ℕ :=
  n + (if lmkFlip α then 1 else 0) + (Finset.univ.filter fun i => Even (lmkAlpha' α i)).card

/-- **Theorem.** `2 · #products ≤ 3n + 2` in [LMKCDEY23, Algorithm 4]. -/
theorem two_mul_lmkMESteps_le {n : ℕ} (α : Fin n → ℤ) : 2 * lmkMESteps α ≤ 3 * n + 2 := by
  have h := two_mul_card_even_alpha'_le α
  have hf : (if lmkFlip α then 1 else 0) ≤ 1 := by split_ifs <;> omega
  unfold lmkMESteps; omega

/-- **Theorem.** [LMKCDEY23, Algorithm 4, §4.2] (BlindRotateME; subgaussian form, our
statement): `lmkMESteps α` products and `2m + 1` automorphisms. -/
theorem isSubgaussian_lmkMEError {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) {n : ℕ} (a : Fin n → ℤ) (m : ℕ)
    (hn : ((Finset.range (lmkMESteps a + (2 * m + 1))).filter fun i => typ i = true).card =
      lmkMESteps a) :
    IsSubgaussian (√(α₀ ^ 2 + (lmkMESteps a : ℝ) * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        ((2 * m + 1 : ℕ) : ℝ) * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx)
        (lmkMESteps a + (2 * m + 1))).map Prod.snd) :=
  isSubgaussian_lmkStepsError k ℓ ℓ' typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂ idx hP
    (lmkMESteps a) (2 * m + 1) hn

/-- **Theorem.** [LMKCDEY23, Algorithm 4] with the data-independent count `(3n+2)/2`
(subgaussian form, our statement). -/
theorem isSubgaussian_lmkMEError_le {S : Type*} (k ℓ ℓ' : ℕ) (typ : ℕ → Bool)
    {χ χ' : PMF ℤ} {α α' β β' α₀ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hχ : IsSubgaussian α χ) (hχ' : IsSubgaussian α' χ')
    (u₁ : ℕ → S → Fin ((k + 1) * ℓ) → Fin N → ℤ) (hu₁ : ∀ i s r j, |(u₁ i s r j : ℝ)| ≤ β)
    (next₁ : ℕ → S → (Fin ((k + 1) * ℓ * N) → ℤ) → S)
    (u₂ : ℕ → S → Fin (k * ℓ') → Fin N → ℤ) (hu₂ : ∀ i s r j, |(u₂ i s r j : ℝ)| ≤ β')
    (next₂ : ℕ → S → (Fin (k * ℓ' * N) → ℤ) → S) (idx : ℕ → Fin N)
    {P : PMF (S × ℤ)} (hP : IsSubgaussian α₀ (P.map Prod.snd)) {n : ℕ} (a : Fin n → ℤ) (m : ℕ)
    (hn : ((Finset.range (lmkMESteps a + (2 * m + 1))).filter fun i => typ i = true).card =
      lmkMESteps a) :
    IsSubgaussian (√(α₀ ^ 2 + ((3 * n + 2 : ℕ) : ℝ) / 2 * (((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2) +
        ((2 * m + 1 : ℕ) : ℝ) * ((k * ℓ' : ℕ) * N * β' ^ 2 * α' ^ 2)))
      ((procDist P (mixedKernel typ χ χ' u₁ next₁ u₂ next₂ idx)
        (lmkMESteps a + (2 * m + 1))).map Prod.snd) := by
  refine (isSubgaussian_lmkMEError k ℓ ℓ' typ hα hα' hβ hβ' hχ hχ' u₁ hu₁ next₁ u₂ hu₂ next₂
    idx hP a m hn).mono ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h2 : (2 * lmkMESteps a : ℕ) ≤ 3 * n + 2 := two_mul_lmkMESteps_le a
  have h2' : (lmkMESteps a : ℝ) ≤ ((3 * n + 2 : ℕ) : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have : ((2 * lmkMESteps a : ℕ) : ℝ) ≤ ((3 * n + 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this ⊢; linarith
  have hX : (0 : ℝ) ≤ ((k + 1) * ℓ : ℕ) * N * β ^ 2 * α ^ 2 := by positivity
  nlinarith

end TFHE

end FheSchemes
