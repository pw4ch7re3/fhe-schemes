import FheSchemes.Schemes.TFHE.Variants.RingKeySwitch

/-!
# Automorphism-based blind rotation  ([LMKCDEY23, §3.1, Algorithm 3])

Lee–Micciancio–Kim–Choi–Deryabin–Eom–Yoo replace the exponent arithmetic of AP/GINX by ring
automorphisms. For `q = 2N` and odd `α_i`, write `α_i = ± g^{k_i} (mod 2N)` with
`k_i ∈ [0, N/2)` (`ℤ_{2N}^* = ⟨g⟩ × ⟨−1⟩`, e.g. `g = 5`), and let `I_ℓ^±` collect the indices
with `α_i = ± g^ℓ`. With keys `brk_i = RGSW(X^{s_i})` and `ak_g`, `ak_{−g}`, Algorithm 3 runs

```
for ℓ = N/2−1 .. 1:  for j ∈ I_ℓ^−: acc ← acc ⊛ brk_j;   acc ← Auto_g(acc)
for j ∈ I_0^−: acc ← acc ⊛ brk_j;                         acc ← Auto_{−g}(acc)
for ℓ = N/2−1 .. 1:  for j ∈ I_ℓ^+: acc ← acc ⊛ brk_j;   acc ← Auto_g(acc)
for j ∈ I_0^+: acc ← acc ⊛ brk_j
```

This file formalizes Algorithm 3 with window size `w = 1` (every iteration applies `Auto_g`;
larger windows only merge consecutive automorphisms). The loop count `N/2 − 1` is the
parameter `m` (so `N/2 = m + 1`), and `acc ⊛ brk_j` is the external product `brk_j ⊡ acc`.

* `IsSample.lmkCore` : the exact exponent bookkeeping. Over the integers the message becomes
  `X^E · Φ(μ)` with `E = ∑_ℓ g^ℓ S_ℓ^+ − g^{N/2} ∑_ℓ g^ℓ S_ℓ^−` (`S_ℓ^± = ∑_{j ∈ I_ℓ^±} s_j`) and
  `Φ = ψ_g^{N/2−1} ∘ ψ_{−g} ∘ ψ_g^{N/2−1}`, after `n` external products and `N − 1`
  automorphisms ([LMKCDEY23, §3.1]: "The number of RLWE ⊛ RGSW multiplications is n, and the
  number of automorphisms is N − 1").
* `IsSample.lmkCore_rotation` : with `g^{N/2} ≡ 1`, `α_i ≡ ±g^{k_i} (mod 2N)` and `X^{2N}`
  acting trivially, `E` may be replaced by `⟨α, s⟩`.

The algorithms for even `α_i` are in `Variants/LMKCDEYCanonical` (Algorithms 4, 6, 7) and
`Variants/LMKCDEYCE` (Algorithm 5). The automorphisms are
abstract (`AutAction`), with the monomial rule `ψ_t(X^e v) = X^{te} ψ_t(v)` as a hypothesis.
LMKCDEY23 analyses variances; the bounds here are our worst-case counterparts.
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ ℓ' : ℕ}
  {g : Fin ℓ → M} {g' : Fin ℓ' → M}

/-- **Algorithm.** One level of [LMKCDEY23, Algorithm 3]: `acc ← acc ⊛ brk_j` for every `j`
selected by `sel` (i.e. `j ∈ I_ℓ^±`), in increasing order of `j`. -/
def lmkLevel (D : GadgetDecomp R M k ℓ g) {n : ℕ} (brk : Fin n → TGSWSample M k ℓ)
    (sel : Fin n → Bool) (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  Fin.foldl n (fun acc j => if sel j then extProd D (brk j) acc else acc) acc

/-- Error added by one `acc ⊛ brk_j` with a monomial key (our bound, [CGGI20, Theorem 3.13]
with `‖X^{s_j}‖ = 1`). -/
abbrev lmkMulNoise (D : GadgetDecomp R M k ℓ g) (κs Abrk : ℝ) : ℝ :=
  (k + 1) * ℓ * D.κ * Abrk + (1 + k * κs) * D.ε

theorem lmkMulNoise_nonneg (D : GadgetDecomp R M k ℓ g) {κs Abrk : ℝ} (hκs : 0 ≤ κs)
    (hA : 0 ≤ Abrk) : 0 ≤ lmkMulNoise D κs Abrk := by
  have := D.κ_nonneg; have := D.ε_nonneg
  unfold lmkMulNoise; positivity

/-- Error added by one `Auto_t` (our bound, `IsSample.autoKS`). -/
abbrev lmkAutNoise (k : ℕ) (Ds : ScalarDecomp R M ℓ' g') (κs' Aak : ℝ) : ℝ :=
  k * ℓ' * Ds.κ * Aak + k * κs' * Ds.ε

theorem IsSample.lmkLevel (X : MonoAction R M) (D : GadgetDecomp R M k ℓ g) {s : Fin k → R}
    {κs : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk) (sel : Fin n → Bool) :
    IsSample s (TFHE.lmkLevel D brk sel acc)
      (X.mono (∑ j, if sel j then t j else 0) • μ)
      (η + (∑ j, if sel j then (1 : ℝ) else 0) * lmkMulNoise D κs Abrk) := by
  induction n with
  | zero => simpa [TFHE.lmkLevel, X.mono_zero_smul] using hacc
  | succ n ih =>
    have ih' := ih (fun j => t j.castSucc) (brk := fun j => brk j.castSucc)
      (fun j => hbrk j.castSucc) (fun j => sel j.castSucc)
    unfold TFHE.lmkLevel at ih' ⊢
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    cases hsel : sel (Fin.last n)
    · simpa using ih'
    · simp only [if_true]
      have key := IsSample.extProd D hκs hs (hbrk (Fin.last n)) zero_le_one
        (fun m => by rw [one_mul]; exact X.norm_mono_smul_le _ _) ih'
      rw [X.mono_smul_mono_smul] at key
      convert key using 1
      · rw [add_comm]
      · unfold lmkMulNoise; ring

/-- **Algorithm.** The `m` iterations `ℓ = m, m−1, …, 1` of one half of
[LMKCDEY23, Algorithm 3] (lines 3–9 for `b = true`, i.e. `I_ℓ^−`; lines 13–19 for
`b = false`, i.e. `I_ℓ^+`), with window `w = 1`. `neg j` says `α_j = −g^{k_j}`. -/
def lmkPhase (A : AutAction R M) (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g')
    (gg : ℤ) {n : ℕ} (brk : Fin n → TGSWSample M k ℓ) (akg : Fin k → Fin ℓ' → Fin (k + 1) → M)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) :
    ℕ → (Fin (k + 1) → M) → Fin (k + 1) → M
  | 0, acc => acc
  | m + 1, acc => lmkPhase A D Ds gg brk akg neg kk b m
      (autoKS A Ds gg akg (lmkLevel D brk (fun j => decide (neg j = b ∧ kk j = m + 1)) acc))

/-- `S_ℓ^±`: the sum of the secrets in `I_ℓ^±`. -/
def lmkS {n : ℕ} (t : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (l : ℕ) : ℤ :=
  ∑ j, if decide (neg j = b ∧ kk j = l) then t j else 0

/-- `|I_ℓ^±|`. -/
def lmkC {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (l : ℕ) : ℝ :=
  ∑ j, if decide (neg j = b ∧ kk j = l) then (1 : ℝ) else 0

/-- Hypotheses shared by the theorems below: the monomial rule for automorphisms, bounds on the
automorphism and RGSW keys. -/
theorem IsSample.lmkPhase (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (hgg : A.Adm gg) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg : Fin k → Fin ℓ' → Fin (k + 1) → M} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (A.σ gg (s i) • g' p) Aak)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    ∀ {acc : Fin (k + 1) → M} {E : ℤ} {w : M} {η : ℝ},
      IsSample s acc (X.mono E • w) η →
      IsSample s (TFHE.lmkPhase A D Ds gg brk akg neg kk b m acc)
        (X.mono (gg ^ m * E + ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1)) •
          (A.τ gg)^[m] w)
        (η + ∑ l ∈ Finset.range m,
          (lmkC neg kk b (l + 1) * lmkMulNoise D κs Abrk + lmkAutNoise k Ds κs' Aak)) := by
  induction m with
  | zero =>
    intro acc E w η h
    simpa [TFHE.lmkPhase] using h
  | succ m ih =>
    intro acc E w η h
    have h1 := IsSample.lmkLevel X D hκs hs h t hbrk
      (fun j => decide (neg j = b ∧ kk j = m + 1))
    rw [X.mono_smul_mono_smul] at h1
    have h2 := IsSample.autoKS A Ds hgg hκs' (hsσ gg) h1 hakg
    rw [hX gg hgg] at h2
    have h3 := ih h2
    simp only [TFHE.lmkPhase]
    have e1 : gg ^ (m + 1) * E +
        ∑ l ∈ Finset.range (m + 1), gg ^ (l + 1) * lmkS t neg kk b (l + 1) =
        gg ^ m * (gg * ((∑ j, if decide (neg j = b ∧ kk j = m + 1) then t j else 0) + E)) +
          ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) := by
      rw [Finset.sum_range_succ, lmkS]; ring
    rw [e1, Function.iterate_succ_apply]
    refine h3.mono (le_of_eq ?_)
    rw [Finset.sum_range_succ, lmkC]; unfold lmkAutNoise; ring

/-- **Algorithm.** [LMKCDEY23, Algorithm 3] (BlindRotateCore) with window `w = 1`, for
`N/2 = m + 1`. -/
def lmkCore (A : AutAction R M) (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g')
    (gg : ℤ) (m : ℕ) {n : ℕ} (brk : Fin n → TGSWSample M k ℓ)
    (akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → M) (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  let a1 := lmkPhase A D Ds gg brk akg neg kk true m acc
  let a2 := autoKS A Ds (-gg) akmg
    (lmkLevel D brk (fun j => decide (neg j = true ∧ kk j = 0)) a1)
  let a3 := lmkPhase A D Ds gg brk akg neg kk false m a2
  lmkLevel D brk (fun j => decide (neg j = false ∧ kk j = 0)) a3

theorem sum_range_lmkS {n : ℕ} (t : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (b : Bool) (gg : ℤ) (m : ℕ) :
    lmkS t neg kk b 0 + ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) =
      ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk b l := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]

theorem sum_range_lmkC {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    lmkC neg kk b 0 + ∑ l ∈ Finset.range m, lmkC neg kk b (l + 1) =
      ∑ l ∈ Finset.range (m + 1), lmkC neg kk b l := by
  rw [Finset.sum_range_succ', add_comm]

/-- **Theorem.** Correctness of [LMKCDEY23, Algorithm 3] (`w = 1`), exact exponent form
(worst case; our bound). From a sample of `μ`, BlindRotateCore outputs a sample of
`X^E · Φ(μ)` with `E = ∑_ℓ g^ℓ S_ℓ^+ − g^{m+1} ∑_ℓ g^ℓ S_ℓ^−` and
`Φ = ψ_g^m ∘ ψ_{−g} ∘ ψ_g^m`, after `∑_ℓ |I_ℓ^±|` external products and `2m + 1 = N − 1`
automorphisms. -/
theorem IsSample.lmkCore (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (hgg : A.Adm gg)
    (hmgg : A.Adm (-gg)) (m : ℕ) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → M} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (A.σ gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (A.σ (-gg) (s i) • g' p) Aak)
    (neg : Fin n → Bool) (kk : Fin n → ℕ)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) :
    IsSample s (TFHE.lmkCore A D Ds gg m brk akg akmg neg kk acc)
      (X.mono (∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk false l -
          gg ^ (m + 1) * ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk true l) •
        (A.τ gg)^[m] (A.τ (-gg) ((A.τ gg)^[m] μ)))
      (η + (∑ l ∈ Finset.range (m + 1), lmkC neg kk true l +
          ∑ l ∈ Finset.range (m + 1), lmkC neg kk false l) * lmkMulNoise D κs Abrk +
        (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have h0 : IsSample s acc (X.mono 0 • μ) η := by rwa [X.mono_zero_smul]
  have h1 := IsSample.lmkPhase X A hX D Ds hκs hs hκs' hsσ gg hgg t hbrk hakg neg kk true m h0
  have h2 := IsSample.lmkLevel X D hκs hs h1 t hbrk (fun j => decide (neg j = true ∧ kk j = 0))
  rw [X.mono_smul_mono_smul] at h2
  have h3 := IsSample.autoKS A Ds hmgg hκs' (hsσ (-gg)) h2 hakmg
  rw [hX (-gg) hmgg] at h3
  have h4 := IsSample.lmkPhase X A hX D Ds hκs hs hκs' hsσ gg hgg t hbrk hakg neg kk false m h3
  have h5 := IsSample.lmkLevel X D hκs hs h4 t hbrk (fun j => decide (neg j = false ∧ kk j = 0))
  rw [X.mono_smul_mono_smul] at h5
  simp only [TFHE.lmkCore]
  have e1 : ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk false l -
        gg ^ (m + 1) * ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk true l =
      (∑ j, if decide (neg j = false ∧ kk j = 0) then t j else 0) +
        (gg ^ m * (-gg * ((∑ j, if decide (neg j = true ∧ kk j = 0) then t j else 0) +
            (gg ^ m * 0 + ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk true (l + 1)))) +
          ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk false (l + 1)) := by
    rw [← sum_range_lmkS t neg kk false gg m, ← sum_range_lmkS t neg kk true gg m]
    simp only [lmkS]
    ring
  rw [e1]
  refine h5.mono (le_of_eq ?_)
  rw [← sum_range_lmkC neg kk true m, ← sum_range_lmkC neg kk false m]
  simp only [lmkC, lmkAutNoise, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_mul, add_mul]
  push_cast
  ring

theorem sum_range_pow_mul_lmkS {n : ℕ} (t : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (b : Bool) (gg : ℤ) (m : ℕ) (hk : ∀ j, kk j ≤ m) :
    ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk b l =
      ∑ j, if neg j = b then gg ^ kk j * t j else 0 := by
  simp only [lmkS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hb : neg j = b
  · have hj : kk j ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hk j))
    simp [hb, Finset.sum_ite_eq', hj, eq_comm]
  · simp [hb]

theorem sum_range_lmkC_add {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (m : ℕ)
    (hk : ∀ j, kk j ≤ m) :
    ∑ l ∈ Finset.range (m + 1), lmkC neg kk true l +
      ∑ l ∈ Finset.range (m + 1), lmkC neg kk false l = n := by
  have h : ∀ b, ∑ l ∈ Finset.range (m + 1), lmkC neg kk b l =
      ∑ j, if neg j = b then (1 : ℝ) else 0 := by
    intro b
    simp only [lmkC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : neg j = b
    · have hj : kk j ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hk j))
      simp [hb, Finset.sum_ite_eq', hj, eq_comm]
    · simp [hb]
  rw [h, h, ← Finset.sum_add_distrib]
  have : ∀ j : Fin n, ((if neg j = true then (1 : ℝ) else 0) +
      if neg j = false then (1 : ℝ) else 0) = 1 := by
    intro j; cases neg j <;> simp
  simp [this]

/-- **Theorem.** [LMKCDEY23, §3.1] (worst case; our bound): if `g^{N/2} ≡ 1`,
`α_i ≡ ±g^{k_i} (mod 2N)` with `k_i < N/2`, and `X^a` depends only on `a mod 2N`, then
BlindRotateCore turns a sample of `μ` into a sample of `X^{⟨α, s⟩} · Φ(μ)`, with error
`≤ η + n · (mult. error) + (N − 1) · (automorphism error)`. Here `q2N = 2N`, `N/2 = m + 1`. -/
theorem IsSample.lmkCore_rotation (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (q2N : ℕ) (hper : ∀ a b : ℤ, a ≡ b [ZMOD q2N] → ∀ v : M, X.mono a • v = X.mono b • v)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (hgg : A.Adm gg)
    (hmgg : A.Adm (-gg)) (m : ℕ)
    (hg : gg ^ (m + 1) ≡ 1 [ZMOD q2N]) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → M} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (A.σ gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (A.σ (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, α j ≡ (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD q2N])
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) :
    IsSample s (TFHE.lmkCore A D Ds gg m brk akg akmg neg kk acc)
      (X.mono (∑ j, α j * t j) • (A.τ gg)^[m] (A.τ (-gg) ((A.τ gg)^[m] μ)))
      (η + n * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have key := IsSample.lmkCore X A hX D Ds hκs hs hκs' hsσ gg hgg hmgg m t hbrk hakg hakmg neg kk hacc
  rw [sum_range_lmkC_add neg kk m hk, sum_range_pow_mul_lmkS t neg kk false gg m hk,
    sum_range_pow_mul_lmkS t neg kk true gg m hk] at key
  rw [hper _ _ ?_]
  · exact key
  rw [← ZMod.intCast_eq_intCast_iff] at hg ⊢
  have hα' : ∀ j, (α j : ZMod q2N) = if neg j then -(gg : ZMod q2N) ^ kk j
      else (gg : ZMod q2N) ^ kk j := by
    intro j
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (hα j)
    rw [this]; split_ifs <;> push_cast <;> rfl
  push_cast at hg ⊢
  rw [hg, one_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hα' j]
  cases neg j <;> simp

end TFHE

end FheSchemes
