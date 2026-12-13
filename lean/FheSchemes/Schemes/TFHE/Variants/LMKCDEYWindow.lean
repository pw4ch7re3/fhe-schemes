import FheSchemes.Schemes.TFHE.Variants.LMKCDEY
import FheSchemes.Schemes.TFHE.Variants.CanonicalAut

/-!
# Windowed automorphism blind rotation  ([LMKCDEY23, §3.1, Algorithm 3, window `w`])

Algorithm 3 of LMKCDEY23 keeps a counter `v` of pending `Auto_g` applications and only applies
`Auto_{g^v}` (with key `ak_{g^v}`, `v ∈ [1, w]`) when the next set `I_{ℓ−1}^±` is nonempty, when
`v = w`, or at `ℓ = 1` (lines 6–9 and 16–19):

```
v ← v + 1
if (I_{ℓ−1} ≠ ∅ or v = w or ℓ = 1) then acc ← Auto_{g^v}(acc, ak_{g^v}); v ← 0
```

* `lmkPhaseW` : one half of Algorithm 3 with window `w` (state `(acc, v)`).
* `IsSample.lmkPhaseW` : the invariant. While `v > 0` the next level is empty, so postponing
  the automorphisms does not change the message; with `ψ_{g^u} = ψ_g^u` (`u ≤ w`) the result has
  exactly the message of the `w = 1` phase (`IsSample.lmkPhase`) and at most its error (each
  skipped automorphism removes one key-switching error).
* `lmkCoreW`, `IsSample.lmkCoreW`, `IsSample.lmkCoreW_rotation` : Algorithm 3 with window `w`,
  same message `X^{⟨α, s⟩} · Φ(μ)` as `w = 1`.
* `canonicalAut_pow` : on `T_N[X]`, `ψ_{g^u} = ψ_g^u` holds for every `u`
  (`Common/NegacyclicAut.aut_iterate`), so the window hypothesis is met.

The count of automorphisms with keys `{ak_{g^u}}_{u ≤ w}` ([LMKCDEY23, §4.1]) and the error
bound charged per applied automorphism are in `Variants/LMKCDEYCount`; the bound here is the
`w = 1` one, which is an upper bound (worst case; the paper gives variances).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ ℓ' : ℕ}
  {g : Fin ℓ → M} {g' : Fin ℓ' → M}

/-- **Algorithm.** One half of [LMKCDEY23, Algorithm 3] with window `w` (lines 3–9 for
`b = true`, lines 13–19 for `b = false`). The first argument counts the remaining iterations
`ℓ = m, …, 1`, the second is the counter `v` of pending automorphisms; `akg u` is `ak_{g^u}`. -/
def lmkPhaseW (A : AutAction R M) (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g')
    (gg : ℤ) (w : ℕ) {n : ℕ} (brk : Fin n → TGSWSample M k ℓ)
    (akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M) (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (b : Bool) : ℕ → ℕ → (Fin (k + 1) → M) → Fin (k + 1) → M
  | 0, _, acc => acc
  | m + 1, v, acc =>
    let a := lmkLevel D brk (fun j => decide (neg j = b ∧ kk j = m + 1)) acc
    if (∃ j, neg j = b ∧ kk j = m) ∨ v + 1 = w ∨ m = 0 then
      lmkPhaseW A D Ds gg w brk akg neg kk b m 0 (autoKS A Ds (gg ^ (v + 1)) (akg (v + 1)) a)
    else lmkPhaseW A D Ds gg w brk akg neg kk b m (v + 1) a

theorem lmkAutNoise_nonneg (k : ℕ) (Ds : ScalarDecomp R M ℓ' g') {κs' Aak : ℝ} (hκs' : 0 ≤ κs')
    (hA : 0 ≤ Aak) : 0 ≤ lmkAutNoise k Ds κs' Aak := by
  have := Ds.κ_nonneg; have := Ds.ε_nonneg
  unfold lmkAutNoise; positivity

/-- **Theorem.** Invariant of the windowed phase (worst case; our bound). With `v` pending
automorphisms (`v < w`, the next level empty if `v > 0`, and `v = 0` once no iteration is left),
the output carries the message of the `w = 1` phase started from `ψ_g^v`. -/
theorem IsSample.lmkPhaseW (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (w : ℕ)
    (hadm : ∀ u, 1 ≤ u → u ≤ w → A.Adm (gg ^ u))
    (hpow : ∀ u, 1 ≤ u → u ≤ w → ∀ x : M, A.τ (gg ^ u) x = (A.τ gg)^[u] x) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M} {Aak : ℝ} (hAak : 0 ≤ Aak)
    (hakg : ∀ u, 1 ≤ u → u ≤ w → ∀ i p, IsSample s (akg u i p) (A.σ (gg ^ u) (s i) • g' p) Aak)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    ∀ {v : ℕ} {acc : Fin (k + 1) → M} {E : ℤ} {μ : M} {η : ℝ}, v < w → (m = 0 → v = 0) →
      (0 < v → ∀ j, ¬(neg j = b ∧ kk j = m)) →
      IsSample s acc (X.mono E • μ) η →
      IsSample s (TFHE.lmkPhaseW A D Ds gg w brk akg neg kk b m v acc)
        (X.mono (gg ^ m * (gg ^ v * E) +
            ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1)) •
          (A.τ gg)^[m] ((A.τ gg)^[v] μ))
        (η + ∑ l ∈ Finset.range m,
          (lmkC neg kk b (l + 1) * lmkMulNoise D κs Abrk + lmkAutNoise k Ds κs' Aak)) := by
  induction m with
  | zero =>
    intro v acc E μ η _ hv0 _ h
    obtain rfl := hv0 rfl
    simpa [TFHE.lmkPhaseW] using h
  | succ m ih =>
    intro v acc E μ η hvw _ hvE h
    have h1 := IsSample.lmkLevel X D hκs hs h t hbrk (fun j => decide (neg j = b ∧ kk j = m + 1))
    rw [X.mono_smul_mono_smul] at h1
    set S := ∑ j, if decide (neg j = b ∧ kk j = m + 1) then t j else 0 with hSdef
    -- postponed automorphisms commute with an empty level
    have hS : gg ^ v * S = S := by
      rcases Nat.eq_zero_or_pos v with hv | hv
      · rw [hv, pow_zero, one_mul]
      · have : S = 0 := Finset.sum_eq_zero fun j _ => by simp [hvE hv j]
        rw [this, mul_zero]
    have hSl : lmkS t neg kk b (m + 1) = S := rfl
    have hnn := lmkAutNoise_nonneg k Ds hκs' hAak (κs' := κs')
    simp only [TFHE.lmkPhaseW]
    split_ifs with hflush
    · -- flush: `Auto_{g^{v+1}}`
      have hu1 : 1 ≤ v + 1 := Nat.le_add_left 1 v
      have hu2 : v + 1 ≤ w := hvw
      have h2 := IsSample.autoKS A Ds (hadm _ hu1 hu2) hκs' (hsσ _) h1 (hakg _ hu1 hu2)
      rw [hX _ (hadm _ hu1 hu2), hpow _ hu1 hu2] at h2
      have h3 := ih (v := 0) (Nat.pos_of_ne_zero (by omega)) (fun _ => rfl)
        (fun h => absurd h (lt_irrefl 0)) h2
      have e1 : gg ^ m * (gg ^ 0 * (gg ^ (v + 1) * (S + E))) +
            ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) =
          gg ^ (m + 1) * (gg ^ v * E) +
            ∑ l ∈ Finset.range (m + 1), gg ^ (l + 1) * lmkS t neg kk b (l + 1) := by
        rw [Finset.sum_range_succ, hSl]
        have : gg ^ (v + 1) * S = gg * S := by rw [pow_succ, mul_comm (gg ^ v), mul_assoc, hS]
        calc _ = gg ^ m * (gg ^ (v + 1) * S) + gg ^ m * (gg ^ (v + 1) * E) +
              ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) := by ring
          _ = _ := by rw [this]; ring
      rw [e1, Function.iterate_zero_apply, ← Function.iterate_add_apply] at h3
      rw [← Function.iterate_add_apply, show m + 1 + v = m + (v + 1) by omega]
      refine h3.mono (le_of_eq ?_)
      rw [Finset.sum_range_succ, lmkC]; ring
    · -- postpone: `v ← v + 1`
      push_neg at hflush
      obtain ⟨hne, hvw', hm⟩ := hflush
      have h3 := ih (v := v + 1) (by omega) (fun h => absurd h hm)
        (fun _ j hj => hne j hj.1 hj.2) h1
      have e1 : gg ^ m * (gg ^ (v + 1) * (S + E)) +
            ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) =
          gg ^ (m + 1) * (gg ^ v * E) +
            ∑ l ∈ Finset.range (m + 1), gg ^ (l + 1) * lmkS t neg kk b (l + 1) := by
        rw [Finset.sum_range_succ, hSl]
        have : gg ^ (v + 1) * S = gg * S := by rw [pow_succ, mul_comm (gg ^ v), mul_assoc, hS]
        calc _ = gg ^ m * (gg ^ (v + 1) * S) + gg ^ m * (gg ^ (v + 1) * E) +
              ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1) := by ring
          _ = _ := by rw [this]; ring
      rw [e1, ← Function.iterate_add_apply] at h3
      rw [← Function.iterate_add_apply, show m + 1 + v = m + (v + 1) by omega]
      refine h3.mono ?_
      rw [Finset.sum_range_succ, lmkC]
      have := hnn
      linarith

/-- **Algorithm.** [LMKCDEY23, Algorithm 3] (BlindRotateCore) with window `w`, `N/2 = m + 1`;
`akg u = ak_{g^u}` for `u ∈ [1, w]`, `akmg = ak_{−g}`. -/
def lmkCoreW (A : AutAction R M) (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g')
    (gg : ℤ) (w m : ℕ) {n : ℕ} (brk : Fin n → TGSWSample M k ℓ)
    (akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M) (akmg : Fin k → Fin ℓ' → Fin (k + 1) → M)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (acc : Fin (k + 1) → M) : Fin (k + 1) → M :=
  let a1 := lmkPhaseW A D Ds gg w brk akg neg kk true m 0 acc
  let a2 := autoKS A Ds (-gg) akmg
    (lmkLevel D brk (fun j => decide (neg j = true ∧ kk j = 0)) a1)
  let a3 := lmkPhaseW A D Ds gg w brk akg neg kk false m 0 a2
  lmkLevel D brk (fun j => decide (neg j = false ∧ kk j = 0)) a3

/-- **Theorem.** Correctness of [LMKCDEY23, Algorithm 3] with window `w ≥ 1` (worst case; our
bound): the same message as `IsSample.lmkCore` (window `1`), with at most its error. -/
theorem IsSample.lmkCoreW (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (w : ℕ) (hw : 1 ≤ w)
    (hadm : ∀ u, 1 ≤ u → u ≤ w → A.Adm (gg ^ u))
    (hpow : ∀ u, 1 ≤ u → u ≤ w → ∀ x : M, A.τ (gg ^ u) x = (A.τ gg)^[u] x)
    (hmgg : A.Adm (-gg)) (m : ℕ) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M} {akmg : Fin k → Fin ℓ' → Fin (k + 1) → M}
    {Aak : ℝ} (hAak : 0 ≤ Aak)
    (hakg : ∀ u, 1 ≤ u → u ≤ w → ∀ i p, IsSample s (akg u i p) (A.σ (gg ^ u) (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (A.σ (-gg) (s i) • g' p) Aak)
    (neg : Fin n → Bool) (kk : Fin n → ℕ)
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) :
    IsSample s (TFHE.lmkCoreW A D Ds gg w m brk akg akmg neg kk acc)
      (X.mono (∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk false l -
          gg ^ (m + 1) * ∑ l ∈ Finset.range (m + 1), gg ^ l * lmkS t neg kk true l) •
        (A.τ gg)^[m] (A.τ (-gg) ((A.τ gg)^[m] μ)))
      (η + (∑ l ∈ Finset.range (m + 1), lmkC neg kk true l +
          ∑ l ∈ Finset.range (m + 1), lmkC neg kk false l) * lmkMulNoise D κs Abrk +
        (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have h0 : IsSample s acc (X.mono 0 • μ) η := by rwa [X.mono_zero_smul]
  have h1 := IsSample.lmkPhaseW X A hX D Ds hκs hs hκs' hsσ gg w hadm hpow t hbrk
    hAak hakg neg kk true m (v := 0) hw (fun _ => rfl) (fun h => absurd h (lt_irrefl 0)) h0
  simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h1
  have h2 := IsSample.lmkLevel X D hκs hs h1 t hbrk (fun j => decide (neg j = true ∧ kk j = 0))
  rw [X.mono_smul_mono_smul] at h2
  have h3 := IsSample.autoKS A Ds hmgg hκs' (hsσ (-gg)) h2 hakmg
  rw [hX (-gg) hmgg] at h3
  have h4 := IsSample.lmkPhaseW X A hX D Ds hκs hs hκs' hsσ gg w hadm hpow t hbrk
    hAak hakg neg kk false m (v := 0) hw (fun _ => rfl) (fun h => absurd h (lt_irrefl 0)) h3
  simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h4
  have h5 := IsSample.lmkLevel X D hκs hs h4 t hbrk (fun j => decide (neg j = false ∧ kk j = 0))
  rw [X.mono_smul_mono_smul] at h5
  simp only [TFHE.lmkCoreW]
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

/-- **Theorem.** [LMKCDEY23, §3.1, Algorithm 3] with window `w` (worst case; our bound): the
conclusion of `IsSample.lmkCore_rotation`, `X^{⟨α, s⟩} · Φ(μ)`, for the windowed algorithm. -/
theorem IsSample.lmkCoreW_rotation (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (q2N : ℕ) (hper : ∀ a b : ℤ, a ≡ b [ZMOD q2N] → ∀ v : M, X.mono a • v = X.mono b • v)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (w : ℕ) (hw : 1 ≤ w)
    (hadm : ∀ u, 1 ≤ u → u ≤ w → A.Adm (gg ^ u))
    (hpow : ∀ u, 1 ≤ u → u ≤ w → ∀ x : M, A.τ (gg ^ u) x = (A.τ gg)^[u] x)
    (hmgg : A.Adm (-gg)) (m : ℕ)
    (hg : gg ^ (m + 1) ≡ 1 [ZMOD q2N]) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M} {akmg : Fin k → Fin ℓ' → Fin (k + 1) → M}
    {Aak : ℝ} (hAak : 0 ≤ Aak)
    (hakg : ∀ u, 1 ≤ u → u ≤ w → ∀ i p, IsSample s (akg u i p) (A.σ (gg ^ u) (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (A.σ (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, α j ≡ (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD q2N])
    {acc : Fin (k + 1) → M} {μ : M} {η : ℝ} (hacc : IsSample s acc μ η) :
    IsSample s (TFHE.lmkCoreW A D Ds gg w m brk akg akmg neg kk acc)
      (X.mono (∑ j, α j * t j) • (A.τ gg)^[m] (A.τ (-gg) ((A.τ gg)^[m] μ)))
      (η + n * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have key := IsSample.lmkCoreW X A hX D Ds hκs hs hκs' hsσ gg w hw hadm hpow hmgg m t hbrk hAak
    hakg hakmg neg kk hacc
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

/-- **Theorem.** On `T_N[X]`, `ψ_{g^u} = ψ_g^u` for odd `g`: the window hypothesis `hpow` of
`IsSample.lmkCoreW` holds for the concrete automorphisms. -/
theorem canonicalAut_pow {N : ℕ} [NeZero N] {gg : ℤ} (hg : (canonicalAut N).Adm gg) (u : ℕ)
    (x : TN N) : (canonicalAut N).τ (gg ^ u) x = ((canonicalAut N).τ gg)^[u] x :=
  (NegacyclicPoly.aut_iterate hg u x).symm

end TFHE

end FheSchemes
