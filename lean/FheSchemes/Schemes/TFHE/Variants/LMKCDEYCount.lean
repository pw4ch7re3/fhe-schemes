import FheSchemes.Schemes.TFHE.Variants.LMKCDEYWindow

/-!
# Number of automorphisms in windowed blind rotation  ([LMKCDEY23, §4.1])

[LMKCDEY23, §4.1]: "by storing `w` automorphism keys `{ak_{g^u}}_{u∈[1,w]}`, we can reduce the
number of automorphism applications to `κ + (N−κ)/w ≤ (1 − 1/w)k + (1/w)N` … the total number
of automorphism applications is always bounded by `(1 − 1/w)n + (1/w)N`. On average, using
`k ≈ N(1 − e^{−n/N})`, the expected number of automorphism applications reduces to
`N(1 − (1 − 1/w)·e^{−n/N})`", where `k` is the number of non-empty sets `I_ℓ^±` and, for
uniform independent `α_i`, "the expected number of nonempty sets is `N(1 − (1 − 1/N)^n)`".

* `lmkAutCount` : the number of `Auto_{g^v}` calls made by `lmkPhaseW` (one half of
  Algorithm 3 with window `w`).
* `IsSample.lmkPhaseW_count`, `IsSample.lmkCoreW_count` : the error bound of Algorithm 3 with
  window `w` charged per automorphism actually applied (instead of `N − 1`).
* `lmkAutCount_le` : `w · count ≤ (w − 1)·F + m + v`, `F` the number of forced flushes
  (non-empty next level, or the last iteration).
* `lmkForced_le` : `F ≤ 1 + |{j : sign_j = b}|`; hence `lmkCoreW_autCount_le`:
  `w · #automorphisms ≤ (w − 1)(n + 2) + N + w − 2` for `N = 2m + 2`, the exact form of the
  paper's `(1 − 1/w)n + N/w` (the paper's count omits the `Auto_{−g}` and the forced flushes
  at `ℓ = 1`).
* `sum_card_nonempty` : over all `N^n` maps `α : [n] → ι` (`|ι| = N`, the sets `I_ℓ^±`), the
  number of non-empty fibres sums to `N(N^n − (N − 1)^n)`, i.e. the expectation
  `N(1 − (1 − 1/N)^n)` for uniform `α` (`expected_card_nonempty`).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k ℓ ℓ' : ℕ}
  {g : Fin ℓ → M} {g' : Fin ℓ' → M}

/-- **Definition.** The number of automorphisms applied by `lmkPhaseW … b m v`. -/
def lmkAutCount (w : ℕ) {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, v =>
    if (∃ j, neg j = b ∧ kk j = m) ∨ v + 1 = w ∨ m = 0 then lmkAutCount w neg kk b m 0 + 1
    else lmkAutCount w neg kk b m (v + 1)

/-- **Theorem.** The windowed phase with its error charged per applied automorphism. -/
theorem IsSample.lmkPhaseW_count (X : MonoAction R M) (A : AutAction R M)
    (hX : ∀ t, A.Adm t → ∀ e (w : M), A.τ t (X.mono e • w) = X.mono (t * e) • A.τ t w)
    (D : GadgetDecomp R M k ℓ g) (Ds : ScalarDecomp R M ℓ' g') {s : Fin k → R}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : M), ‖A.σ t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ) (w : ℕ)
    (hadm : ∀ u, 1 ≤ u → u ≤ w → A.Adm (gg ^ u))
    (hpow : ∀ u, 1 ≤ u → u ≤ w → ∀ x : M, A.τ (gg ^ u) x = (A.τ gg)^[u] x) {n : ℕ}
    (t : Fin n → ℤ) {brk : Fin n → TGSWSample M k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (X.mono (t j)) Abrk)
    {akg : ℕ → Fin k → Fin ℓ' → Fin (k + 1) → M} {Aak : ℝ}
    (hakg : ∀ u, 1 ≤ u → u ≤ w → ∀ i p, IsSample s (akg u i p) (A.σ (gg ^ u) (s i) • g' p) Aak)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    ∀ {v : ℕ} {acc : Fin (k + 1) → M} {E : ℤ} {μ : M} {η : ℝ}, v < w → (m = 0 → v = 0) →
      (0 < v → ∀ j, ¬(neg j = b ∧ kk j = m)) →
      IsSample s acc (X.mono E • μ) η →
      IsSample s (TFHE.lmkPhaseW A D Ds gg w brk akg neg kk b m v acc)
        (X.mono (gg ^ m * (gg ^ v * E) +
            ∑ l ∈ Finset.range m, gg ^ (l + 1) * lmkS t neg kk b (l + 1)) •
          (A.τ gg)^[m] ((A.τ gg)^[v] μ))
        (η + (∑ l ∈ Finset.range m, lmkC neg kk b (l + 1)) * lmkMulNoise D κs Abrk +
          lmkAutCount w neg kk b m v * lmkAutNoise k Ds κs' Aak) := by
  induction m with
  | zero =>
    intro v acc E μ η _ hv0 _ h
    obtain rfl := hv0 rfl
    simpa [TFHE.lmkPhaseW, lmkAutCount] using h
  | succ m ih =>
    intro v acc E μ η hvw _ hvE h
    have h1 := IsSample.lmkLevel X D hκs hs h t hbrk (fun j => decide (neg j = b ∧ kk j = m + 1))
    rw [X.mono_smul_mono_smul] at h1
    set S := ∑ j, if decide (neg j = b ∧ kk j = m + 1) then t j else 0 with hSdef
    have hS : gg ^ v * S = S := by
      rcases Nat.eq_zero_or_pos v with hv | hv
      · rw [hv, pow_zero, one_mul]
      · have : S = 0 := Finset.sum_eq_zero fun j _ => by simp [hvE hv j]
        rw [this, mul_zero]
    have hSl : lmkS t neg kk b (m + 1) = S := rfl
    simp only [TFHE.lmkPhaseW, lmkAutCount]
    split_ifs with hflush
    · have hu1 : 1 ≤ v + 1 := Nat.le_add_left 1 v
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
      rw [Finset.sum_range_succ, lmkC]; push_cast; ring
    · push_neg at hflush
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
      refine h3.mono (le_of_eq ?_)
      rw [Finset.sum_range_succ, lmkC]; ring

/-- **Theorem.** [LMKCDEY23, Algorithm 3] with window `w ≥ 1` (worst case; our bound), with the
error charged per automorphism applied: `lmkAutCount … true m 0 + 1 + lmkAutCount … false m 0`
key switchings. -/
theorem IsSample.lmkCoreW_count (X : MonoAction R M) (A : AutAction R M)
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
    {Aak : ℝ}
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
        (lmkAutCount w neg kk true m 0 + 1 + lmkAutCount w neg kk false m 0) *
          lmkAutNoise k Ds κs' Aak) := by
  have h0 : IsSample s acc (X.mono 0 • μ) η := by rwa [X.mono_zero_smul]
  have h1 := IsSample.lmkPhaseW_count X A hX D Ds hκs hs hκs' hsσ gg w hadm hpow t hbrk
    hakg neg kk true m (v := 0) hw (fun _ => rfl) (fun h => absurd h (lt_irrefl 0)) h0
  simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h1
  have h2 := IsSample.lmkLevel X D hκs hs h1 t hbrk (fun j => decide (neg j = true ∧ kk j = 0))
  rw [X.mono_smul_mono_smul] at h2
  have h3 := IsSample.autoKS A Ds hmgg hκs' (hsσ (-gg)) h2 hakmg
  rw [hX (-gg) hmgg] at h3
  have h4 := IsSample.lmkPhaseW_count X A hX D Ds hκs hs hκs' hsσ gg w hadm hpow t hbrk
    hakg neg kk false m (v := 0) hw (fun _ => rfl) (fun h => absurd h (lt_irrefl 0)) h3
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
  simp only [lmkC, lmkAutNoise, Finset.sum_mul, add_mul]
  ring

/-- **Definition.** The forced flushes among the iterations `ℓ = m, …, 1`: those whose next
level `ℓ − 1` is non-empty or is `0`. -/
def lmkForced {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun l => l = 0 ∨ ∃ j, neg j = b ∧ kk j = l).card

theorem lmkForced_succ {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    lmkForced neg kk b (m + 1) =
      lmkForced neg kk b m + if (m = 0 ∨ ∃ j, neg j = b ∧ kk j = m) then 1 else 0 := by
  unfold lmkForced
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- **Theorem** ([LMKCDEY23, §4.1], exact form). One windowed phase applies at most
`κ + (m − κ)/w` automorphisms, `κ` the number of forced flushes:
`w · count ≤ (w − 1) · κ + m + v`. -/
theorem lmkAutCount_le (w : ℕ) (hw : 1 ≤ w) {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (b : Bool) (m : ℕ) : ∀ v, v < w →
      w * lmkAutCount w neg kk b m v ≤ (w - 1) * lmkForced neg kk b m + m + v := by
  induction m with
  | zero => intro v _; simp [lmkAutCount]
  | succ m ih =>
    intro v hv
    rw [lmkForced_succ]
    simp only [lmkAutCount]
    by_cases hf : (m = 0 ∨ ∃ j, neg j = b ∧ kk j = m)
    · have := ih 0 (by omega)
      have hc : (∃ j, neg j = b ∧ kk j = m) ∨ v + 1 = w ∨ m = 0 := by
        rcases hf with h | h
        exacts [Or.inr (Or.inr h), Or.inl h]
      rw [if_pos hc, if_pos hf, mul_add, mul_add, mul_one, mul_one]
      omega
    · rw [if_neg hf, add_zero]
      by_cases hw' : v + 1 = w
      · rw [if_pos (Or.inr (Or.inl hw'))]
        have := ih 0 (by omega)
        rw [mul_add, mul_one]; omega
      · have hc : ¬((∃ j, neg j = b ∧ kk j = m) ∨ v + 1 = w ∨ m = 0) := by
          rintro (h | h | h)
          exacts [hf (Or.inr h), hw' h, hf (Or.inl h)]
        rw [if_neg hc]
        have := ih (v + 1) (by omega)
        omega

/-- **Theorem.** The forced flushes are at most `1 + |{j : sign_j = b}|` (each non-empty level
`ℓ ≥ 1` contains some `j`). -/
theorem lmkForced_le {n : ℕ} (neg : Fin n → Bool) (kk : Fin n → ℕ) (b : Bool) (m : ℕ) :
    lmkForced neg kk b m ≤ 1 + (Finset.univ.filter fun j => neg j = b).card := by
  unfold lmkForced
  have hsub : (Finset.range m).filter (fun l => l = 0 ∨ ∃ j, neg j = b ∧ kk j = l) ⊆
      insert 0 ((Finset.univ.filter fun j => neg j = b).image kk) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    rcases hl.2 with h | ⟨j, hj, rfl⟩
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_image_le (s := Finset.univ.filter fun j => neg j = b) (f := kk)
  omega

/-- **Theorem** ([LMKCDEY23, §4.1]: "the total number of automorphism applications is always
bounded by `(1 − 1/w)n + (1/w)N`", exact form). For `N/2 = m + 1`, Algorithm 3 with window
`w` applies `T` automorphisms with `w · T ≤ (w − 1)(n + 2) + N + w − 2`. -/
theorem lmkCoreW_autCount_le (w : ℕ) (hw : 1 ≤ w) {n : ℕ} (neg : Fin n → Bool)
    (kk : Fin n → ℕ) (m : ℕ) :
    w * (lmkAutCount w neg kk true m 0 + 1 + lmkAutCount w neg kk false m 0) ≤
      (w - 1) * (n + 2) + (2 * m + 2) + w - 2 := by
  have h1 := lmkAutCount_le w hw neg kk true m 0 hw
  have h2 := lmkAutCount_le w hw neg kk false m 0 hw
  have f1 := lmkForced_le neg kk true m
  have f2 := lmkForced_le neg kk false m
  have hn := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => neg j = true)
  rw [Finset.card_univ, Fintype.card_fin] at hn
  have hnf : (Finset.univ.filter fun j => neg j = false).card =
      (Finset.univ.filter fun j => ¬ neg j = true).card := by
    simp
  have hF : lmkForced neg kk true m + lmkForced neg kk false m ≤ n + 2 := by omega
  have := Nat.mul_le_mul_left (w - 1) hF
  rw [mul_add, mul_add, mul_one]
  have hw1 : (w - 1) * (lmkForced neg kk true m + lmkForced neg kk false m) =
      (w - 1) * lmkForced neg kk true m + (w - 1) * lmkForced neg kk false m := mul_add _ _ _
  omega

/-- **Theorem** ([LMKCDEY23, §4.1], counting form of "the expected number of nonempty sets is
`N(1 − (1 − 1/N)^n)`"). Summed over all maps `α : [n] → ι` with `|ι| = N`, the number of
values hit is `N(N^n − (N − 1)^n)`. -/
theorem sum_card_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∑ α : Fin n → ι, (Finset.univ.filter fun l => ∃ j, α j = l).card =
      Fintype.card ι * (Fintype.card ι ^ n - (Fintype.card ι - 1) ^ n) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hl : ∀ l : ι, ∑ α : Fin n → ι, (if ∃ j, α j = l then 1 else 0) =
      Fintype.card ι ^ n - (Fintype.card ι - 1) ^ n := by
    intro l
    rw [← Finset.card_filter]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → ι)))
      (fun α => ∃ j, α j = l)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hc
    have hnot : (Finset.univ.filter fun α : Fin n → ι => ¬ ∃ j, α j = l).card =
        (Fintype.card ι - 1) ^ n := by
      have : (Finset.univ.filter fun α : Fin n → ι => ¬ ∃ j, α j = l) =
          Fintype.piFinset fun _ => Finset.univ.erase l := by
        ext α; simp [Fintype.mem_piFinset]
      rw [this, Fintype.card_piFinset]
      simp [Finset.card_erase_of_mem]
    omega
  simp only [hl, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Theorem** ([LMKCDEY23, §4.1]). For `α` uniform on `ι^n` (`|ι| = N ≥ 1`), the expected
number of non-empty sets is `N(1 − (1 − 1/N)^n)`. -/
theorem expected_card_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    (∑ α : Fin n → ι, ((Finset.univ.filter fun l => ∃ j, α j = l).card : ℝ)) /
        (Fintype.card ι : ℝ) ^ n =
      Fintype.card ι * (1 - (1 - 1 / (Fintype.card ι : ℝ)) ^ n) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [← Nat.cast_sum, sum_card_nonempty, Nat.cast_mul,
    Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) n), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub h1]
  rw [one_sub_div hN.ne', div_pow]
  field_simp
  ring

end TFHE

end FheSchemes
