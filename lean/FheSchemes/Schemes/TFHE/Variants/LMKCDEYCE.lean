import FheSchemes.Schemes.TFHE.Variants.LMKCDEYCanonical

/-!
# Computation-efficient blind rotation for even `α_i`  ([LMKCDEY23, §3.2.2, Algorithm 5])

[LMKCDEY23, §3.2.2]: "We can get rid of additional multiplications for even `α_i` … by using
auxiliary blind rotation keys `brk*_i := RGSW(X^{s_i + s_{i+1}})`, for `i ∈ [0, n − 2]`. The idea
is to find odd `α′_i` such that `∑_i α_i s_i = ∑_i α′_i s′_i`, where `s′_i` is either equal to
`s_i` or to `s_i + s_{i+1}`. First, we assume that `α_0` is odd and set `α′_0 = α_0`, otherwise,
we initially multiply the accumulator by `brk_nsum` and update `α_i ← α_i + 1`. Then at each step
`i`, assuming (by induction) that `α′_i` is odd, … If `α_{i+1}` is odd, we set `s′_i = s_i` and
`α′_{i+1} = α_{i+1}`. Otherwise, we set `s′_i = s_i + s_{i+1}` and balance this by setting
`α′_{i+1} = α_{i+1} − α′_i`. … For the last iteration we always set `s′_{n−1} = s_{n−1}`."

* `cePrime`, `ceSel` : the recursion `α′` and the choice `s′_i = s_i + s_{i+1}`.
* `odd_cePrime` : all `α′_i` are odd if `α_0` is (the paper's induction).
* `sum_cePrime` : `∑ α_i s_i = ∑ α′_i s′_i`.
* `lmkCE`, `IsSample.lmkCE` : Algorithm 5 on `T_N[X]` and its correctness: a sample of
  `f · X^{β + ⟨α, s⟩}` after at most `n + 1` external products and `N − 1` automorphisms
  (worst case; our bound). As in `LMKCDEYCanonical` (module remark), `brk_nsum` is
  `RGSW(X^{g ∑ s_i})`.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

/-- Extension of `α : [n] → ℤ` by `0` to `ℕ`. -/
def ceExt {n : ℕ} (α : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then α ⟨i, h⟩ else 0

/-- **Algorithm** ([LMKCDEY23, §3.2.2]). `α′_0 = α_0`, `α′_{i+1} = α_{i+1} − α′_i` if `α_{i+1}`
is even, else `α_{i+1}`. -/
def cePrime (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | i + 1 => if Even (a (i + 1)) then a (i + 1) - cePrime a i else a (i + 1)

/-- **Algorithm** ([LMKCDEY23, §3.2.2]). `s′_i = s_i + s_{i+1}` iff `i < n − 1` and `α_{i+1}`
is even. -/
def ceSel (a : ℕ → ℤ) (n i : ℕ) : Bool := decide (i + 1 < n ∧ Even (a (i + 1)))

/-- **Theorem** ([LMKCDEY23, §3.2.2], "the value of `α′_{i+1}` is odd, preserving the inductive
hypothesis"). -/
theorem odd_cePrime {a : ℕ → ℤ} (h0 : Odd (a 0)) : ∀ i, Odd (cePrime a i)
  | 0 => h0
  | i + 1 => by
    have ih := odd_cePrime h0 i
    simp only [cePrime]
    split_ifs with he
    · exact he.sub_odd ih
    · exact Int.not_even_iff_odd.1 he

theorem sum_cePrime_aux (a t : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a i * t i =
      ∑ i ∈ Finset.range n, cePrime a i * (t i + if Even (a (i + 1)) then t (i + 1) else 0) +
        cePrime a n * t n := by
  induction n with
  | zero => simp [cePrime]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [cePrime]
    split_ifs <;> ring

/-- **Theorem** ([LMKCDEY23, §3.2.2]). `∑_i α_i s_i = ∑_i α′_i s′_i`. -/
theorem sum_cePrime {n : ℕ} (α t : Fin n → ℤ) :
    ∑ j, α j * t j = ∑ j : Fin n, cePrime (ceExt α) j *
      (t j + if ceSel (ceExt α) n j then ceExt t (j + 1) else 0) := by
  rcases n with _ | n
  · simp
  have L : ∑ j : Fin (n + 1), α j * t j =
      ∑ i ∈ Finset.range (n + 1), ceExt α i * ceExt t i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [ceExt, j.2]
  have R : ∑ j : Fin (n + 1), cePrime (ceExt α) j *
      (t j + if ceSel (ceExt α) (n + 1) j then ceExt t (j + 1) else 0) =
      ∑ i ∈ Finset.range (n + 1), cePrime (ceExt α) i *
        (ceExt t i + if ceSel (ceExt α) (n + 1) i then ceExt t (i + 1) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => cePrime (ceExt α) i *
        (ceExt t i + if ceSel (ceExt α) (n + 1) i then ceExt t (i + 1) else 0))]
    exact Finset.sum_congr rfl fun j _ => by simp [ceExt, j.2]
  rw [L, R, sum_cePrime_aux, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 < n + 1 := by simpa using hi
    simp [ceSel, hi']
  · simp [ceSel]

variable {N : ℕ} [NeZero N] {k ℓ ℓ' : ℕ} {g : Fin ℓ → TN N} {g' : Fin ℓ' → TN N}

/-- The flip test of [LMKCDEY23, Algorithm 5, line 3]: `α_0` is even. -/
def ceFlip {n : ℕ} (α : Fin n → ℤ) : Bool := decide (∃ h : 0 < n, Even (α ⟨0, h⟩))

/-- The exponents after [LMKCDEY23, Algorithm 5, lines 3–5]. -/
def ceAlpha1 {n : ℕ} (α : Fin n → ℤ) : Fin n → ℤ := fun i => α i + if ceFlip α then 1 else 0

/-- The odd exponents `α′` of [LMKCDEY23, Algorithm 5, line 6]. -/
def ceAlpha' {n : ℕ} (α : Fin n → ℤ) : Fin n → ℤ := fun j => cePrime (ceExt (ceAlpha1 α)) j

/-- **Theorem** ([LMKCDEY23, Algorithm 5, line 6]). All `α′_i` are odd. -/
theorem odd_ceAlpha' {n : ℕ} (α : Fin n → ℤ) (j : Fin n) : Odd (ceAlpha' α j) := by
  have hn : 0 < n := Fin.pos j
  refine odd_cePrime ?_ j
  have h0 : ceExt (ceAlpha1 α) 0 = α ⟨0, hn⟩ + if ceFlip α then 1 else 0 := by
    simp [ceExt, hn, ceAlpha1]
  rw [h0]
  by_cases he : Even (α ⟨0, hn⟩)
  · rw [show ceFlip α = true from decide_eq_true ⟨hn, he⟩, if_pos rfl]
    exact he.add_one
  · rw [show ceFlip α = false from decide_eq_false (fun ⟨_, h⟩ => he h)]
    simpa using Int.not_even_iff_odd.1 he

/-- **Algorithm.** [LMKCDEY23, Algorithm 5] (BlindRotateCE, `q = 2N`, any `α_i`), with
`brkStar i = brk*_i = RGSW(X^{s_i + s_{i+1}})`. The `±g^k` data `neg, kk` of the odd exponents
`α′` is supplied by the caller. -/
noncomputable def lmkCE (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') (gg : ℤ) (m : ℕ) {n : ℕ}
    (brk brkStar : Fin n → TGSWSample (TN N) k ℓ) (brknsum : TGSWSample (TN N) k ℓ)
    (akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N) (α : Fin n → ℤ) (neg : Fin n → Bool)
    (kk : Fin n → ℕ) (f : TN N) (β : ℤ) : Fin (k + 1) → TN N :=
  let acc0 : Fin (k + 1) → TN N :=
    trivialSample (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f)
  TFHE.lmkCore (canonicalAut N) D Ds gg m
    (fun j => if ceSel (ceExt (ceAlpha1 α)) n j then brkStar j else brk j) akg akmg neg kk
    (if ceFlip α then extProd D brknsum acc0 else acc0)

/-- BlindRotateCore on `T_N[X]` from an accumulator `X^c · f(X^{−g})`. -/
theorem IsSample.lmkCore_canonical (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') {s : Fin k → ℤ[X]}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : TN N), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : TN N), ‖autRing N t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ)
    (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (hg : gg ^ (m + 1) ≡ 1 [ZMOD (2 * N : ℕ)])
    {n : ℕ} (t : Fin n → ℤ) {brk : Fin n → TGSWSample (TN N) k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (NegacyclicPoly.mono N (t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (autRing N gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (autRing N (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, α j ≡ (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD (2 * N : ℕ)])
    (f : TN N) {acc : Fin (k + 1) → TN N} {c : ℤ} {e : ℝ}
    (hacc : IsSample s acc (NegacyclicPoly.mono N c • aut N (-gg) f) e) :
    IsSample s (TFHE.lmkCore (canonicalAut N) D Ds gg m brk akg akmg neg kk acc)
      (NegacyclicPoly.mono N (∑ j, α j * t j + -gg ^ (2 * m + 1) * c) • f)
      (e + n * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  have h2 := IsSample.lmkCore_rotation (monoAction N) (canonicalAut N) canonicalAut_mono
    (2 * N) mono_smul_eq_of_modEq D Ds hκs hs hκs' hsσ gg hcop hcop.neg_left m hg t hbrk
    hakg hakmg α neg kk hk hα hacc
  have hmsg : (monoAction N).mono (∑ j, α j * t j) •
      ((canonicalAut N).τ gg)^[m] ((canonicalAut N).τ (-gg) (((canonicalAut N).τ gg)^[m]
        (NegacyclicPoly.mono N c • aut N (-gg) f))) =
      NegacyclicPoly.mono N (∑ j, α j * t j + -gg ^ (2 * m + 1) * c) • f := by
    change NegacyclicPoly.mono N _ • (aut N gg)^[m] (aut N (-gg) ((aut N gg)^[m]
      (NegacyclicPoly.mono N c • aut N (-gg) f))) = _
    rw [core_subst hcop, aut_aut (hcop.pow_left.neg_left) hcop.neg_left,
      aut_of_modEq_one (by rw [show -gg ^ (2 * m + 1) * -gg = gg ^ (2 * m + 2) by ring]; exact hg2),
      mono_smul_mono_smul]
  rwa [hmsg] at h2

/-- **Theorem.** [LMKCDEY23, Algorithm 5] (worst case, our bound), with
`brk_nsum = RGSW(X^{g ∑ s_i})` (see `LMKCDEYCanonical`): the output is a sample of
`f · X^{β + ⟨α, s⟩}` after at most `n + 1` external products and `N − 1` automorphisms. -/
theorem IsSample.lmkCE (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') {s : Fin k → ℤ[X]}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : TN N), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : TN N), ‖autRing N t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ)
    (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (hg : gg ^ (m + 1) ≡ 1 [ZMOD (2 * N : ℕ)])
    {n : ℕ} (t : Fin n → ℤ) {brk brkStar : Fin n → TGSWSample (TN N) k ℓ} {Abrk : ℝ}
    (hAbrk : 0 ≤ Abrk)
    (hbrk : ∀ j, IsTGSW s g (brk j) (NegacyclicPoly.mono N (t j)) Abrk)
    (hbrkStar : ∀ j (h : j.1 + 1 < n),
      IsTGSW s g (brkStar j) (NegacyclicPoly.mono N (t j + t ⟨j.1 + 1, h⟩)) Abrk)
    {brknsum : TGSWSample (TN N) k ℓ}
    (hnsum : IsTGSW s g brknsum (NegacyclicPoly.mono N (gg * ∑ j, t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (autRing N gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (autRing N (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, ceAlpha' α j ≡ (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD (2 * N : ℕ)])
    (f : TN N) (β : ℤ) :
    IsSample s (TFHE.lmkCE D Ds gg m brk brkStar brknsum akg akmg α neg kk f β)
      (NegacyclicPoly.mono N (β + ∑ j, α j * t j) • f)
      ((n + 1) * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have hN := lmkMulNoise_nonneg (D := D) hκs hAbrk
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  set a := ceExt (ceAlpha1 α) with ha
  -- the selected keys encrypt `X^{s′_j}`
  set t' : Fin n → ℤ := fun j => t j + if ceSel a n j then ceExt t (j + 1) else 0 with ht'
  have hbrk' : ∀ j : Fin n, IsTGSW s g (if ceSel a n j then brkStar j else brk j)
      (NegacyclicPoly.mono N (t' j)) Abrk := by
    intro j
    by_cases hj : ceSel a n j
    · have h1 : j.1 + 1 < n := by simp only [ceSel, decide_eq_true_eq] at hj; exact hj.1
      have : ceExt t (j + 1) = t ⟨j.1 + 1, h1⟩ := by simp [ceExt, h1]
      simp only [hj, if_true, ht', this]
      exact hbrkStar j h1
    · simp only [hj, Bool.false_eq_true, if_false, ht', add_zero]
      exact hbrk j
  have hsum : ∑ j, ceAlpha' α j * t' j = ∑ j, ceAlpha1 α j * t j :=
    (sum_cePrime (ceAlpha1 α) t).symm
  have h0 := IsSample.trivial s (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f)
  unfold TFHE.lmkCE
  have hα1 : ∀ j, ceAlpha1 α j = α j + if ceFlip α then 1 else 0 := fun j => rfl
  cases hfl : ceFlip α
  · simp only [hfl, Bool.false_eq_true, ite_false, add_zero] at hα1 ⊢
    have key := IsSample.lmkCore_canonical D Ds hκs hs hκs' hsσ gg hcop m hg t' hbrk'
      hakg hakmg (ceAlpha' α) neg kk hk hα f h0
    have hE : ∑ j, ceAlpha' α j * t' j + -gg ^ (2 * m + 1) * (-gg * β) ≡ β + ∑ j, α j * t j
        [ZMOD (2 * N : ℕ)] := by
      have hB := hg2.mul_right β
      rw [one_mul] at hB
      rw [hsum, show -gg ^ (2 * m + 1) * (-gg * β) = gg ^ (2 * m + 2) * β by ring, add_comm β,
        Finset.sum_congr rfl fun j _ => by rw [hα1 j]]
      exact Int.ModEq.add_left _ hB
    have hm := mono_smul_eq_of_modEq _ _ hE f
    change NegacyclicPoly.mono N _ • f = NegacyclicPoly.mono N _ • f at hm
    rw [hm] at key
    exact key.mono (by nlinarith)
  · simp only [hfl, ite_true] at hα1 ⊢
    have h1 := IsSample.extProd D hκs hs hnsum zero_le_one
      (fun w => by rw [one_mul]; exact norm_mono_smul_le _ w) h0
    rw [mono_smul_mono_smul] at h1
    have key := IsSample.lmkCore_canonical D Ds hκs hs hκs' hsσ gg hcop m hg t' hbrk'
      hakg hakmg (ceAlpha' α) neg kk hk hα f h1
    have hE : ∑ j, ceAlpha' α j * t' j + -gg ^ (2 * m + 1) * (gg * ∑ j, t j + -gg * β) ≡
        β + ∑ j, α j * t j [ZMOD (2 * N : ℕ)] := by
      have hB := hg2.mul_right β
      have hS := hg2.mul_right (∑ j, t j)
      rw [one_mul] at hB hS
      have hsum' : ∑ j, ceAlpha1 α j * t j = ∑ j, α j * t j + ∑ j, t j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hα1 j]; ring
      rw [hsum, hsum']
      calc ∑ j, α j * t j + ∑ j, t j + -gg ^ (2 * m + 1) * (gg * ∑ j, t j + -gg * β)
          = ∑ j, α j * t j + ∑ j, t j + (gg ^ (2 * m + 2) * β - gg ^ (2 * m + 2) * ∑ j, t j) := by
            ring
        _ ≡ ∑ j, α j * t j + ∑ j, t j + (β - ∑ j, t j) [ZMOD (2 * N : ℕ)] :=
            Int.ModEq.add_left _ (hB.sub hS)
        _ = β + ∑ j, α j * t j := by ring
    have hm := mono_smul_eq_of_modEq _ _ hE f
    change NegacyclicPoly.mono N _ • f = NegacyclicPoly.mono N _ • f at hm
    rw [hm] at key
    refine key.mono (le_of_eq ?_)
    unfold lmkMulNoise; ring

end TFHE

end FheSchemes
