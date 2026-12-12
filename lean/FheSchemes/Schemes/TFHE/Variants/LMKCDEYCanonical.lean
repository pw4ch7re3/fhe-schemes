import FheSchemes.Schemes.TFHE.Variants.LMKCDEY
import FheSchemes.Schemes.TFHE.Variants.CanonicalAut

/-!
# LMKCDEY blind rotation on `T_N[X]`  ([LMKCDEY23, §3.1–3.3, Algorithms 6, 7])

On the concrete ring `T_N[X]` (`canonicalAut`), the abstract hypotheses of
`IsSample.lmkCore_rotation` hold, and the substitution `Φ = ψ_g^m ∘ ψ_{−g} ∘ ψ_g^m` collapses
to `ψ_{−g^{2m+1}}`. This gives the full blind rotations:

* `IsSample.lmkRoundToOdd` : [LMKCDEY23, Algorithm 7] (all `α_i` odd, `q = 2N`):
  from `acc = (0, f(X^{−g}) · X^{−gβ})`, BlindRotateCore returns a sample of `f · X^{β + ⟨α, s⟩}`.
* `IsSample.lmkNsum` : [LMKCDEY23, Algorithm 6] (`q = N`): `acc = (0, f(X^{−g}) X^{−2gβ})`,
  `acc ← acc ⊛ brk_nsum`, then BlindRotateCore on `α′ = 2α + 1`, giving `f · X^{2(β + ⟨α, s⟩)}`.
* `five_pow_two_pow` : `5^{2^k} ≡ 1 (mod 2^{k+2})`, so `g = 5` satisfies `g^{N/2} ≡ 1 (mod 2N)`
  for `N = 2^ν` ([LMKCDEY23, §3.1]: `ℤ_{2N}^* ≅ ⟨5⟩ × ⟨−1⟩`).

**Remark (brk_nsum).** BlindRotateCore applies `Φ` to the initial accumulator content (the
paper's own formula `f′(X^{−g^{N/2−1}})`), so a rotation by `X^c` applied *before* the core
ends up as `X^{−g^{N−1} c} = X^{−g^{-1} c}`. With `brk_nsum = RGSW(X^{−∑ s_i})` as written in
[LMKCDEY23, §3.2.1 and Algorithms 4, 6], the output would be off by `X^{(1 + g^{-1}) ∑ s_i}`.
We therefore take `brk_nsum = RGSW(X^{g ∑ s_i})`, which the theorem shows to be correct;
equivalently one may multiply by `RGSW(X^{−∑ s_i})` after the core.

The bounds are our worst-case counterparts of the paper's variance estimates.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

variable {N : ℕ} [NeZero N] {k ℓ ℓ' : ℕ} {g : Fin ℓ → TN N} {g' : Fin ℓ' → TN N}

/-- **Theorem.** `5^{2^k} ≡ 1 (mod 2^{k+2})`. -/
theorem five_pow_two_pow (k : ℕ) : (5 : ℤ) ^ 2 ^ k ≡ 1 [ZMOD 2 ^ (k + 2)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨z, hz⟩ := Int.ModEq.dvd ih.symm
    refine Int.ModEq.symm (Int.modEq_of_dvd ⟨z + 2 ^ (k + 1) * z ^ 2, ?_⟩)
    rw [pow_succ 2 k, pow_mul, show (5 : ℤ) ^ 2 ^ k = 1 + 2 ^ (k + 2) * z by linarith]
    ring

/-- The message substitution of BlindRotateCore on `T_N[X]`. -/
theorem core_subst {gg : ℤ} (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (e : ℤ) (w : TN N) :
    (aut N gg)^[m] (aut N (-gg) ((aut N gg)^[m] (NegacyclicPoly.mono N e • w))) =
      NegacyclicPoly.mono N (-gg ^ (2 * m + 1) * e) • aut N (-gg ^ (2 * m + 1)) w := by
  have hm : IsCoprime (gg ^ m) (2 * N : ℕ) := hcop.pow_left
  have hn : IsCoprime (-gg) (2 * N : ℕ) := hcop.neg_left
  rw [aut_iterate hcop, aut_iterate hcop, aut_mono_smul hm, aut_mono_smul hn,
    aut_mono_smul hm, aut_aut hn hm, aut_aut hm (hn.mul_left hm)]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- **Theorem.** [LMKCDEY23, Algorithm 7] (BlindRotateRoundToOdd; worst case, our bound). -/
theorem IsSample.lmkRoundToOdd (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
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
    (f : TN N) (β : ℤ) :
    IsSample s (TFHE.lmkCore (canonicalAut N) D Ds gg m brk akg akmg neg kk
        (trivialSample (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f)))
      (NegacyclicPoly.mono N (β + ∑ j, α j * t j) • f)
      (n * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have key := IsSample.lmkCore_rotation (monoAction N) (canonicalAut N) canonicalAut_mono
    (2 * N) mono_smul_eq_of_modEq D Ds hκs hs hκs' hsσ gg hcop hcop.neg_left m hg t hbrk
    hakg hakmg α neg kk hk hα (IsSample.trivial s (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f))
  rw [zero_add] at key
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  have hmsg : (monoAction N).mono (∑ j, α j * t j) •
      ((canonicalAut N).τ gg)^[m] ((canonicalAut N).τ (-gg) (((canonicalAut N).τ gg)^[m]
        (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f))) = NegacyclicPoly.mono N (β + ∑ j, α j * t j) • f := by
    change NegacyclicPoly.mono N (∑ j, α j * t j) • (aut N gg)^[m] (aut N (-gg) ((aut N gg)^[m]
      (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f))) = _
    rw [core_subst hcop, aut_aut (hcop.pow_left.neg_left) hcop.neg_left,
      aut_of_modEq_one (by rw [show -gg ^ (2 * m + 1) * -gg = gg ^ (2 * m + 2) by ring]; exact hg2),
      mono_smul_mono_smul]
    apply mono_smul_eq_of_modEq
    have : -gg ^ (2 * m + 1) * (-gg * β) = gg ^ (2 * m + 2) * β := by ring
    rw [this, add_comm β]
    exact Int.ModEq.add_left _ (by simpa using hg2.mul_right β)
  rwa [hmsg] at key

/-- **Algorithm.** [LMKCDEY23, Algorithm 6] (BlindRotateOptim, `q = N`), with the initial
`acc ← acc ⊛ brk_nsum` and BlindRotateCore on `α′ = 2α + 1` (whose `±g^{k}` data `neg, kk`
the caller supplies). -/
noncomputable def lmkNsum (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') (gg : ℤ) (m : ℕ) {n : ℕ}
    (brk : Fin n → TGSWSample (TN N) k ℓ) (brknsum : TGSWSample (TN N) k ℓ)
    (akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N) (neg : Fin n → Bool) (kk : Fin n → ℕ)
    (f : TN N) (β : ℤ) : Fin (k + 1) → TN N :=
  TFHE.lmkCore (canonicalAut N) D Ds gg m brk akg akmg neg kk
    (extProd D brknsum (trivialSample (NegacyclicPoly.mono N (-2 * gg * β) • aut N (-gg) f)))

/-- **Theorem.** [LMKCDEY23, Algorithm 6] (worst case, our bound), with
`brk_nsum = RGSW(X^{g ∑ s_i})` (see the module remark). -/
theorem IsSample.lmkNsum (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') {s : Fin k → ℤ[X]}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : TN N), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : TN N), ‖autRing N t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ)
    (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (hg : gg ^ (m + 1) ≡ 1 [ZMOD (2 * N : ℕ)])
    {n : ℕ} (t : Fin n → ℤ) {brk : Fin n → TGSWSample (TN N) k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (NegacyclicPoly.mono N (t j)) Abrk)
    {brknsum : TGSWSample (TN N) k ℓ}
    (hnsum : IsTGSW s g brknsum (NegacyclicPoly.mono N (gg * ∑ j, t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (autRing N gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (autRing N (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, 2 * α j + 1 ≡ (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD (2 * N : ℕ)])
    (f : TN N) (β : ℤ) :
    IsSample s (TFHE.lmkNsum D Ds gg m brk brknsum akg akmg neg kk f β)
      (NegacyclicPoly.mono N (2 * (β + ∑ j, α j * t j)) • f)
      ((n + 1) * lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have h0 := IsSample.extProd D hκs hs hnsum zero_le_one
    (fun w => by rw [one_mul]; exact norm_mono_smul_le _ w)
    (IsSample.trivial s (NegacyclicPoly.mono N (-2 * gg * β) • aut N (-gg) f))
  rw [mono_smul_mono_smul] at h0
  have key := IsSample.lmkCore_rotation (monoAction N) (canonicalAut N) canonicalAut_mono
    (2 * N) mono_smul_eq_of_modEq D Ds hκs hs hκs' hsσ gg hcop hcop.neg_left m hg t hbrk
    hakg hakmg (fun j => 2 * α j + 1) neg kk hk hα h0
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  have hmsg : (monoAction N).mono (∑ j, (2 * α j + 1) * t j) •
      ((canonicalAut N).τ gg)^[m] ((canonicalAut N).τ (-gg) (((canonicalAut N).τ gg)^[m]
        (NegacyclicPoly.mono N (gg * ∑ j, t j + -2 * gg * β) • aut N (-gg) f))) =
      NegacyclicPoly.mono N (2 * (β + ∑ j, α j * t j)) • f := by
    change NegacyclicPoly.mono N (∑ j, (2 * α j + 1) * t j) • (aut N gg)^[m] (aut N (-gg) ((aut N gg)^[m]
      (NegacyclicPoly.mono N (gg * ∑ j, t j + -2 * gg * β) • aut N (-gg) f))) = _
    rw [core_subst hcop, aut_aut (hcop.pow_left.neg_left) hcop.neg_left,
      aut_of_modEq_one (by rw [show -gg ^ (2 * m + 1) * -gg = gg ^ (2 * m + 2) by ring]; exact hg2),
      mono_smul_mono_smul]
    apply mono_smul_eq_of_modEq
    have e1 : ∑ j, (2 * α j + 1) * t j + -gg ^ (2 * m + 1) * (gg * ∑ j, t j + -2 * gg * β) =
        2 * (β + ∑ j, α j * t j) + (1 - gg ^ (2 * m + 2)) * (∑ j, t j - 2 * β) := by
      have hs : ∑ j, (2 * α j + 1) * t j = 2 * ∑ j, α j * t j + ∑ j, t j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]; ring
    rw [e1]
    have : (1 - gg ^ (2 * m + 2)) * (∑ j, t j - 2 * β) ≡ 0 [ZMOD (2 * N : ℕ)] := by
      have := ((Int.ModEq.refl (1 : ℤ)).sub hg2.symm).mul_right (∑ j, t j - 2 * β)
      simp only [sub_self, zero_mul] at this
      exact this.symm
    simpa using Int.ModEq.add_left (2 * (β + ∑ j, α j * t j)) this
  rw [hmsg] at key
  refine key.mono (le_of_eq ?_)
  push_cast; ring

/-- Lines 6–14 of [LMKCDEY23, Algorithm 4] for a given flip bit and exponents `α′`:
optional `acc ⊛ brk_nsum`, BlindRotateCore, then `acc ⊛ brk_i` for every even `α′_i`. -/
noncomputable def lmkMEAux (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') (gg : ℤ) (m : ℕ) {n : ℕ}
    (brk : Fin n → TGSWSample (TN N) k ℓ) (brknsum : TGSWSample (TN N) k ℓ)
    (akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N) (b : Bool) (α' : Fin n → ℤ)
    (neg : Fin n → Bool) (kk : Fin n → ℕ) (f : TN N) (β : ℤ) : Fin (k + 1) → TN N :=
  let acc0 : Fin (k + 1) → TN N :=
    trivialSample (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f)
  lmkLevel D brk (fun i => decide (Even (α' i)))
    (TFHE.lmkCore (canonicalAut N) D Ds gg m brk akg akmg neg kk
      (if b then extProd D brknsum acc0 else acc0))

/-- The flip test of [LMKCDEY23, Algorithm 4, line 3]: more than half of the `α_i` are even. -/
def lmkFlip {n : ℕ} (α : Fin n → ℤ) : Bool :=
  decide (n < 2 * (Finset.univ.filter fun i => Even (α i)).card)

/-- The exponents after [LMKCDEY23, Algorithm 4, lines 3–5]. -/
def lmkAlpha' {n : ℕ} (α : Fin n → ℤ) : Fin n → ℤ :=
  fun i => α i + (if lmkFlip α then 1 else 0)

/-- **Algorithm.** [LMKCDEY23, Algorithm 4] (BlindRotateME, `q = 2N`, any `α_i`). The `±g^k`
data `neg, kk` of `ω_i = α′_i − [α′_i even]` is supplied by the caller. -/
noncomputable def lmkME (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') (gg : ℤ) (m : ℕ) {n : ℕ}
    (brk : Fin n → TGSWSample (TN N) k ℓ) (brknsum : TGSWSample (TN N) k ℓ)
    (akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N) (α : Fin n → ℤ) (neg : Fin n → Bool)
    (kk : Fin n → ℕ) (f : TN N) (β : ℤ) : Fin (k + 1) → TN N :=
  lmkMEAux D Ds gg m brk brknsum akg akmg (lmkFlip α) (lmkAlpha' α) neg kk f β

/-- **Theorem.** After lines 3–5 of [LMKCDEY23, Algorithm 4], at most half of the exponents
are even, so the final loop costs at most `n/2` external products. -/
theorem two_mul_card_even_alpha'_le {n : ℕ} (α : Fin n → ℤ) :
    2 * (Finset.univ.filter fun i => Even (lmkAlpha' α i)).card ≤ n := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => Even (α i))
  rw [Finset.card_univ, Fintype.card_fin] at htot
  unfold lmkAlpha' lmkFlip
  by_cases hf : n < 2 * (Finset.univ.filter fun i => Even (α i)).card
  · simp only [hf, decide_true, if_true, Int.even_add_one]
    omega
  · simp only [hf, decide_false, Bool.false_eq_true, if_false, add_zero]
    omega

theorem IsSample.lmkMEAux_core (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') {s : Fin k → ℤ[X]}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : TN N), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : TN N), ‖autRing N t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ)
    (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (hg : gg ^ (m + 1) ≡ 1 [ZMOD (2 * N : ℕ)])
    {n : ℕ} (t : Fin n → ℤ) {brk : Fin n → TGSWSample (TN N) k ℓ} {Abrk : ℝ}
    (hbrk : ∀ j, IsTGSW s g (brk j) (NegacyclicPoly.mono N (t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (autRing N gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (autRing N (-gg) (s i) • g' p) Aak)
    (α' : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, α' j - (if Even (α' j) then 1 else 0) ≡
      (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD (2 * N : ℕ)])
    (f : TN N) {acc : Fin (k + 1) → TN N} {c : ℤ} {e : ℝ}
    (hacc : IsSample s acc (NegacyclicPoly.mono N c • aut N (-gg) f) e) :
    IsSample s (TFHE.lmkLevel D brk (fun i => decide (Even (α' i)))
        (TFHE.lmkCore (canonicalAut N) D Ds gg m brk akg akmg neg kk acc))
      (NegacyclicPoly.mono N (∑ j, α' j * t j + -gg ^ (2 * m + 1) * c) • f)
      (e + (n + (Finset.univ.filter fun i => Even (α' i)).card) * lmkMulNoise D κs Abrk +
        (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  have h2 := IsSample.lmkCore_rotation (monoAction N) (canonicalAut N) canonicalAut_mono
    (2 * N) mono_smul_eq_of_modEq D Ds hκs hs hκs' hsσ gg hcop hcop.neg_left m hg t hbrk
    hakg hakmg (fun j => α' j - (if Even (α' j) then 1 else 0)) neg kk hk hα hacc
  have h3 := IsSample.lmkLevel (monoAction N) D hκs hs h2 t hbrk
    (fun i => decide (Even (α' i)))
  rw [MonoAction.mono_smul_mono_smul] at h3
  have hsum : (∑ j, if decide (Even (α' j)) then t j else 0) +
      ∑ j, (α' j - (if Even (α' j) then 1 else 0)) * t j = ∑ j, α' j * t j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : Even (α' j) <;> simp [he] <;> ring
  rw [hsum] at h3
  have hmsg : (monoAction N).mono (∑ j, α' j * t j) •
      ((canonicalAut N).τ gg)^[m] ((canonicalAut N).τ (-gg) (((canonicalAut N).τ gg)^[m]
        (NegacyclicPoly.mono N c • aut N (-gg) f))) =
      NegacyclicPoly.mono N (∑ j, α' j * t j + -gg ^ (2 * m + 1) * c) • f := by
    change NegacyclicPoly.mono N _ • (aut N gg)^[m] (aut N (-gg) ((aut N gg)^[m]
      (NegacyclicPoly.mono N c • aut N (-gg) f))) = _
    rw [core_subst hcop, aut_aut (hcop.pow_left.neg_left) hcop.neg_left,
      aut_of_modEq_one (by rw [show -gg ^ (2 * m + 1) * -gg = gg ^ (2 * m + 2) by ring]; exact hg2),
      mono_smul_mono_smul]
  rw [hmsg] at h3
  refine h3.mono (le_of_eq ?_)
  have hcard : (∑ j, if decide (Even (α' j)) then (1 : ℝ) else 0) =
      (Finset.univ.filter fun i => Even (α' i)).card := by
    simp [Finset.sum_boole]
  rw [hcard]; ring

/-- **Theorem.** [LMKCDEY23, Algorithm 4] (worst case, our bound), with
`brk_nsum = RGSW(X^{g ∑ s_i})` (see the module remark): the output is a sample of
`f · X^{β + ⟨α, s⟩}` after at most `n + 1 + |{i : α′_i even}|` external products
(`≤ n + 1 + n/2` by `two_mul_card_even_alpha'_le`) and `N − 1` automorphisms. -/
theorem IsSample.lmkME (D : GadgetDecomp ℤ[X] (TN N) k ℓ g)
    (Ds : ScalarDecomp ℤ[X] (TN N) ℓ' g') {s : Fin k → ℤ[X]}
    {κs κs' : ℝ} (hκs : 0 ≤ κs) (hs : ∀ i (m : TN N), ‖s i • m‖ ≤ κs * ‖m‖) (hκs' : 0 ≤ κs')
    (hsσ : ∀ t i (m : TN N), ‖autRing N t (s i) • m‖ ≤ κs' * ‖m‖) (gg : ℤ)
    (hcop : IsCoprime gg (2 * N : ℕ)) (m : ℕ) (hg : gg ^ (m + 1) ≡ 1 [ZMOD (2 * N : ℕ)])
    {n : ℕ} (t : Fin n → ℤ) {brk : Fin n → TGSWSample (TN N) k ℓ} {Abrk : ℝ} (hAbrk : 0 ≤ Abrk)
    (hbrk : ∀ j, IsTGSW s g (brk j) (NegacyclicPoly.mono N (t j)) Abrk)
    {brknsum : TGSWSample (TN N) k ℓ}
    (hnsum : IsTGSW s g brknsum (NegacyclicPoly.mono N (gg * ∑ j, t j)) Abrk)
    {akg akmg : Fin k → Fin ℓ' → Fin (k + 1) → TN N} {Aak : ℝ}
    (hakg : ∀ i p, IsSample s (akg i p) (autRing N gg (s i) • g' p) Aak)
    (hakmg : ∀ i p, IsSample s (akmg i p) (autRing N (-gg) (s i) • g' p) Aak)
    (α : Fin n → ℤ) (neg : Fin n → Bool) (kk : Fin n → ℕ) (hk : ∀ j, kk j ≤ m)
    (hα : ∀ j, lmkAlpha' α j - (if Even (lmkAlpha' α j) then 1 else 0) ≡
      (if neg j then -gg ^ kk j else gg ^ kk j) [ZMOD (2 * N : ℕ)])
    (f : TN N) (β : ℤ) :
    IsSample s (TFHE.lmkME D Ds gg m brk brknsum akg akmg α neg kk f β)
      (NegacyclicPoly.mono N (β + ∑ j, α j * t j) • f)
      ((n + 1 + (Finset.univ.filter fun i => Even (lmkAlpha' α i)).card) *
          lmkMulNoise D κs Abrk + (2 * m + 1) * lmkAutNoise k Ds κs' Aak) := by
  have hN := lmkMulNoise_nonneg (D := D) hκs hAbrk
  have hg2 : gg ^ (2 * m + 2) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := hg.pow 2
    rwa [one_pow, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by ring] at this
  have h0 := IsSample.trivial s (NegacyclicPoly.mono N (-gg * β) • aut N (-gg) f)
  unfold TFHE.lmkME TFHE.lmkMEAux
  have hα' : ∀ j, lmkAlpha' α j = α j + (if lmkFlip α then 1 else 0) := fun j => rfl
  generalize lmkAlpha' α = α' at hα hα' ⊢
  cases hfl : lmkFlip α
  · simp only [hfl, Bool.false_eq_true, ite_false, add_zero] at hα' ⊢
    have key := IsSample.lmkMEAux_core D Ds hκs hs hκs' hsσ gg hcop m hg t hbrk hakg hakmg
      α' neg kk hk hα f h0
    have hE : ∑ j, α' j * t j + -gg ^ (2 * m + 1) * (-gg * β) ≡ β + ∑ j, α j * t j
        [ZMOD (2 * N : ℕ)] := by
      have hB := hg2.mul_right β
      rw [one_mul] at hB
      rw [show -gg ^ (2 * m + 1) * (-gg * β) = gg ^ (2 * m + 2) * β by ring, add_comm β,
        Finset.sum_congr rfl fun j _ => by rw [hα' j]]
      exact Int.ModEq.add_left _ hB
    have hm := mono_smul_eq_of_modEq _ _ hE f
    change NegacyclicPoly.mono N _ • f = NegacyclicPoly.mono N _ • f at hm
    rw [hm] at key
    exact key.mono (by nlinarith)
  · simp only [hfl, ite_true] at hα' ⊢
    have h1 := IsSample.extProd D hκs hs hnsum zero_le_one
      (fun w => by rw [one_mul]; exact norm_mono_smul_le _ w) h0
    rw [mono_smul_mono_smul] at h1
    have key := IsSample.lmkMEAux_core D Ds hκs hs hκs' hsσ gg hcop m hg t hbrk hakg hakmg
      α' neg kk hk hα f h1
    have hE : ∑ j, α' j * t j + -gg ^ (2 * m + 1) * (gg * ∑ j, t j + -gg * β) ≡
        β + ∑ j, α j * t j [ZMOD (2 * N : ℕ)] := by
      have hB := hg2.mul_right β
      have hS := hg2.mul_right (∑ j, t j)
      rw [one_mul] at hB hS
      have hsum : ∑ j, α' j * t j = ∑ j, α j * t j + ∑ j, t j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hα' j]; ring
      rw [hsum]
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
