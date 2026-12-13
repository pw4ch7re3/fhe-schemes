/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.CRT
import FheSchemes.Common.PackingCount
import FheSchemes.Common.Centered

/-!
# Short elements of the ideals `I_S` ([SS11, proof of Lemma 3.2])

[SS11, proof of Lemma 3.2]: "For `|S'| = k`, let `N(B, k)` denote the number of `t ∈ R_q` such
that `‖t‖_∞ < B` and `t = Φ_{S'} t'` for some `t' ∈ R_q` of degree `< n − k d_q`."

* `shortIdeal F S B` : `{t ∈ I_S : ‖t‖_∞ < B}`; `N(B, |S|)` is its cardinality.
* `eq_zero_of_short` : if `B ≤ q^{|S|/k_q}/√n` the only such `t` is `0` ([SS11]: "for
  `k ≥ β·k_q`, we have `λ ≥ B`, so `N(B,k) = 0`" for nonzero `t`).
* `card_shortIdeal_le_first` : `N(B, |S|) ≤ (2B/λ + 1)^n` for `λ ≤ q^{|S|/k_q}/√n` (first
  bound).
* `card_shortIdeal_le_second` : `N(B, |S|) ≤ (2B + 1)^{n − |S| d_q}` (second bound). [SS11]
  states `(2B)^{n − k d_q}`, which undercounts the integers in `(−B, B)` when `B ∉ ℤ` (e.g.
  `B = 1.1` gives 3 values per coordinate, not `2.2`); `2B + 1` is used instead.
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

/-- **Definition.** The centered lift `R_q → ℤ^n`. -/
noncomputable def cLift (t : Rq q n) : Fin n → ℤ := fun i => centered (coeff t i)

lemma redHom_cLift (t : Rq q n) : redHom q n (cLift t) = t := by
  have : modq (cLift t) = coeff t := by funext i; simp [modq, cLift]
  simp only [redHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, this, ofCoeffs_coeff]

lemma cLift_injective : Function.Injective (cLift (q := q) (n := n)) := fun s t h => by
  rw [← redHom_cLift s, ← redHom_cLift t, h]

omit [Fact q.Prime] in
lemma abs_cLift_le (t : Rq q n) (i : Fin n) : |((cLift t i : ℤ) : ℝ)| ≤ (Rq.infNorm t : ℝ) := by
  have := Rq.natAbs_centered_coeff_le_infNorm t i
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast this

lemma cLift_eq_zero {t : Rq q n} (h : cLift t = 0) : t = 0 := by
  rw [← redHom_cLift t, h, map_zero]

/-- **Definition.** `{t ∈ I_S : ‖t‖_∞ < B}`. -/
noncomputable def shortIdeal (S : Finset (Fin F.k)) (B : ℝ) : Finset (Rq q n) := by
  classical
  exact Finset.univ.filter fun t => t ∈ idealS F S ∧ (Rq.infNorm t : ℝ) < B

lemma mem_shortIdeal {S : Finset (Fin F.k)} {B : ℝ} {t : Rq q n} :
    t ∈ shortIdeal F S B ↔ t ∈ idealS F S ∧ (Rq.infNorm t : ℝ) < B := by
  classical
  simp [shortIdeal]

/-- **Lemma.** Below `λ_1^∞(L_S) ≥ q^{|S|/k_q}/√n` the ideal `I_S` has no nonzero element. -/
theorem eq_zero_of_short (hirr : Irreducible (negacyclicPoly ℚ n)) {S : Finset (Fin F.k)}
    {B : ℝ} (hB : B ≤ (q : ℝ) ^ ((S.card : ℝ) / F.k) / Real.sqrt n) {t : Rq q n}
    (ht : t ∈ shortIdeal F S B) : t = 0 := by
  rw [mem_shortIdeal] at ht
  by_contra h0
  have hl : cLift t ∈ latS F S := by rw [mem_latS, redHom_cLift]; exact ht.1
  have hne : cLift t ≠ 0 := fun h => h0 (cLift_eq_zero h)
  obtain ⟨j, hj⟩ := lambda_latS F hirr hl hne
  have := (abs_cLift_le t j).trans_lt ht.2
  linarith

/-- **Lemma** ([SS11, proof of Lemma 3.2], first bound). `N(B, |S|) ≤ (2B/λ + 1)^n` for
`0 < λ ≤ q^{|S|/k_q}/√n`. -/
theorem card_shortIdeal_le_first (hirr : Irreducible (negacyclicPoly ℚ n))
    (S : Finset (Fin F.k)) {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam)
    (hlamS : lam ≤ (q : ℝ) ^ ((S.card : ℝ) / F.k) / Real.sqrt n) :
    ((shortIdeal F S B).card : ℝ) ≤ (2 * B / lam + 1) ^ n := by
  classical
  rw [← Finset.card_image_of_injective _ cLift_injective]
  refine card_le_of_sep _ hlam hB ?_ ?_
  · intro x hx i
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact (abs_cLift_le t i).trans_lt ((mem_shortIdeal F).mp ht).2
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hl : cLift s - cLift t ∈ latS F S := by
      rw [mem_latS, map_sub, redHom_cLift, redHom_cLift]
      exact Ideal.sub_mem _ ((mem_shortIdeal F).mp hs).1 ((mem_shortIdeal F).mp ht).1
    obtain ⟨j, hj⟩ := lambda_latS F hirr hl (sub_ne_zero.mpr hxy)
    refine ⟨j, hlamS.trans ?_⟩
    simpa using hj

/-! ### Second bound -/

/-- `Φ_S(0) ≠ 0`, i.e. `x ∤ Φ_S`, since `Φ_S ∣ x^n + 1`. -/
lemma not_X_dvd_ΦS (S : Finset (Fin F.k)) : ¬ (X ∣ ΦS F S) := by
  intro h
  have h2 : X ∣ negacyclicPoly (ZMod q) n := by
    rw [← ΦS_mul_compl F S]; exact h.mul_right _
  rw [X_dvd_iff] at h2
  simp [negacyclicPoly, coeff_X_pow, (NeZero.ne n).symm] at h2

/-- The degree-`< n` representative of `t`. -/
noncomputable def rep (t : Rq q n) : (ZMod q)[X] := ∑ i : Fin n, monomial (i : ℕ) (coeff t i)

lemma mk_rep (t : Rq q n) : AdjoinRoot.mk _ (rep t) = t := ofCoeffs_coeff t

lemma coeff_rep (t : Rq q n) (i : Fin n) : (rep t).coeff i = coeff t i := by
  simp only [rep, coeff_monomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · simp
  · exact Finsupp.single_eq_of_ne (fun h => hj (Fin.ext h).symm)

lemma degree_rep_lt (t : Rq q n) : (rep t).degree < n := by
  have := degree_sum_fin_lt (fun i : Fin n => coeff t i)
  simpa [rep, C_mul_X_pow_eq_monomial] using this

/-- **Lemma** ([SS11, proof of Lemma 3.2]). An element of `I_S` whose `n − deg Φ_S` low-order
coefficients vanish is `0` ("the mapping from `t'` to `t` is one-to-one"). -/
theorem eq_zero_of_low_coeff {S : Finset (Fin F.k)} {t : Rq q n} (ht : t ∈ idealS F S)
    (hlow : ∀ i : Fin n, (i : ℕ) < n - (ΦS F S).natDegree → coeff t i = 0) : t = 0 := by
  set e := n - (ΦS F S).natDegree
  have hdvd : ΦS F S ∣ rep t := by
    rw [mem_idealS_iff] at ht
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => F.isCoprime hij) fun j hj => ?_
    have := ht j hj
    rw [← mk_rep t, crt_mk, AdjoinRoot.mk_eq_zero] at this
    exact this
  obtain ⟨V, hV⟩ := hdvd
  have hXe : X ^ e ∣ rep t := by
    rw [X_pow_dvd_iff]
    intro d hd
    by_cases hdn : d < n
    · rw [show d = ((⟨d, hdn⟩ : Fin n) : ℕ) from rfl, coeff_rep]; exact hlow ⟨d, hdn⟩ hd
    · omega
  have hcop : IsCoprime (X ^ e) (ΦS F S) :=
    ((irreducible_X.coprime_iff_not_dvd).mpr (not_X_dvd_ΦS F S)).pow_left
  rw [hV] at hXe
  have hXV : X ^ e ∣ V := hcop.dvd_of_dvd_mul_left hXe
  by_cases hV0 : V = 0
  · rw [← mk_rep t, hV, hV0, mul_zero, map_zero]
  · exfalso
    have h1 : e ≤ V.natDegree := by
      have := natDegree_le_of_dvd hXV hV0
      rwa [natDegree_X_pow] at this
    have h2 : (rep t).natDegree = (ΦS F S).natDegree + V.natDegree := by
      rw [hV, (ΦS_monic F S).natDegree_mul' (by simpa using hV0)]
    have hne : rep t ≠ 0 := by rw [hV]; exact mul_ne_zero (ΦS_monic F S).ne_zero hV0
    have h3 : (rep t).natDegree < n := by
      have := degree_rep_lt t
      rw [degree_eq_natDegree hne] at this; exact_mod_cast this
    have hdeg : (ΦS F S).natDegree ≤ n := by
      have := natDegree_ΦS F S
      have hk := F.k_pos
      have hS : S.card ≤ F.k := by simpa using S.card_le_univ
      nlinarith
    omega

/-- The number of `c ∈ ℤ_q` with `|[c]_q| < B` is at most `2B + 1`. -/
lemma card_small_le {B : ℝ} (hB : 0 ≤ B) :
    (((Finset.univ : Finset (ZMod q)).filter fun c => |((centered c : ℤ) : ℝ)| < B).card : ℝ)
      ≤ 2 * B + 1 := by
  classical
  set a := ⌈B⌉
  have hmaps : ∀ c ∈ (Finset.univ : Finset (ZMod q)).filter (fun c => |((centered c : ℤ) : ℝ)| < B),
      centered c ∈ Finset.Ioo (-a) a := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_Ioo]
    have h := abs_lt.mp hc.2
    constructor
    · have : (-(a : ℝ)) < ((centered c : ℤ) : ℝ) := by linarith [Int.le_ceil B]
      exact_mod_cast this
    · have : ((centered c : ℤ) : ℝ) < a := by linarith [Int.le_ceil B]
      exact_mod_cast this
  have := Finset.card_le_card_of_injOn _ hmaps (fun x _ y _ h => by
    rw [← centered_cast x, ← centered_cast y]; exact congrArg _ h)
  rw [Int.card_Ioo] at this
  have ha : (0 : ℤ) ≤ a := Int.ceil_nonneg hB
  have h2 : ((a - -a - 1).toNat : ℝ) ≤ 2 * B + 1 := by
    rcases le_or_gt (a - -a - 1) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
    · rw [show ((a - -a - 1).toNat : ℝ) = ((a - -a - 1 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg h.le]
      push_cast
      linarith [Int.ceil_lt_add_one B]
  exact (by exact_mod_cast this : (_ : ℝ) ≤ _).trans h2

/-- **Lemma** ([SS11, proof of Lemma 3.2], second bound).
`N(B, |S|) ≤ (2B + 1)^{n − deg Φ_S}`. -/
theorem card_shortIdeal_le_second (S : Finset (Fin F.k)) {B : ℝ} (hB : 0 ≤ B) :
    ((shortIdeal F S B).card : ℝ) ≤ (2 * B + 1) ^ (n - (ΦS F S).natDegree) := by
  classical
  set e := n - (ΦS F S).natDegree
  set low : Rq q n → (Fin e → ZMod q) := fun t i => coeff t ⟨i, by omega⟩
  set C := (Finset.univ : Finset (ZMod q)).filter fun c => |((centered c : ℤ) : ℝ)| < B
  have hmaps : ∀ t ∈ shortIdeal F S B, low t ∈ Fintype.piFinset fun _ : Fin e => C := by
    intro t ht
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (abs_cLift_le t ⟨i, by omega⟩).trans_lt ((mem_shortIdeal F).mp ht).2
  have hinj : Set.InjOn low (shortIdeal F S B) := by
    intro s hs t ht hst
    rw [← sub_eq_zero]
    refine eq_zero_of_low_coeff F (Ideal.sub_mem _ ((mem_shortIdeal F).mp hs).1
      ((mem_shortIdeal F).mp ht).1) fun i hi => ?_
    have := congrFun hst ⟨i, hi⟩
    simp only [low] at this
    rw [map_sub, Pi.sub_apply, this, sub_self]
  have hcard := Finset.card_le_card_of_injOn low hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  calc ((shortIdeal F S B).card : ℝ) ≤ ((C.card ^ e : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (2 * B + 1) ^ e := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (card_small_le hB) e

end FheSchemes.NTRU.Regularity
