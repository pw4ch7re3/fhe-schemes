import Mathlib

/-!
# Partial derivatives of irreducible polynomials over an algebraically closed field

Used for [Kal95, Lemma 4] / [CM06, §3] (the polynomial `Υ`): the restriction of an absolutely
irreducible `f` to a generic line has nonzero derivative. If every partial derivative of `f`
vanishes, then `f` is constant (characteristic `0`) or a `p`-th power (characteristic `p`,
since an algebraically closed field is perfect); neither is irreducible.

* `derivation_aeval`: the chain rule `D(f(g)) = ∑ᵢ (∂ᵢf)(g) · D(gᵢ)` for a derivation `D`.
* `exists_pderiv_ne_zero`: an irreducible `f` over an algebraically closed field has a
  nonzero partial derivative.
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable {L : Type*} [Field L]

/-- **Chain rule** for a derivation applied to `f(g₁, …, g_n)`. -/
theorem derivation_aeval {ι A : Type*} [Fintype ι] [CommRing A] [Algebra L A]
    (D : Derivation L A A) (g : ι → A) (f : MvPolynomial ι L) :
    D (aeval g f) = ∑ i, aeval g (pderiv i f) * D (g i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- If all partial derivatives of `f` vanish, every exponent in its support is `0` in `L`. -/
lemma cast_eq_zero_of_pderiv {ι : Type*} {f : MvPolynomial ι L} (h : ∀ i, pderiv i f = 0)
    {m : ι →₀ ℕ} (hm : f.coeff m ≠ 0) (i : ι) : ((m i : ℕ) : L) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (m i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
  · set m' : ι →₀ ℕ := m - Finsupp.single i 1 with hm'def
    have hm' : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [m']; omega
      · simp [m', Ne.symm hj]
    have hmi : m' i + 1 = m i := by simp [m']; omega
    have hc : f.coeff (m' + Finsupp.single i 1) * ((m' i : L) + 1) = 0 := by
      rw [← coeff_pderiv, h i]; simp
    rw [hm'] at hc
    have : ((m i : ℕ) : L) = (m' i : L) + 1 := by
      rw [← hmi]; push_cast; ring
    rw [this]
    exact (mul_eq_zero.mp hc).resolve_left hm

/-- **A polynomial with vanishing partial derivatives over an algebraically closed field of
characteristic `p` is a `p`-th power.** -/
theorem exists_pow_eq_of_pderiv {ι : Type*} [IsAlgClosed L] (p : ℕ) [hp : Fact p.Prime]
    [CharP L p] {f : MvPolynomial ι L} (h : ∀ i, pderiv i f = 0) : ∃ g, g ^ p = f := by
  classical
  have hroot : ∀ c : L, ∃ d : L, d ^ p = c := fun c ↦
    IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  choose rt hrt using hroot
  have hdiv : ∀ m ∈ f.support, ∀ i, p ∣ m i := fun m hm i ↦
    (CharP.cast_eq_zero_iff L p _).mp (cast_eq_zero_of_pderiv h (mem_support_iff.mp hm) i)
  refine ⟨∑ m ∈ f.support,
    monomial (Finsupp.mapRange (fun e ↦ e / p) (Nat.zero_div p) m) (rt (f.coeff m)), ?_⟩
  rw [sum_pow_char p]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hpm : p • Finsupp.mapRange (fun e ↦ e / p) (Nat.zero_div p) m = m := by
    ext i; simp [Nat.mul_div_cancel' (hdiv m hm i)]
  rw [monomial_pow, hrt, hpm]

/-- **An irreducible polynomial over an algebraically closed field has a nonzero partial
derivative** ([Kal95, Lemma 4]: the discriminant of the generic line restriction is nonzero). -/
theorem exists_pderiv_ne_zero {ι : Type*} [IsAlgClosed L] {f : MvPolynomial ι L}
    (hf : Irreducible f) : ∃ i, pderiv i f ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hchar⟩ := CharP.exists L
  rcases CharP.char_is_prime_or_zero L p with hp | hp
  · have := Fact.mk hp
    obtain ⟨g, hg⟩ := exists_pow_eq_of_pderiv p hcon
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hgp : f = g * g ^ (p - 1) := by
      rw [← hg, ← pow_succ']; congr 1; have := hp.two_le; omega
    rcases hf.isUnit_or_isUnit hgp with hu | hu
    · exact hf.not_isUnit (hg ▸ hu.pow p)
    · exact hf.not_isUnit (hg ▸ ((isUnit_pow_iff hp1).mp hu).pow p)
  · subst hp
    have hsupp : ∀ m ∈ f.support, m = 0 := fun m hm ↦ by
      ext i
      have := cast_eq_zero_of_pderiv hcon (mem_support_iff.mp hm) i
      exact (CharP.cast_eq_zero_iff L 0 _).mp this |> Nat.eq_zero_of_zero_dvd
    have hC : f = C (f.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]
        by_contra h0
        exact hm (hsupp m (mem_support_iff.mpr h0))
    have hc : f.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hC; exact hf.ne_zero hC
    exact hf.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)

end FheSchemes.LangWeil
