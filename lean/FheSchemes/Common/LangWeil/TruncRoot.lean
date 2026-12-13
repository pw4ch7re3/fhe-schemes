/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Truncated power-series roots (Newton–Hensel step of [CM06, §3.1], [Kal95, Step N])

The algorithm "Factorization over the Coefficient Field of degree at most `D`" of [CM06, §3.1]
(a variant of [Kal95, §2]) lifts a simple root `ζ` of `f(X, 0)` to a power series
`α(Y) ∈ K[[Y]]` with `f(α(Y), Y) = 0`, of which only the truncation modulo `Y^{ℓ_max + 1}` is
used. We construct that truncation by the linear Hensel step `α ← α − Y^{k+1}·e/f_X(ζ, 0)`
(equivalent to the paper's quadratic Newton iteration for the truncation it outputs).

In the proof of [Kal95, Theorem 5] and [CM06, Theorem 3.3] the coefficients lie in
`L[Z₂,…,Z_n]` and the key observation is that the `Y^k`-coefficient of `α` has degree at most
`k` in the `Z`'s, because every `Z` enters `χ` multiplied by `Y` ("`deg_{z's}(a_k) ≤ k`",
[Kal95, p. 20]). This is the predicate `GoodY`.

Main results:
* `exists_truncRoot`: a truncated root with `GoodY` coefficients;
* `X_pow_dvd_eval_of_factor`: if `χ = g·h`, `α` is a truncated root of `χ` and `h(α)` has unit
  constant term, then `α` is a truncated root of `g` (the forward half of [CM06, Lemma 3.1]).
-/

namespace FheSchemes.LangWeil

open Polynomial

section Factor

variable {S : Type*} [CommRing S]

/-- **Forward half of [CM06, Lemma 3.1].** If `χ = g·h` and `Yⁿ ∣ χ(α)`, while `h(α)` has a
unit constant term, then `Yⁿ ∣ g(α)`. -/
theorem X_pow_dvd_eval_of_factor {χ g h : Polynomial (Polynomial S)} (hfac : χ = g * h)
    {α : Polynomial S} {n : ℕ} (hα : X ^ n ∣ χ.eval α) (hh : IsUnit ((h.eval α).coeff 0)) :
    X ^ n ∣ g.eval α := by
  set p := h.eval α
  obtain ⟨u, hu⟩ := hh
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
  have hcop : IsCoprime p X := by
    refine ⟨C (↑u⁻¹ : S), -(C (↑u⁻¹ : S) * q), ?_⟩
    have : p = C (p.coeff 0) + X * q := by rw [← hq]; ring
    rw [this, ← hu]
    have h1 : C (↑u⁻¹ : S) * C (↑u : S) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    linear_combination h1
  have hcop' : IsCoprime (X ^ n) p := (hcop.pow_right (n := n)).symm
  rw [hfac, eval_mul] at hα
  exact hcop'.dvd_of_dvd_mul_right hα

end Factor

variable {L : Type*} [Field L] {σ : Type*}

/-- `p ∈ L[Z][Y]` has `Y^k`-coefficient of total degree at most `k` in the `Z`'s, for all `k`
([Kal95, proof of Theorem 5]: "`deg_{z's}(ψ_k) ≤ k`"). -/
def GoodY (p : Polynomial (MvPolynomial σ L)) : Prop :=
  ∀ k, (p.coeff k).totalDegree ≤ k

lemma goodY_zero : GoodY (0 : Polynomial (MvPolynomial σ L)) := fun k ↦ by simp

lemma GoodY.add {p q : Polynomial (MvPolynomial σ L)} (hp : GoodY p) (hq : GoodY q) :
    GoodY (p + q) := fun k ↦ by
  rw [coeff_add]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp k) (hq k))

lemma GoodY.neg {p : Polynomial (MvPolynomial σ L)} (hp : GoodY p) : GoodY (-p) := fun k ↦ by
  rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp k

lemma GoodY.mul {p q : Polynomial (MvPolynomial σ L)} (hp : GoodY p) (hq : GoodY q) :
    GoodY (p * q) := fun k ↦ by
  rw [coeff_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun x hx ↦ ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := hp x.1; have := hq x.2; omega

lemma goodY_one : GoodY (1 : Polynomial (MvPolynomial σ L)) := fun k ↦ by
  rw [coeff_one]; split_ifs <;> simp

lemma GoodY.pow {p : Polynomial (MvPolynomial σ L)} (hp : GoodY p) (n : ℕ) : GoodY (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact goodY_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

lemma goodY_X : GoodY (X : Polynomial (MvPolynomial σ L)) := fun k ↦ by
  rw [coeff_X]; split_ifs <;> simp

lemma goodY_C {c : MvPolynomial σ L} (hc : c.totalDegree = 0) : GoodY (C c) := fun k ↦ by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma goodY_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial (MvPolynomial σ L)}
    (h : ∀ i ∈ s, GoodY (f i)) : GoodY (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using goodY_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- `C c · Y^n` is good when `deg c ≤ n`. -/
lemma goodY_C_mul_X_pow {c : MvPolynomial σ L} {n : ℕ} (hc : c.totalDegree ≤ n) :
    GoodY (C c * X ^ n) := fun k ↦ by
  rw [coeff_C_mul_X_pow]; split_ifs with h
  · subst h; exact hc
  · simp

/-- Evaluating a polynomial with `GoodY` coefficients at a `GoodY` argument. -/
lemma goodY_eval {χ : Polynomial (Polynomial (MvPolynomial σ L))} (hχ : ∀ j, GoodY (χ.coeff j))
    {α : Polynomial (MvPolynomial σ L)} (hα : GoodY α) : GoodY (χ.eval α) := by
  rw [eval_eq_sum_range]
  exact goodY_sum _ fun j _ ↦ (hχ j).mul (hα.pow j)

/-- A degree-`0` polynomial is a constant. -/
lemma eq_C_of_totalDegree_zero {c : MvPolynomial σ L} (hc : c.totalDegree = 0) :
    c = MvPolynomial.C (MvPolynomial.constantCoeff c) := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hc
  rw [MvPolynomial.constantCoeff_eq]; exact hc

/-- The constant term of `χ(α)` is `χ(X, 0)` evaluated at the constant term of `α`. -/
lemma coeff_zero_eval {S : Type*} [CommRing S] (χ : Polynomial (Polynomial S))
    (α : Polynomial S) :
    (χ.eval α).coeff 0 = (χ.map constantCoeff).eval (α.coeff 0) := by
  rw [← constantCoeff_apply, ← constantCoeff_apply, eval_map, eval₂_hom]

/-- `χ(X, 0)` over `L`: the `Z`-free polynomial `λ` with `χ(X, 0) = λ` when `χ` is good. -/
noncomputable def lineRestr (χ : Polynomial (Polynomial (MvPolynomial σ L))) : Polynomial L :=
  (χ.map constantCoeff).map MvPolynomial.constantCoeff

lemma map_constantCoeff_eq {χ : Polynomial (Polynomial (MvPolynomial σ L))}
    (hχ : ∀ j, GoodY (χ.coeff j)) :
    χ.map constantCoeff = (lineRestr χ).map MvPolynomial.C := by
  ext1; ext j : 1
  rw [coeff_map, lineRestr, coeff_map, coeff_map, coeff_map, constantCoeff_apply]
  exact eq_C_of_totalDegree_zero (Nat.le_zero.mp (hχ j 0))

/-- **Truncated root** ([CM06, §3.1, Step N]). If `χ ∈ L[Z][Y][X]` has `GoodY` coefficients
and `ζ` is a simple root of `λ = χ(X, 0) ∈ L[X]`, there is a `GoodY` polynomial `α` with
`α(0) = ζ` and `χ(α, Y) ≡ 0 mod Y^{ℓ+1}`. -/
theorem exists_truncRoot {χ : Polynomial (Polynomial (MvPolynomial σ L))}
    (hχ : ∀ j, GoodY (χ.coeff j)) {ζ : L} (hζ : (lineRestr χ).eval ζ = 0)
    (hu : (lineRestr χ).derivative.eval ζ ≠ 0) (ℓ : ℕ) :
    ∃ α : Polynomial (MvPolynomial σ L), GoodY α ∧ α.coeff 0 = MvPolynomial.C ζ ∧
      X ^ (ℓ + 1) ∣ χ.eval α := by
  have hmap := map_constantCoeff_eq hχ
  set u := (lineRestr χ).derivative.eval ζ
  -- constant term of `χ'(α)`
  have hder : ∀ α : Polynomial (MvPolynomial σ L), α.coeff 0 = MvPolynomial.C ζ →
      (χ.derivative.eval α).coeff 0 = MvPolynomial.C u := by
    intro α hα
    rw [coeff_zero_eval, hα, ← derivative_map, hmap, derivative_map, eval_map,
      eval₂_hom]
  induction ℓ with
  | zero =>
    refine ⟨C (MvPolynomial.C ζ), goodY_C (MvPolynomial.totalDegree_C ζ), by simp, ?_⟩
    rw [pow_one, X_dvd_iff, coeff_zero_eval, coeff_C_zero, hmap, eval_map, eval₂_hom, hζ,
      map_zero]
  | succ ℓ ih =>
    obtain ⟨α, hgood, h0, hdvd⟩ := ih
    set e := (χ.eval α).coeff (ℓ + 1)
    set c : MvPolynomial σ L := MvPolynomial.C (-u⁻¹) * e
    set hY : Polynomial (MvPolynomial σ L) := C c * X ^ (ℓ + 1)
    have hc : c.totalDegree ≤ ℓ + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact goodY_eval hχ hgood (ℓ + 1))
    refine ⟨α + hY, hgood.add (goodY_C_mul_X_pow hc), ?_, ?_⟩
    · simp [hY, h0]
    · obtain ⟨k, hk⟩ := binomExpansion χ α hY
      rw [hk, X_pow_dvd_iff]
      intro d hd
      have hsq : hY ^ 2 = C (c ^ 2) * X ^ (2 * ℓ + 2) := by
        simp only [hY, mul_pow, ← C_pow, ← pow_mul]; ring_nf
      rw [coeff_add, coeff_add, hsq]
      have hq0 : (k * (C (c ^ 2) * X ^ (2 * ℓ + 2))).coeff d = 0 := by
        rw [← mul_assoc, coeff_mul_X_pow', ite_eq_right (by omega)]
      rw [hq0, add_zero]
      have hlin : (χ.derivative.eval α * hY).coeff d =
          if d = ℓ + 1 then MvPolynomial.C u * c else 0 := by
        rw [show χ.derivative.eval α * hY = (χ.derivative.eval α * C c) * X ^ (ℓ + 1) by
          simp only [hY]; ring, coeff_mul_X_pow', coeff_mul_C]
        split_ifs with h1 h2 h2
        · subst h2; simp [hder α h0]
        · have : d - (ℓ + 1) ≠ 0 := by omega
          exfalso; omega
        · omega
        · rfl
      rw [hlin]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd' | hd'
      · rw [ite_eq_right (by omega), add_zero]
        exact (X_pow_dvd_iff.mp hdvd) d hd'
      · subst hd'
        rw [ite_eq_left rfl]
        simp only [c, e, ← mul_assoc, ← map_mul]
        rw [mul_neg, mul_inv_cancel₀ hu, map_neg, map_one]
        ring

end FheSchemes.LangWeil
