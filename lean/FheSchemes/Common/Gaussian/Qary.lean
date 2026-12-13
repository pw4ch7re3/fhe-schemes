/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.Rho

/-!
# `q`-ary lattices and their Poisson summation formula

A `q`-ary lattice is a lattice `L` with `qℤ^N ⊆ L ⊆ ℤ^N`; it is determined by the subgroup
`H = L mod q` of `(ℤ/qℤ)^N`: `L = L_H = {x ∈ ℤ^N : x mod q ∈ H}`. Every lattice that
[SS11, §3] feeds to its Lemma 2.4 is of this form: `a^⊥(I_S) = {(t_i)_i ∈ R^m :
Σ t_i a_i ∈ I_S mod q}` ([SS11, §3.1]), with `R ≅ ℤ^n`.

The dual lattice is `L̂_H = (1/q)·L_{H^⊥}` with `H^⊥ = {y : ⟨h, y⟩ = 0 ∀ h ∈ H}` ([SS11, §2.1]:
`L̂ = {c : ∀ b ∈ L, ⟨c, b⟩ ∈ ℤ}`; [SS11, Lemma 3.1] computes it for `a^⊥(I_S)`), and
`det L_H = q^N/|H|`. Poisson summation over `L_H` (`poisson_qary`) is
`ρ_s(L_H + u) = (s^N/det L_H)·Σ_{v ∈ L̂_H} ρ_{1/s}(v)·e^{2πi⟨v,u⟩}`, the identity behind
[SS11, Lemma 2.2] ([MR04, Lemma 4.4]). It is proved from the one-dimensional formula
`poisson_rho1` coordinatewise on each coset `h + qℤ^N` and the orthogonality of the additive
characters of `(ℤ/qℤ)^N` on `H` (`sum_char_subgroup`); no multidimensional Fourier analysis
is needed.

* `modq`, `liftZ`, `qaryEquiv : (ℤ/qℤ)^N × ℤ^N ≃ ℤ^N`, `(g, m) ↦ g̃ + q·m`.
* `dot`, `perp H` (`H^⊥`), `sum_char_subgroup`.
* `cosetSum s g u = Σ_{m ∈ ℤ^N} ρ_s(g̃ + q·m + u) = ρ_s(g̃ + qℤ^N + u)`, `poisson_coset`.
* `cosetLatSum s H g u = ρ_s(L_H + g̃ + u)`, `poisson_qary`.
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real Complex

variable {q N : ℕ} [NeZero q]

/-- **Definition.** Reduction `ℤ^N → (ℤ/qℤ)^N`. -/
def modq (x : Fin N → ℤ) : Fin N → ZMod q := fun i => (x i : ZMod q)

/-- **Definition.** The representative in `[0, q)^N` of `g ∈ (ℤ/qℤ)^N`. -/
def liftZ (g : Fin N → ZMod q) : Fin N → ℤ := fun i => ((g i).val : ℤ)

lemma modq_liftZ (g : Fin N → ZMod q) : modq (liftZ g) = g := by
  funext i; simp [modq, liftZ]

/-- **Definition.** `(g, m) ↦ g̃ + q·m`, a bijection `(ℤ/qℤ)^N × ℤ^N ≃ ℤ^N`. -/
def qaryEquiv (q N : ℕ) [NeZero q] : (Fin N → ZMod q) × (Fin N → ℤ) ≃ (Fin N → ℤ) where
  toFun p := fun i => liftZ p.1 i + q * p.2 i
  invFun x := (modq x, fun i => x i / q)
  left_inv p := by
    obtain ⟨g, m⟩ := p
    have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    ext i
    · simp [modq, liftZ]
    · simp only [liftZ]
      rw [Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt (by positivity)
        (by exact_mod_cast (g i).val_lt), zero_add]
  right_inv x := by
    funext i
    simp only [liftZ, modq, ZMod.val_intCast]
    exact Int.emod_add_mul_ediv (x i) q

/-- **Definition.** The dot product on `(ℤ/qℤ)^N`. -/
def dot (x y : Fin N → ZMod q) : ZMod q := ∑ i, x i * y i

lemma dot_comm (x y : Fin N → ZMod q) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left (x y z : Fin N → ZMod q) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_zero_left (y : Fin N → ZMod q) : dot 0 y = 0 := by simp [dot]

/-- **Definition.** `H^⊥ = {y : ⟨h, y⟩ = 0 for all h ∈ H}`. `L_{H^⊥} = q·L̂_H`. -/
def perp (H : AddSubgroup (Fin N → ZMod q)) : AddSubgroup (Fin N → ZMod q) where
  carrier := {y | ∀ h ∈ H, dot h y = 0}
  add_mem' {a b} ha hb h hh := by
    rw [dot_comm, dot_add_left, dot_comm, ha h hh, dot_comm, hb h hh, add_zero]
  zero_mem' h _ := by rw [dot_comm, dot_zero_left]
  neg_mem' {a} ha h hh := by
    have := ha h hh
    simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at this ⊢
    rw [this, neg_zero]

lemma mem_perp {H : AddSubgroup (Fin N → ZMod q)} {y : Fin N → ZMod q} :
    y ∈ perp H ↔ ∀ h ∈ H, dot h y = 0 := Iff.rfl

open Classical in
/-- **Lemma** (orthogonality of characters on a subgroup).
`Σ_{h ∈ H} e(⟨h, y⟩/q) = |H|` if `y ∈ H^⊥`, and `0` otherwise. -/
theorem sum_char_subgroup (H : AddSubgroup (Fin N → ZMod q)) (y : Fin N → ZMod q) :
    ∑ h : H, ZMod.stdAddChar (dot h.1 y) = if y ∈ perp H then (Nat.card H : ℂ) else 0 := by
  split_ifs with hy
  · rw [Finset.sum_congr rfl fun h _ => by rw [hy h.1 h.2, AddChar.map_zero_eq_one]]
    simp [Nat.card_eq_fintype_card]
  · let ψ : AddChar H ℂ :=
      { toFun := fun h => ZMod.stdAddChar (dot h.1 y)
        map_zero_eq_one' := by simp [dot_zero_left]
        map_add_eq_mul' := fun a b => by
          simp only [AddSubgroup.coe_add, dot_add_left, AddChar.map_add_eq_mul] }
    have hψ : ψ ≠ 1 := by
      intro h1
      apply hy
      intro h hh
      have := DFunLike.congr_fun h1 ⟨h, hh⟩
      simp only [ψ, AddChar.coe_mk, one_apply] at this
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at this
      exact ZMod.injective_stdAddChar this
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-! ### Poisson summation over a coset of `qℤ^N` -/

lemma rho1_add_qmul {s : ℝ} (hs : s ≠ 0) (c : ℝ) (m : ℤ) :
    rho1 s (c + q * m) = rho1 (s / q) (m + c / q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [rho1]; congr 1; field_simp; ring

lemma summable_rho1_qmul {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    Summable fun m : ℤ => rho1 s (c + q * m) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simpa only [rho1_add_qmul hs] using summable_rho1_int (div_ne_zero hs hq) (c / q)

/-- **Lemma** (one-dimensional coset sum): `Σ_{m ∈ ℤ} ρ_s(c + qm) = (s/q)·Σ_n ρ_{q/s}(n)·e^{2πinc/q}`. -/
theorem poisson_rho1_qmul {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∑' m : ℤ, ((rho1 s (c + q * m) : ℝ) : ℂ)
      = (s / q : ℝ) * ∑' n : ℤ, ((rho1 (q / s) n : ℝ) : ℂ) * cexp (2 * π * I * n * c / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h := poisson_rho1 (div_pos hs hq) (c / q)
  rw [inv_div] at h
  have h1 : ∀ m : ℤ, ((rho1 s (c + q * m) : ℝ) : ℂ) = ((rho1 (s / q) (m + c / q) : ℝ) : ℂ) :=
    fun m => by rw [rho1_add_qmul hs.ne']
  have h2 : ∀ n : ℤ, cexp (2 * π * I * n * ((c / q : ℝ) : ℂ)) = cexp (2 * π * I * n * c / q) :=
    fun n => by rw [Complex.ofReal_div, mul_div_assoc, Complex.ofReal_natCast]
  rw [tsum_congr h1, h]
  simp only [h2]

lemma norm_cexp_two_pi_I (θ : ℝ) : ‖cexp (2 * π * I * (θ : ℂ) / q)‖ = 1 := by
  have : 2 * π * I * (θ : ℂ) / q = ((2 * π * θ / q : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_rho1_cexp (σ c : ℝ) (n : ℤ) :
    ‖((rho1 σ n : ℝ) : ℂ) * cexp (2 * π * I * n * c / q)‖ = rho1 σ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho1_nonneg _ _)]
  have : 2 * π * I * n * c / q = 2 * π * I * (((n : ℝ) * c : ℝ) : ℂ) / q := by push_cast; ring
  rw [this, norm_cexp_two_pi_I, mul_one]

/-- **Definition.** `ρ_s(g̃ + qℤ^N + u) = Σ_{m ∈ ℤ^N} ρ_s(g̃ + q·m + u)`. -/
noncomputable def cosetSum (s : ℝ) (g : Fin N → ZMod q) (u : Fin N → ℝ) : ℝ :=
  ∑' m : Fin N → ℤ, rho s (fun i => (liftZ g i : ℝ) + q * m i + u i)

/-- **Lemma** (Poisson summation over a coset of `qℤ^N`):
`ρ_s(g̃ + qℤ^N + u) = (s/q)^N·Σ_{w ∈ ℤ^N} ρ_{q/s}(w)·e^{2πi⟨w, g̃ + u⟩/q}`. -/
theorem poisson_coset {s : ℝ} (hs : 0 < s) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    ((cosetSum s g u : ℝ) : ℂ)
      = ((s / q : ℝ) : ℂ) ^ N * ∑' w : Fin N → ℤ, ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ)
          * cexp (2 * π * I * (∑ i, (w i : ℝ) * (liftZ g i + u i)) / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs' : q / s ≠ 0 := (div_pos hq hs).ne'
  -- factor the coset sum
  have h1 : cosetSum s g u = ∏ i, ∑' m : ℤ, rho1 s ((liftZ g i + u i : ℝ) + q * m) := by
    rw [cosetSum, ← tsum_pi_prod (R := ℝ)]
    · refine tsum_congr fun m => ?_
      rw [rho_eq_prod]; congr 1; ext i; congr 1; ring
    · intro i
      simpa [Real.norm_of_nonneg (rho1_nonneg _ _)] using summable_rho1_qmul hs.ne' _
  rw [h1, Complex.ofReal_prod]
  simp only [Complex.ofReal_tsum]
  simp only [poisson_rho1_qmul hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [← tsum_pi_prod]
  · refine tsum_congr fun w => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, rho_eq_prod, Complex.ofReal_prod]
    congr 1; congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro i
    exact (summable_rho1_int' hs').congr fun n => (norm_rho1_cexp _ _ _).symm

open Classical in
/-- **Definition.** `ρ_s(L_H + g̃ + u) = Σ_{h ∈ H} ρ_s((g + h)~ + qℤ^N + u)`, the Gaussian mass of
a coset of `L_H = {x : x mod q ∈ H}` (`cosetLatSum_eq_tsum` identifies it with the sum over
`{x : x mod q ∈ g + H}`). -/
noncomputable def cosetLatSum (s : ℝ) (H : AddSubgroup (Fin N → ZMod q)) (g : Fin N → ZMod q)
    (u : Fin N → ℝ) : ℝ :=
  ∑ h : H, cosetSum s (g + h.1) u

lemma dot_add_right (x y z : Fin N → ZMod q) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

lemma exp_dot_liftZ (w : Fin N → ℤ) (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    cexp (2 * π * I * (∑ i, (w i : ℝ) * (liftZ g i + u i)) / q)
      = ZMod.stdAddChar (dot (modq w) g)
          * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q) := by
  have hd : dot (modq w) g = ((∑ i, w i * liftZ g i : ℤ) : ZMod q) := by
    simp [dot, modq, liftZ]
  rw [hd, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma summable_rho_qs {s : ℝ} (hs : 0 < s) :
    Summable fun w : Fin N → ℤ => rho (q / s) (fun i => (w i : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [rho_eq_prod]
  exact summable_pi_prod (R := ℝ) (fun _ (n : ℤ) => rho1 (q / s) (n : ℝ)) fun _ => by
    simpa [Real.norm_of_nonneg (rho1_nonneg _ _)] using summable_rho1_int' (div_pos hq hs).ne'

open Classical in
/-- **Theorem** (Poisson summation over a `q`-ary lattice coset):
`ρ_s(L_H + g̃ + u) = (s/q)^N·|H|·Σ_{w ∈ L_{H^⊥}} ρ_{q/s}(w)·e^{2πi⟨w, g̃ + u⟩/q}`, i.e.
`ρ_s(L_H + v) = (s^N/det L_H)·Σ_{y ∈ L̂_H} ρ_{1/s}(y)·e^{2πi⟨y, v⟩}`. -/
theorem poisson_qary {s : ℝ} (hs : 0 < s) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) (u : Fin N → ℝ) :
    ((cosetLatSum s H g u : ℝ) : ℂ)
      = ((s / q : ℝ) : ℂ) ^ N * (Nat.card H : ℂ) * ∑' w : Fin N → ℤ,
          if modq w ∈ perp H then ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ)
            * ZMod.stdAddChar (dot (modq w) g)
            * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q) else 0 := by
  have hsum : ∀ h : H, Summable fun w : Fin N → ℤ =>
      ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ)
        * cexp (2 * π * I * (∑ i, (w i : ℝ) * (liftZ (g + h.1) i + u i)) / q) := fun h => by
    refine Summable.of_norm ?_
    refine (summable_rho_qs (q := q) (N := N) hs).congr fun w => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos _ _).le, norm_cexp_two_pi_I,
      mul_one]
  rw [cosetLatSum, Complex.ofReal_sum]
  simp only [poisson_coset hs]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun h _ => hsum h,
    mul_assoc (((s / q : ℝ) : ℂ) ^ N), ← tsum_mul_left (a := (Nat.card H : ℂ))]
  congr 1
  refine tsum_congr fun w => ?_
  simp only [exp_dot_liftZ, dot_add_right, AddChar.map_add_eq_mul]
  have : ∀ h : H, ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ)
      * (ZMod.stdAddChar (dot (modq w) g) * ZMod.stdAddChar (dot (modq w) h.1)
        * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q))
      = ((rho (q / s) (fun i => (w i : ℝ)) : ℝ) : ℂ) * ZMod.stdAddChar (dot (modq w) g)
        * cexp (2 * π * I * (∑ i, (w i : ℝ) * u i) / q) * ZMod.stdAddChar (dot h.1 (modq w)) :=
    fun h => by rw [dot_comm h.1]; ring
  rw [Finset.sum_congr rfl fun h _ => this h, ← Finset.mul_sum, sum_char_subgroup]
  split_ifs <;> ring

end FheSchemes.Gaussian
