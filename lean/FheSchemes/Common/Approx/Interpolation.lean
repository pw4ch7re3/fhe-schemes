/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Polynomial interpolation error ([HK20, §4.1, Theorem 1])

[HK20, Theorem 1]: if `f ∈ C^{n+1}[a,b]` and `p` of degree `≤ n` interpolates `f` at `n + 1`
distinct nodes `t_0, …, t_n ∈ [a, b]`, then for every `t ∈ [a, b]` there is `ψ_t ∈ [a, b]` with

  `f(t) − p(t) = f^{(n+1)}(ψ_t)/(n+1)! · ∏ (t − t_i)`.            (Eq. 2)

The standard proof uses the generalized Rolle theorem (`exists_iteratedDeriv_eq_zero`), proved
here from Mathlib's Rolle theorem by sorting the zeros. We take `f` to be `C^{n+1}` on all of
`ℝ` (the case used by [HK20], `f = cos(2π·)`). The nodes are a `Finset` and `w = nodePoly T`.
Corollary `abs_sub_le_of_interp` is the bound behind [HK20, Eq. 3].
-/

namespace FheSchemes.Approx

open Polynomial Finset Real

/-- One application of Rolle: zeros of `g` on `k + 2` points of `[a, b]` give zeros of `g'` on
`k + 1` points of `[a, b]`. -/
lemma exists_deriv_zeros {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} {k : ℕ}
    {s : Finset ℝ} (hs : s.card = k + 2) (hsab : (s : Set ℝ) ⊆ Set.Icc a b) (hz : ∀ x ∈ s, g x = 0) :
    ∃ s' : Finset ℝ, s'.card = k + 1 ∧ (s' : Set ℝ) ⊆ Set.Icc a b ∧ ∀ x ∈ s', deriv g x = 0 := by
  set e := s.orderEmbOfFin hs
  have hlt : ∀ i : Fin (k + 1), e i.castSucc < e i.succ :=
    fun i => e.strictMono (Fin.castSucc_lt_succ)
  have hc : ∀ i : Fin (k + 1), ∃ c ∈ Set.Ioo (e i.castSucc) (e i.succ), deriv g c = 0 := by
    intro i
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero (hlt i) hg.continuous.continuousOn
      (by rw [hz _ (s.orderEmbOfFin_mem hs _), hz _ (s.orderEmbOfFin_mem hs _)])
    exact ⟨c, hc, hd⟩
  choose c hcI hcd using hc
  have hmono : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    calc c i.castSucc < e i.castSucc.succ := (hcI _).2
      _ = e i.succ.castSucc := by congr 1
      _ < c i.succ := (hcI _).1
  refine ⟨univ.image c, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
  · intro x hx
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    have h1 := hsab (s.orderEmbOfFin_mem hs i.castSucc)
    have h2 := hsab (s.orderEmbOfFin_mem hs i.succ)
    exact ⟨h1.1.trans (hcI i).1.le, (hcI i).2.le.trans h2.2⟩
  · intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hcd i

/-- **Generalized Rolle theorem.** If `g ∈ C^{m}` vanishes at `m + 1` distinct points of
`[a, b]` then `g^{(m)}` vanishes somewhere in `[a, b]`. -/
theorem exists_iteratedDeriv_eq_zero {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ m g) {a b : ℝ}
    {s : Finset ℝ} (hs : s.card = m + 1) (hsab : (s : Set ℝ) ⊆ Set.Icc a b)
    (hz : ∀ x ∈ s, g x = 0) : ∃ ψ ∈ Set.Icc a b, iteratedDeriv m g ψ = 0 := by
  -- zeros of `g^{(j)}` on `m + 1 − j` points
  have key : ∀ j ≤ m, ∃ s' : Finset ℝ, s'.card = m - j + 1 ∧ (s' : Set ℝ) ⊆ Set.Icc a b ∧
      ∀ x ∈ s', iteratedDeriv j g x = 0 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨s, by simpa using hs, hsab, by simpa using hz⟩
    | succ j ih =>
      intro hj
      obtain ⟨s', hc, hsub, hz'⟩ := ih (by omega)
      have hd : Differentiable ℝ (iteratedDeriv j g) :=
        hg.differentiable_iteratedDeriv j (by exact_mod_cast (show j < m by omega))
      obtain ⟨s'', hc', hsub', hz''⟩ :=
        exists_deriv_zeros (k := m - (j + 1)) hd (by rw [hc]; omega) hsub hz'
      exact ⟨s'', hc', hsub', by simpa [iteratedDeriv_succ] using hz''⟩
  obtain ⟨s', hc, hsub, hz'⟩ := key m le_rfl
  obtain ⟨x, hx⟩ : s'.Nonempty := by rw [← card_pos, hc]; omega
  exact ⟨x, hsub hx, hz' x hx⟩

/-- The node polynomial `w(t) = ∏_{i} (t − t_i)` ([HK20, §4.1]). -/
noncomputable def nodePoly (T : Finset ℝ) : ℝ[X] := ∏ x ∈ T, (X - C x)

lemma nodePoly_monic (T : Finset ℝ) : (nodePoly T).Monic :=
  monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x

lemma natDegree_nodePoly (T : Finset ℝ) : (nodePoly T).natDegree = T.card := by
  rw [nodePoly, natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x]
  simp

lemma eval_nodePoly (T : Finset ℝ) (t : ℝ) : (nodePoly T).eval t = ∏ x ∈ T, (t - x) := by
  simp [nodePoly, eval_prod]

/-- The `deg`-th derivative of a monic polynomial of degree `deg` is the constant `deg!`. -/
lemma iterate_derivative_monic_eval {p : ℝ[X]} (hp : p.Monic) (t : ℝ) :
    (derivative^[p.natDegree] p).eval t = p.natDegree.factorial := by
  have hdeg : (derivative^[p.natDegree] p).natDegree = 0 := by
    have := natDegree_iterate_derivative p p.natDegree
    omega
  rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, hp.coeff_natDegree, nsmul_eq_mul, mul_one]

lemma hasDerivAt_iterate_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (derivative^[k] p).eval y) ((derivative^[k + 1] p).eval x) x := by
  rw [Function.iterate_succ_apply']
  exact (derivative^[k] p).hasDerivAt x

/-- **Theorem 1** ([HK20, §4.1], interpolation error, Eq. 2). -/
theorem interp_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {a b : ℝ} (hab : a ≤ b)
    {T : Finset ℝ} (hT : T.card = n + 1) (hTab : (T : Set ℝ) ⊆ Set.Icc a b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hinterp : ∀ x ∈ T, p.eval x = f x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ ψ ∈ Set.Icc a b, f t - p.eval t =
      iteratedDeriv (n + 1) f ψ / (n + 1).factorial * (nodePoly T).eval t := by
  by_cases htT : t ∈ T
  · refine ⟨a, ⟨le_rfl, hab⟩, ?_⟩
    rw [hinterp t htT, sub_self, eval_nodePoly, prod_eq_zero htT (sub_self t), mul_zero]
  set w := nodePoly T
  have hwt : w.eval t ≠ 0 := by
    rw [eval_nodePoly]
    exact prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 fun h => htT (h ▸ hx)
  set lam := (f t - p.eval t) / w.eval t
  set g : ℝ → ℝ := fun x => f x - p.eval x - lam * w.eval x
  -- iterated derivatives of `g`
  have hgk : ∀ k ≤ n + 1, iteratedDeriv k g =
      fun x => iteratedDeriv k f x - (derivative^[k] p).eval x - lam * (derivative^[k] w).eval x := by
    intro k
    induction k with
    | zero => intro _; simp [g]
    | succ k ih =>
      intro hk
      rw [iteratedDeriv_succ, ih (by omega)]
      funext x
      have hfd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact ((hf.differentiable_iteratedDeriv k
          (by exact_mod_cast (show k < n + 1 by omega))) x).hasDerivAt
      exact (((hfd.sub (hasDerivAt_iterate_eval p k x)).sub
        ((hasDerivAt_iterate_eval w k x).const_mul lam))).deriv
  have hgC : ContDiff ℝ (n + 1) g := by
    have hpC : ContDiff ℝ (n + 1) (fun x => p.eval x) := by
      simpa using p.contDiff_aeval (𝕜 := ℝ) (n + 1)
    have hwC : ContDiff ℝ (n + 1) (fun x => w.eval x) := by
      simpa using w.contDiff_aeval (𝕜 := ℝ) (n + 1)
    exact (hf.sub hpC).sub (contDiff_const.mul hwC)
  have hcard : (insert t T).card = n + 1 + 1 := by rw [card_insert_of_notMem htT, hT]
  have hsub : ((insert t T : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := by
    rw [coe_insert]; exact Set.insert_subset ht hTab
  have hz : ∀ x ∈ insert t T, g x = 0 := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp only [g, lam]; field_simp; ring
    · simp only [g, hinterp x hx, w, eval_nodePoly, prod_eq_zero hx (sub_self x)]; ring
  obtain ⟨ψ, hψ, h0⟩ := exists_iteratedDeriv_eq_zero hgC hcard hsub hz
  refine ⟨ψ, hψ, ?_⟩
  rw [hgk _ le_rfl] at h0
  simp only at h0
  rw [iterate_derivative_eq_zero (by omega), eval_zero,
    show n + 1 = w.natDegree by rw [natDegree_nodePoly, hT],
    iterate_derivative_monic_eval (nodePoly_monic T)] at h0
  rw [show w.natDegree = n + 1 by rw [natDegree_nodePoly, hT]] at h0
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show iteratedDeriv (n + 1) f ψ = lam * (n + 1).factorial by linarith]
  simp only [lam]
  field_simp

/-- **Corollary** (the bound behind [HK20, Eq. 3]): if `|f^{(n+1)}| ≤ M` on `[a, b]`, then
`|f(t) − p(t)| ≤ M/(n+1)! · |w(t)|`. -/
theorem abs_sub_le_of_interp {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {a b : ℝ}
    (hab : a ≤ b) {T : Finset ℝ} (hT : T.card = n + 1) (hTab : (T : Set ℝ) ⊆ Set.Icc a b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hinterp : ∀ x ∈ T, p.eval x = f x) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDeriv (n + 1) f x| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - p.eval t| ≤ M / (n + 1).factorial * |(nodePoly T).eval t| := by
  obtain ⟨ψ, hψ, h⟩ := interp_error hf hab hT hTab hp hinterp ht
  rw [h, abs_mul, abs_div, Nat.abs_cast]
  gcongr
  exact hM ψ hψ

/-- `d^k/dt^k cos(ct) = c^k cos(ct + kπ/2)`. -/
lemma iteratedDeriv_cos_mul (c : ℝ) : ∀ k : ℕ,
    iteratedDeriv k (fun t => Real.cos (c * t)) = fun t => c ^ k * Real.cos (c * t + k * (π / 2))
  | 0 => by simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cos_mul c k]
    funext t
    have h : HasDerivAt (fun t => c ^ k * Real.cos (c * t + k * (π / 2)))
        (c ^ k * (-Real.sin (c * t + k * (π / 2)) * c)) t := by
      have := ((hasDerivAt_id t).const_mul c).add_const (k * (π / 2))
      simpa using (this.cos).const_mul (c ^ k)
    rw [h.deriv, show c * t + ((k + 1 : ℕ) : ℝ) * (π / 2) = (c * t + k * (π / 2)) + π / 2 by
      push_cast; ring, Real.cos_add_pi_div_two]
    ring

/-- `|d^k/dt^k cos(ct)| ≤ |c|^k`; for `cos(2πt)` this is the factor `(2π)^{n+1}` of [HK20, Eq. 3]. -/
lemma abs_iteratedDeriv_cos_mul_le (c : ℝ) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun t => Real.cos (c * t)) t| ≤ |c| ^ k := by
  rw [iteratedDeriv_cos_mul, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- **[HK20, Eq. 3]** for `f = cos(2π·)`: an interpolant of degree `≤ n` at `n + 1` nodes in
`[a, b]` satisfies `|cos(2πt) − p(t)| ≤ (2π)^{n+1}/(n+1)! · |w(t)|` on `[a, b]`. -/
theorem abs_cos_sub_interp_le {n : ℕ} {a b : ℝ} (hab : a ≤ b) {T : Finset ℝ}
    (hT : T.card = n + 1) (hTab : (T : Set ℝ) ⊆ Set.Icc a b) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hinterp : ∀ x ∈ T, p.eval x = Real.cos (2 * π * x)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |Real.cos (2 * π * t) - p.eval t| ≤
      (2 * π) ^ (n + 1) / (n + 1).factorial * |(nodePoly T).eval t| := by
  have hf : ContDiff ℝ (n + 1) (fun t => Real.cos (2 * π * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h := abs_sub_le_of_interp hf hab hT hTab hp hinterp
    (M := (2 * π) ^ (n + 1)) (fun x _ => by
      simpa [abs_of_pos Real.pi_pos] using abs_iteratedDeriv_cos_mul_le (2 * π) (n + 1) x) ht
  simpa using h

end FheSchemes.Approx
