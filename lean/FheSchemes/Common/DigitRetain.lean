/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LiftingPolynomial
import FheSchemes.Common.Centered

/-!
# The lowest digit retain polynomial ([GV23, §6.2, Lemma 4] = [CH18, §3.2, Lemma 3])

[GV23, Lemma 4]: "For every prime `p` and exponent `e ⩾ 1`, there exists a polynomial
`G_e(y) ∈ ℤ[y]` of degree at most `(e − 1)(p − 1) + 1` such that for all integers
`−p/2 < w₀ ⩽ p/2`, it holds that `G_e(w₀ + p·w₁) = w₀ (mod p^e)`."

[CH18, Lemma 3] proves this for `f(x) = x − G(x)` by writing `f` in the binomial basis
`f(x) = Σ_m a(m)·(x choose m)` and showing (i) `p^e ∣ a(m)` for `m > (e−1)(p−1)+1` and
(ii) `a(m)/m!` is `p`-integral. We follow the same route with forward differences
`a(m) = Δ^m h(0)` of `h(n) = n − [n]_p`:

* `dvd_fwdDiff_iter_of_periodic`: if `ψ` is `p`-periodic with values divisible by `p^a`, then
  `p^{a + ⌊(k−1)/(p−1)⌋} ∣ Δ^k ψ` for `k ≥ 1` (from `Σ_{j=1}^{p} (p choose j) Δ^j ψ = 0`);
* applied to `ψ = Δh` (periodic, divisible by `p`), `p^{1 + ⌊(k−2)/(p−1)⌋} ∣ a(k)` for `k ≥ 2`,
  which gives (i), and (ii) via Legendre's bound `(p−1)·v_p(k!) < k`;
* the `p`-integral coefficients are made integral modulo `p^e` by inverting the prime-to-`p`
  part of `k!`, giving `G ∈ ℤ[y]` of the same degree.
-/

namespace FheSchemes

open Polynomial Finset fwdDiff

/-- `Δ` on `ℕ → ℤ`, step `1`. -/
local notation "Δ" => fwdDiff (1 : ℕ) (G := ℤ)

lemma fwdDiff_iter_periodic {p : ℕ} {φ : ℕ → ℤ} (hφ : ∀ y, φ (y + p) = φ y) (k y : ℕ) :
    (Δ^[k] φ) (y + p) = (Δ^[k] φ) y := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ => ?_
  rw [show y + p + j • 1 = (y + j • 1) + p by simp only [smul_eq_mul, mul_one]; ring, hφ]

lemma dvd_fwdDiff_iter {n : ℤ} {φ : ℕ → ℤ} (h : ∀ y, n ∣ φ y) (k y : ℕ) : n ∣ (Δ^[k] φ) y := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact dvd_sum fun j _ => by rw [smul_eq_mul]; exact Dvd.dvd.mul_left (h _) _

/-- On `p`-periodic functions, `Δ^p ψ = −Σ_{j<p−1} (p choose j+1)·Δ^{j+1} ψ`. -/
lemma fwdDiff_iter_p_of_periodic {p : ℕ} (hp : 1 ≤ p) {ψ : ℕ → ℤ} (hψ : ∀ y, ψ (y + p) = ψ y)
    (y : ℕ) : (Δ^[p] ψ) y = -∑ j ∈ range (p - 1), (p.choose (j + 1) : ℤ) * (Δ^[j + 1] ψ) y := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) ψ p y
  rw [smul_eq_mul, mul_one, hψ, sum_range_succ'] at h
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [sum_range_succ] at h
  simp only [Nat.choose_zero_right, Function.iterate_zero, id_eq, one_smul, Nat.choose_self,
    Nat.add_sub_cancel, nsmul_eq_mul] at h ⊢
  linear_combination -h

/-- **Lemma** (the valuation of iterated differences of a periodic function). -/
theorem dvd_fwdDiff_iter_of_periodic {p : ℕ} (hp : p.Prime) {a : ℕ} {ψ : ℕ → ℤ}
    (hψ : ∀ y, ψ (y + p) = ψ y) (hdvd : ∀ y, (p : ℤ) ^ a ∣ ψ y) :
    ∀ k, 1 ≤ k → ∀ y, (p : ℤ) ^ (a + (k - 1) / (p - 1)) ∣ (Δ^[k] ψ) y := by
  have hp2 := hp.two_le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk y
    rcases Nat.lt_or_ge k p with hkp | hkp
    · rw [Nat.div_eq_of_lt (by omega), add_zero]
      exact dvd_fwdDiff_iter hdvd k y
    obtain ⟨m, rfl⟩ : ∃ m, k = m + p := ⟨k - p, by omega⟩
    have hper : ∀ y, (Δ^[m] ψ) (y + p) = (Δ^[m] ψ) y := fun y => fwdDiff_iter_periodic hψ m y
    rw [add_comm m p, Function.iterate_add_apply, fwdDiff_iter_p_of_periodic (by omega) hper, dvd_neg]
    refine dvd_sum fun j hj => ?_
    rw [mem_range] at hj
    rw [← Function.iterate_add_apply]
    have hc : (p : ℤ) ∣ (p.choose (j + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) (by omega)
    have hi := ih (j + 1 + m) (by omega) (by omega) y
    have hle : a + (p + m - 1) / (p - 1) ≤ 1 + (a + (j + 1 + m - 1) / (p - 1)) := by
      have e1 : p + m - 1 = m + 1 * (p - 1) := by omega
      rw [e1, Nat.add_mul_div_right _ _ (by omega)]
      have : m / (p - 1) ≤ (j + 1 + m - 1) / (p - 1) := Nat.div_le_div_right (by omega)
      omega
    exact (pow_dvd_pow (p : ℤ) hle).trans (by rw [pow_add, pow_one]; exact mul_dvd_mul hc hi)

/-- The balanced lowest digit `[n]_p` as a function on `ℕ`. -/
def lowDigit (p : ℕ) (n : ℕ) : ℤ := centered ((n : ZMod p))

/-- `h(n) = n − [n]_p`, the function removing the lowest digit ([CH18, Lemma 3]). -/
def removeLow (p : ℕ) (n : ℕ) : ℤ := n - lowDigit p n

lemma lowDigit_periodic (p y : ℕ) : lowDigit p (y + p) = lowDigit p y := by
  simp [lowDigit]

lemma fwdDiff_removeLow_periodic (p y : ℕ) :
    (Δ (removeLow p)) (y + p) = (Δ (removeLow p)) y := by
  simp only [fwdDiff, removeLow, show y + p + 1 = (y + 1) + p by ring, lowDigit_periodic]
  push_cast; ring

lemma dvd_fwdDiff_removeLow (p y : ℕ) : (p : ℤ) ∣ (Δ (removeLow p)) y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [fwdDiff, removeLow, lowDigit]

/-- `p^{1 + ⌊(k−2)/(p−1)⌋} ∣ Δ^k h` for `k ≥ 2`. -/
lemma dvd_fwdDiff_iter_removeLow {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) (y : ℕ) :
    (p : ℤ) ^ (1 + (k - 2) / (p - 1)) ∣ (Δ^[k] (removeLow p)) y := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have := dvd_fwdDiff_iter_of_periodic hp (a := 1) (fwdDiff_removeLow_periodic p)
    (fun y => by rw [pow_one]; exact dvd_fwdDiff_removeLow p y) k (by omega) y
  rwa [show k - 1 = k + 1 - 2 by omega] at this

/-- Legendre: `v_p(k!) ≤ 1 + ⌊(k−2)/(p−1)⌋` for `k ≥ 2` (from `(p−1)·v_p(k!) < k`). -/
lemma factorization_factorial_le {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    k.factorial.factorization p ≤ 1 + (k - 2) / (p - 1) := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  rw [Nat.factorization_def _ hp]
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (n := k) (by omega)
  set v := multiplicity p k.factorial
  have h1 : (p - 1) * v ≤ (k - 2) + (p - 1) := by omega
  have h2 : v ≤ ((k - 2) + (p - 1)) / (p - 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  rw [Nat.add_div_right _ (by omega)] at h2
  omega

/-- **Theorem** (lowest digit retain polynomial, [GV23, §6.2, Lemma 4], [CH18, Lemma 3]). -/
theorem exists_digitRetainPoly (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    ∃ G : ℤ[X], G.natDegree ≤ (e - 1) * (p - 1) + 1 ∧ ∀ w₀ w₁ : ℤ, IsBalancedDigit p w₀ →
      (p : ℤ) ^ e ∣ G.eval (w₀ + p * w₁) - w₀ := by
  have hp2 := hp.out.two_le
  have : NeZero p := ⟨by omega⟩
  set D := (e - 1) * (p - 1) + 1 with hD
  set a : ℕ → ℤ := fun k => (Δ^[k] (removeLow p)) 0 with ha
  -- (i) `p^e ∣ a k` for `k > D`
  have hbig : ∀ k, D < k → (p : ℤ) ^ e ∣ a k := fun k hk => by
    refine (pow_dvd_pow _ ?_).trans (dvd_fwdDiff_iter_removeLow hp.out k (by omega) 0)
    have : (e - 1) * (p - 1) ≤ k - 2 := by omega
    have := Nat.div_le_div_right (c := p - 1) this
    rw [Nat.mul_div_cancel _ (by omega)] at this
    omega
  -- (ii) `p^{v_p(k!)} ∣ a k`
  have hint : ∀ k : ℕ, (p : ℤ) ^ k.factorial.factorization p ∣ a k := fun k => by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : k.factorial = 1 := by interval_cases k <;> rfl
      rw [this]; simp
    · exact (pow_dvd_pow _ (factorization_factorial_le hp.out k hk)).trans
        (dvd_fwdDiff_iter_removeLow hp.out k hk 0)
  choose b hb using hint
  -- inverse of the prime-to-`p` part of `k!` modulo `p^e`
  have hu : ∀ k : ℕ, ∃ u : ℤ, (p : ℤ) ^ e ∣ u * (ordCompl[p] k.factorial : ℕ) - 1 := fun k => by
    have hc : IsCoprime ((ordCompl[p] k.factorial : ℕ) : ℤ) ((p : ℤ) ^ e) := by
      refine IsCoprime.pow_right ?_
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact (Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero k)).symm
    obtain ⟨u, v, huv⟩ := hc
    exact ⟨u, ⟨-v, by linear_combination huv⟩⟩
  choose u hu using hu
  set H : ℤ[X] := ∑ k ∈ range (D + 1), C (u k * b k) * descPochhammer ℤ k with hH
  set G : ℤ[X] := X - H with hG
  -- `H(n) ≡ h(n) (mod p^e)` for natural `n`
  have hHn : ∀ n : ℕ, (p : ℤ) ^ e ∣ H.eval (n : ℤ) - removeLow p n := fun n => by
    have hN := shift_eq_sum_fwdDiff_iter (1 : ℕ) (removeLow p) n 0
    rw [zero_add, smul_eq_mul, mul_one] at hN
    -- extend the Newton sum to `range (max n D + 1)`
    set K := max n D + 1
    have hK : n + 1 ≤ K ∧ D + 1 ≤ K :=
      ⟨Nat.succ_le_succ (le_max_left _ _), Nat.succ_le_succ (le_max_right _ _)⟩
    have hN' : removeLow p n = ∑ k ∈ range K, (n.choose k : ℤ) * a k := by
      rw [hN]
      refine sum_subset (range_mono hK.1) (fun k hk hkn => ?_) |>.trans
        (sum_congr rfl fun k _ => by rw [nsmul_eq_mul])
      rw [mem_range, not_lt] at hkn
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    have hsplit : ∑ k ∈ range K, (n.choose k : ℤ) * a k
        = ∑ k ∈ range (D + 1), (n.choose k : ℤ) * a k
          + ∑ k ∈ range K \ range (D + 1), (n.choose k : ℤ) * a k := by
      rw [add_comm, sum_sdiff (range_mono hK.2)]
    rw [hN', hsplit, hH, eval_finsetSum]
    have hrest : (p : ℤ) ^ e ∣ ∑ k ∈ range K \ range (D + 1), (n.choose k : ℤ) * a k :=
      dvd_sum fun k hk => by
        rw [mem_sdiff, mem_range, mem_range, not_lt] at hk
        exact Dvd.dvd.mul_left (hbig k (by omega)) _
    have hterm : ∀ k ∈ range (D + 1), (p : ℤ) ^ e ∣
        (C (u k * b k) * descPochhammer ℤ k).eval (n : ℤ) - (n.choose k : ℤ) * a k := by
      intro k _
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      have hk : (k.factorial : ℤ) = (p : ℤ) ^ k.factorial.factorization p
          * (ordCompl[p] k.factorial : ℕ) := by
        exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self k.factorial p).symm
      obtain ⟨c, hc⟩ := hu k
      refine ⟨c * b k * (p : ℤ) ^ k.factorial.factorization p * n.choose k, ?_⟩
      push_cast
      rw [hk, hb k]
      linear_combination (b k * (p : ℤ) ^ k.factorial.factorization p * n.choose k) * hc
    have := dvd_sub (dvd_sum hterm) hrest
    rw [sum_sub_distrib] at this
    convert this using 1
    ring
  refine ⟨G, ?_, fun w₀ w₁ hw => ?_⟩
  · rw [hG]
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]; omega) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]; exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  -- reduce `x = w₀ + p w₁` to a natural number modulo `p^e`
  set x := w₀ + p * w₁
  have hpe : (0 : ℤ) < (p : ℤ) ^ e := by positivity
  set n : ℕ := (x % (p : ℤ) ^ e).toNat
  have hn : (n : ℤ) = x % (p : ℤ) ^ e := Int.toNat_of_nonneg (Int.emod_nonneg _ hpe.ne')
  have hxn : (p : ℤ) ^ e ∣ x - n := by rw [hn, Int.emod_def]; exact ⟨x / (p : ℤ) ^ e, by ring⟩
  have hGx : (p : ℤ) ^ e ∣ G.eval x - G.eval (n : ℤ) := hxn.trans (sub_dvd_eval_sub _ _ _)
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  -- `[n]_p = w₀`
  have hlow : lowDigit p n = w₀ := by
    have hpdvd : (p : ℤ) ∣ x - n := by
      exact (dvd_pow_self _ (by omega)).trans hxn
    refine dvd_sub_balanced ?_ hw ?_
    · have := centered_mul_two_mem_Ioc ((n : ZMod p))
      simp only [Set.mem_Ioc] at this
      exact ⟨by unfold lowDigit; linarith [this.1], by unfold lowDigit; linarith [this.2]⟩
    · have h1 : (p : ℤ) ∣ lowDigit p n - n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [lowDigit]
      have h2 : (p : ℤ) ∣ x - w₀ := ⟨w₁, by ring⟩
      have := dvd_add (dvd_sub h1 hpdvd) h2
      convert this using 1; ring
  have hGn : (p : ℤ) ^ e ∣ G.eval (n : ℤ) - w₀ := by
    have := hHn n
    rw [hG, eval_sub, eval_X]
    rw [removeLow, hlow] at this
    convert dvd_neg.2 this using 1; ring
  convert dvd_add hGx hGn using 1; ring

end FheSchemes
