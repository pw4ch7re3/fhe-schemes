/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Interpolation modulo `n` and the lifting polynomial ([GV23, §6.1, Lemma 3])

[GV23, Lemma 3] (quoted from Halevi–Shoup, EUROCRYPT 2015, as "[30, Corollary 5.5]"):
"For every prime `p` and exponent `e ⩾ 1`, there
exists a polynomial `F_e(y) ∈ ℤ[y]` of degree `p` such that for all integers `1 ⩽ e' ⩽ e`,
`−p/2 < w₀ ⩽ p/2` and `w₁`, it holds that `F_e(w₀ + p^{e'}w₁) = w₀ (mod p^{e'+1})`."

We prove it (degree `≤ p`) as follows. Write `F = y^p + p·H`. Then `p ∣ F'` everywhere, so by
Taylor expansion `F(w₀ + p^{e'}w₁) ≡ F(w₀) (mod p^{e'+1})`, and it remains to have
`F(w₀) ≡ w₀ (mod p^{e+1})`, i.e. `H(w₀) ≡ (w₀ - w₀^p)/p (mod p^e)` (an integer by Fermat) on
the `p` balanced residues. `H` is a Lagrange interpolant modulo `p^e` (`exists_interp_mod`): the
points differ by non-multiples of `p`, so the Lagrange denominators are units modulo `p^e`.
-/

namespace FheSchemes

open Polynomial Finset

/-- Lagrange basis numerator `∏_{k ∈ s, k ≠ j} (X - k)`. -/
noncomputable def interpBasis (s : Finset ℤ) (j : ℤ) : ℤ[X] := ∏ k ∈ s.erase j, (X - C k)

lemma eval_interpBasis_of_ne {s : Finset ℤ} {j l : ℤ} (hl : l ∈ s) (hlj : l ≠ j) :
    (interpBasis s j).eval l = 0 := by
  rw [interpBasis, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hlj, hl⟩) (by simp)

lemma eval_interpBasis_self (s : Finset ℤ) (j : ℤ) :
    (interpBasis s j).eval j = ∏ k ∈ s.erase j, (j - k) := by
  simp [interpBasis, eval_prod]

lemma natDegree_interpBasis_le {s : Finset ℤ} {j : ℤ} (hj : j ∈ s) :
    (interpBasis s j).natDegree ≤ s.card - 1 := by
  rw [interpBasis]
  refine (natDegree_prod_le (s.erase j) fun k => X - C k).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun k _ => natDegree_X_sub_C (k : ℤ), sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem hj]

/-- **Theorem** (interpolation modulo `n`). If the points of `s` differ pairwise by elements
coprime to `n`, any values on `s` are taken modulo `n` by an integer polynomial of degree
`< |s|`. -/
theorem exists_interp_mod {n : ℤ} (s : Finset ℤ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsCoprime (x - y) n) (f : ℤ → ℤ) :
    ∃ H : ℤ[X], H.natDegree ≤ s.card - 1 ∧ ∀ x ∈ s, n ∣ H.eval x - f x := by
  have hu : ∀ j ∈ s, ∃ u : ℤ, n ∣ u * ∏ k ∈ s.erase j, (j - k) - 1 := by
    intro j hj
    have : IsCoprime (∏ k ∈ s.erase j, (j - k)) n := IsCoprime.prod_left fun k hk =>
      hs j hj k (mem_erase.1 hk).2 (mem_erase.1 hk).1.symm
    obtain ⟨u, v, huv⟩ := this
    exact ⟨u, ⟨-v, by linear_combination huv⟩⟩
  choose! u hu using hu
  refine ⟨∑ j ∈ s, C (f j * u j) * interpBasis s j, ?_, fun x hx => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans (natDegree_interpBasis_le hj)
  · rw [eval_finsetSum, Finset.sum_eq_single x
      (fun j _ hjx => by rw [eval_mul, eval_interpBasis_of_ne hx (Ne.symm hjx), mul_zero])
      (fun h => absurd hx h), eval_mul, eval_C, eval_interpBasis_self]
    obtain ⟨c, hc⟩ := hu x hx
    exact ⟨f x * c, by linear_combination f x * hc⟩

/-- `w` is a balanced digit modulo `p`: `-p/2 < w ≤ p/2`. -/
def IsBalancedDigit (p : ℕ) (w : ℤ) : Prop := -(p : ℤ) < 2 * w ∧ 2 * w ≤ p

/-- The `p` balanced digits `{w : -p/2 < w ≤ p/2}`. -/
def balancedDigits (p : ℕ) : Finset ℤ := (Finset.Icc (-(p : ℤ)) p).filter fun w => -(p : ℤ) < 2 * w ∧ 2 * w ≤ p

lemma mem_balancedDigits {p : ℕ} {w : ℤ} : w ∈ balancedDigits p ↔ IsBalancedDigit p w := by
  unfold balancedDigits IsBalancedDigit
  simp only [mem_filter, mem_Icc, and_iff_right_iff_imp]
  intro h; constructor <;> omega

lemma dvd_sub_balanced {p : ℕ} {x y : ℤ} (hx : IsBalancedDigit p x) (hy : IsBalancedDigit p y)
    (h : (p : ℤ) ∣ x - y) : x = y := by
  have := Int.eq_zero_of_abs_lt_dvd h (by unfold IsBalancedDigit at hx hy; rw [abs_lt]; omega)
  omega

lemma card_balancedDigits_le (p : ℕ) [NeZero p] : (balancedDigits p).card ≤ p := by
  have : (balancedDigits p).card ≤ (Finset.univ : Finset (ZMod p)).card :=
    Finset.card_le_card_of_injOn (fun w : ℤ => (w : ZMod p)) (fun _ _ => mem_univ _)
      fun x hx y hy hxy => dvd_sub_balanced (mem_balancedDigits.1 hx) (mem_balancedDigits.1 hy)
        ((ZMod.intCast_eq_intCast_iff_dvd_sub y x p).1 hxy.symm)
  simpa [ZMod.card] using this

/-- **Theorem** (lifting polynomial, [GV23, §6.1, Lemma 3]). -/
theorem exists_liftingPoly (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    ∃ F : ℤ[X], F.natDegree ≤ p ∧ ∀ e', 1 ≤ e' → e' ≤ e → ∀ w₀ w₁ : ℤ, IsBalancedDigit p w₀ →
      (p : ℤ) ^ (e' + 1) ∣ F.eval (w₀ + p ^ e' * w₁) - w₀ := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  -- the interpolant `H`
  obtain ⟨H, hHdeg, hH⟩ := exists_interp_mod (n := (p : ℤ) ^ e) (balancedDigits p)
    (fun x hx y hy hxy => by
      refine IsCoprime.pow_right ?_
      refine isCoprime_comm.1 (hprime.coprime_iff_not_dvd.2 fun h => ?_)
      exact hxy (dvd_sub_balanced (mem_balancedDigits.1 hx) (mem_balancedDigits.1 hy) h))
    (fun w => (w - w ^ p) / p)
  set F : ℤ[X] := X ^ p + C (p : ℤ) * H with hF
  refine ⟨F, ?_, fun e' he'1 he' w₀ w₁ hw₀ => ?_⟩
  · refine natDegree_add_le_of_degree_le (by rw [natDegree_X_pow]) ?_
    refine (natDegree_C_mul_le _ _).trans (hHdeg.trans ?_)
    have := card_balancedDigits_le p; omega
  -- Fermat: `p ∣ w₀ - w₀^p`
  have hferm : (p : ℤ) ∣ w₀ - w₀ ^ p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
  -- `F(w₀) ≡ w₀ (mod p^{e+1})`
  have hFw : (p : ℤ) ^ (e + 1) ∣ F.eval w₀ - w₀ := by
    obtain ⟨c, hc⟩ := hH w₀ (mem_balancedDigits.2 hw₀)
    obtain ⟨d, hd⟩ := hferm
    have hq : (w₀ - w₀ ^ p) / p = d := by rw [hd, Int.mul_ediv_cancel_left _ hp0]
    rw [hq] at hc
    refine ⟨c, ?_⟩
    simp only [hF, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination (p : ℤ) * hc - hd
  -- `F' = p·(...)`
  have hder : ∀ x, (p : ℤ) ∣ F.derivative.eval x := fun x => by
    simp only [hF, derivative_add, derivative_X_pow, derivative_C_mul, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    exact dvd_add (dvd_mul_of_dvd_left (by simp) _) (dvd_mul_right _ _)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he'1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he'
  obtain ⟨k, hk⟩ := binomExpansion F w₀ ((p : ℤ) ^ (d + 1) * w₁)
  obtain ⟨a, ha⟩ := hFw
  obtain ⟨b, hb⟩ := hder w₀
  rw [hk]
  refine ⟨p ^ m * a + b * w₁ + k * p ^ d * w₁ ^ 2, ?_⟩
  have ha' : F.eval w₀ = w₀ + (p : ℤ) ^ (d + 1 + m + 1) * a := by linear_combination ha
  rw [ha', hb]; ring

end FheSchemes
