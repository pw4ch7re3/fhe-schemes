/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeySquash
import FheSchemes.Common.GradeSchoolAddition
import FheSchemes.Common.RippleCarryDepth

/-!
# The augmented decryption polynomial of squashed CMNT11 ([CMNT11, §5.2, Theorem 5.1])

[CMNT11, Theorem 5.1]: "Let `E` be the scheme above, and let `D_E` be the set of augmented
(squashed) decryption circuits. Then, `D_E ⊂ C(P_E)`." The proof expresses
`m ← [c* − ⌊Σ s_i·z_i⌉]_2` as a polynomial in the bits of `c*`, the `s_i` and the `z_i`: the
`a_i = s_i·z_i` are added by grade-school addition (`Common/GradeSchoolAddition`, Lemma 5.2),
"the parity of the integer closest to `Σ a_i` is obtained by xor-ing the Hamming weights of
column `0` and `−1`, and the decryption `m` is then computed as the xor of the result with the
least significant bit of `c*`."

* `decPoly n`: that polynomial over `𝔽_2` in the variables `lsb(c*)` (`none`), `s_k`
  (`some (inl k)`) and the bits `z_{k,c}` (`some (inr (k, c))`, `c = 0` the last bit after the
  point), with `n + 1` bits of precision (`n + 1 ≥ 1` fractional bits, i.e. the paper's `n ≥ 1`).
* `totalDegree_decPoly_le`: degree `≤ 2^{n+2}`, i.e. `2^{n'+1}` for the paper's `n' = n + 1`
  bits ("`d = deg f = 2^{n+1}`").
* `eval_decPoly`: it computes the squashed decryption `squashDec` of `z_k = Z_k/2^{n+1}`.

Combined with `lemma_5_1` (the squashed decryption is correct) this shows that the augmented
decryption circuit computes decryption with degree `2^{n'+1}`. Permittedness then follows from
Remark 3.3 once the circuit is bounded. The paper's "coefficient vector of 1-norm less than
`2Θ`" is false (`QuadraticKeyBootstrapNorm.paper_norm_bound_false`); the corrected bound and
the permittedness are in `QuadraticKeyBootstrapNorm` (`theorem_5_1`).
-/

namespace FheSchemes.DGHV.CMNT11

open MvPolynomial Finset FheSchemes.GradeSchool

variable {Θ : ℕ}

/-- The variables: `lsb(c*)`, the `s_k`, the bits `z_{k,c}`. -/
abbrev DecVar (Θ : ℕ) := Option (Fin Θ ⊕ Fin Θ × ℕ)

/-- `a_{k,c} = s_k·z_{k,c}`. -/
noncomputable def aPoly (k : Fin Θ) (c : ℕ) : MvPolynomial (DecVar Θ) (ZMod 2) :=
  X (some (.inl k)) * X (some (.inr (k, c)))

/-- **The augmented decryption polynomial** ([CMNT11, §5.2]) with `n + 1` fractional bits. -/
noncomputable def decPoly (n : ℕ) : MvPolynomial (DecVar Θ) (ZMod 2) :=
  X none + out aPoly (n + 1) + out aPoly n

lemma totalDegree_aPoly (k : Fin Θ) (c : ℕ) : (aPoly k c).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_X (R := ZMod 2) (some (Sum.inl k) : DecVar Θ)
  have h2 := totalDegree_X (R := ZMod 2) (some (Sum.inr (k, c)) : DecVar Θ)
  omega

/-- **Theorem 5.1, degree** ([CMNT11, §5.2]). -/
theorem totalDegree_decPoly_le (n : ℕ) : (decPoly (Θ := Θ) n).totalDegree ≤ 2 ^ (n + 2) := by
  have h1 := totalDegree_out_le (aPoly (Θ := Θ)) (e := 2) totalDegree_aPoly (n + 1)
  have h0 := totalDegree_out_le (aPoly (Θ := Θ)) (e := 2) totalDegree_aPoly n
  have hX : (X none : MvPolynomial (DecVar Θ) (ZMod 2)).totalDegree ≤ 2 ^ (n + 2) := by
    rw [totalDegree_X]; exact Nat.one_le_two_pow
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hX ?_)) ?_)
  · calc _ ≤ 2 * 2 ^ (n + 1) := h1
      _ = 2 ^ (n + 2) := by ring
  · calc _ ≤ 2 * 2 ^ n := h0
      _ ≤ 2 ^ (n + 2) := by rw [pow_succ, pow_succ]; omega

/-! ### Evaluation -/

/-- Digits of `D = Σ_{c ≤ n} o_c·2^c`. -/
lemma digits_shift (o : ℕ → ZMod 2) (i : ℕ) : ∀ m, ∃ R,
    ∑ c ∈ range (i + 1 + m), (o c).val * 2 ^ c =
      ∑ c ∈ range i, (o c).val * 2 ^ c + 2 ^ i * (o i).val + 2 ^ (i + 1) * R
  | 0 => ⟨0, by rw [add_zero, sum_range_succ]; ring⟩
  | m + 1 => by
    obtain ⟨R, hR⟩ := digits_shift o i m
    refine ⟨R + (o (i + 1 + m)).val * 2 ^ m, ?_⟩
    rw [← add_assoc, sum_range_succ, hR, pow_add]; ring

lemma digits_lt (o : ℕ → ZMod 2) : ∀ k, ∑ c ∈ range k, (o c).val * 2 ^ c < 2 ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := digits_lt o k
    have hv : (o k).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt _)
    have h2 := Nat.mul_le_mul_right (2 ^ k) hv
    rw [one_mul] at h2
    rw [sum_range_succ, pow_succ]
    linarith

lemma digits_div (o : ℕ → ZMod 2) {i n : ℕ} (hi : i ≤ n) :
    (∑ c ∈ range (n + 1), (o c).val * 2 ^ c) / 2 ^ i % 2 = (o i).val := by
  obtain ⟨R, hR⟩ := digits_shift o i (n - i)
  rw [show i + 1 + (n - i) = n + 1 by omega] at hR
  have h2 : 0 < 2 ^ i := by positivity
  have hb : (o i).val < 2 := ZMod.val_lt _
  rw [hR, show ∑ c ∈ range i, (o c).val * 2 ^ c + 2 ^ i * (o i).val + 2 ^ (i + 1) * R =
      ∑ c ∈ range i, (o c).val * 2 ^ c + ((o i).val + 2 * R) * 2 ^ i by ring,
    Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt (digits_lt o i), zero_add]
  omega

/-- The valuation of the variables. -/
def val (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (c : ℤ) : DecVar Θ → ZMod 2
  | none => (c : ZMod 2)
  | some (.inl k) => if k ∈ S then 1 else 0
  | some (.inr (k, j)) => ((Z k / 2 ^ j % 2 : ℕ) : ZMod 2)

/-- **Theorem 5.1, value** ([CMNT11, §5.2]): `decPoly` computes `[c* − ⌊Σ_{i∈S} z_i⌉]_2` for
`z_i = Z_i/2^{n+1}`. -/
theorem eval_decPoly (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (n : ℕ) (c : ℤ) :
    MvPolynomial.eval (val S Z c) (decPoly n) =
      Squash.squashDec S (fun i => (Z i : ℚ) / 2 ^ (n + 1)) c := by
  set N := n + 1
  set a : Fin Θ → ℕ → ZMod 2 := fun k j => MvPolynomial.eval (val S Z c) (aPoly k j)
  set o : ℕ → ZMod 2 := fun j => out a j
  have hmap : ∀ j, MvPolynomial.eval (val S Z c) (out aPoly j) = o j := fun j =>
    map_out (MvPolynomial.eval (val S Z c)) aPoly j
  -- the bits added
  have ha : ∀ k j, (a k j).val = (if k ∈ S then 1 else 0) * (Z k / 2 ^ j % 2) := by
    intro k j
    simp only [a, aPoly, MvPolynomial.eval_mul, MvPolynomial.eval_X, val]
    split_ifs
    · rw [one_mul, one_mul, ZMod.val_natCast, Nat.mod_mod]
    · simp
  set T := ∑ i ∈ S, Z i
  -- `Σ_{c ≤ N} 2^c o_c ≡ T (mod 2^{N+1})`
  have hcong := out_val a N
  have hrhs : (∑ k, ∑ j ∈ range (N + 1), 2 ^ j * ((a k j).val : ℤ)) =
      ∑ k ∈ S, ((Z k % 2 ^ (N + 1) : ℕ) : ℤ) := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
    rw [sum_eq_zero (s := filter (fun k => k ∉ S) univ) (fun k hk => by
      rw [mem_filter] at hk
      exact sum_eq_zero fun j _ => by rw [ha]; simp [hk.2]), add_zero,
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun k hk => ?_
    rw [← GradeSchool.sum_digits]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [ha]; simp only [hk, ↓reduceIte, one_mul]; push_cast; ring
  rw [hrhs] at hcong
  set D := ∑ j ∈ range (N + 1), (o j).val * 2 ^ j
  have hD : (D : ℤ) = ∑ j ∈ range (N + 1), 2 ^ j * ((o j).val : ℤ) := by
    simp only [D]; push_cast; exact sum_congr rfl fun j _ => by ring
  have hDT : D = T % 2 ^ (N + 1) := by
    have h1 : (D : ℤ) ≡ T [ZMOD 2 ^ (N + 1)] := by
      rw [hD]
      refine hcong.trans ?_
      simp only [T]; push_cast
      exact (Int.ModEq.sum fun k _ => Int.emod_emod_of_dvd _ (dvd_refl _))
    have h2 : D < 2 ^ (N + 1) := by
      simpa [D] using digits_lt o (N + 1)
    have h3 := (Int.natCast_modEq_iff (n := 2 ^ (N + 1))).1 (by exact_mod_cast h1)
    rw [Nat.ModEq, Nat.mod_eq_of_lt h2] at h3
    exact h3
  -- the two top bits
  have hb1 : T / 2 ^ N % 2 = (o N).val := by
    rw [← digits_div o (le_refl N)]
    change _ = D / 2 ^ N % 2
    rw [hDT, pow_succ 2 N, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hb0 : T / 2 ^ n % 2 = (o n).val := by
    rw [← digits_div o (show n ≤ N by omega)]
    change _ = D / 2 ^ n % 2
    rw [hDT, show N + 1 = n + 2 by omega, pow_add, Nat.mod_mul_right_div_self,
      show (2 : ℕ) ^ 2 = 2 * 2 by norm_num, Nat.mod_mul_right_mod]
  -- the rounding
  have hround : round (∑ i ∈ S, (Z i : ℚ) / 2 ^ N) = ((T + 2 ^ n) / 2 ^ N : ℕ) := by
    rw [round_eq, ← Finset.sum_div]
    have : (∑ i ∈ S, (Z i : ℚ)) / 2 ^ N + 1 / 2 = (((T + 2 ^ n : ℕ) : ℚ)) / ((2 ^ N : ℕ) : ℚ) := by
      push_cast
      simp only [T, N]; push_cast
      field_simp; ring
    rw [this, Int.floor_div_natCast, Int.floor_natCast]
    push_cast; rfl
  have hpar := RippleCarry.round_parity T n
  have key : (((T + 2 ^ n) / 2 ^ N : ℕ) : ZMod 2) = o N + o n := by
    rw [← ZMod.natCast_zmod_val (o N), ← ZMod.natCast_zmod_val (o n), ← hb1, ← hb0,
      ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hpar]
    exact Nat.add_mod _ _ _
  rw [decPoly, MvPolynomial.eval_add, MvPolynomial.eval_add, MvPolynomial.eval_X, hmap, hmap, Squash.squashDec, hround, Int.cast_sub,
    Int.cast_natCast, key]
  have hneg : ∀ y : ZMod 2, -y = y := by decide
  simp only [val]
  rw [sub_eq_add_neg, neg_add, hneg, hneg]
  ring

lemma expand_eq_natCast_div' (n κ : ℕ) (u : Fin Θ → ℤ) (c : ℤ) (i : Fin Θ) :
    Squash.expand n κ u c i =
      ((round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ n)).toNat : ℚ) / 2 ^ n := by
  have h0 : 0 ≤ Squash.frac2 ((c : ℚ) * Squash.hint κ u i) := by
    rw [Squash.frac2]
    have := Int.floor_le ((c : ℚ) * Squash.hint κ u i / 2)
    linarith
  have hr : 0 ≤ round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ n) := by
    rw [round_eq]; exact Int.floor_nonneg.2 (by positivity)
  rw [Squash.expand, Squash.roundBits]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hr).symm

/-- **Theorem 5.1** ([CMNT11, §5.2]) on the expanded ciphertext: the augmented decryption
polynomial (degree `≤ 2^{n+2}`, `totalDegree_decPoly_le`) evaluated at the bits of
`c*`, `s` and `z = Expand(c*)` (`n + 1` bits of precision) is the squashed decryption, which
`lemma_5_1` shows to be correct. -/
theorem eval_decPoly_expand (S : Finset (Fin Θ)) (n κ : ℕ) (u : Fin Θ → ℤ) (c : ℤ) :
    MvPolynomial.eval (val S (fun i =>
        (round (Squash.frac2 ((c : ℚ) * Squash.hint κ u i) * 2 ^ (n + 1))).toNat) c) (decPoly n) =
      Squash.squashDec S (Squash.expand (n + 1) κ u c) c := by
  rw [eval_decPoly]
  congr 1
  funext i
  rw [expand_eq_natCast_div']

end FheSchemes.DGHV.CMNT11
