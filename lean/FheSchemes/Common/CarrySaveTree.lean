/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CarrySave

/-!
# The three-for-two reduction tree ([DGHV10, §6.2, proof of Theorem 6.2])

[DGHV10, §6.2]: "By applying this trick at most `⌈log_{3/2} k⌉ + 2` times, one obtains two
numbers `s₁` and `s₂` such that `s₁ + s₂ = Σ_{i=1}^k r_i`. Hence the total depth that it takes
to reduce `k` numbers to two numbers is `d' ≤ 2^{⌈log_{3/2} k⌉+2}`. … if we are only interested
in `⌊s₁ + s₂⌉ mod 2` and have the promise that `s₁ + s₂` is within `1/4` of an integer, this
value can be computed by a multivariate polynomial of degree 4."

**Algorithm.** One level (`csLevel`) replaces each consecutive triple of numbers by its
carry-save pair (`csSum`, `csCarry`) and passes the remaining `≤ 2` numbers through, so `k`
numbers become `lvStep k = 2⌊k/3⌋ + (k mod 3)`. The tree (`csTree`) applies `lv k` levels,
where `lv` counts levels until at most two numbers remain. The final rounding (`rndBit`) reads
only the bits `n, n−1, n−2` of the two numbers (`n` fractional bits).

* `lv_le_of`: `2^m (k − 2) < 3^m → lv k ≤ m`; hence `lv_le_ceil_log`: `lv k ≤ ⌈log_{3/2} k⌉`
  (the paper's bound without the `+2`), and `two_pow_lv_le`: `2^{lv k} ≤ 2·k^{log 2/log(3/2)}`.
* `sum_val_csTree`: the values add up to the same total (`csTree` has `≤ 2` numbers).
* `totalDegree_csTree_le`: each level at most doubles the degree, so the output bits have
  degree `≤ 2^{lv k}·d`.
* `rndBit_correct`: under the promise that `s₁ + s₂` is within `1/4` of an integer (it
  suffices that the fractional part is not in `[1/2, 3/4)`), `⌊(s₁ + s₂)/2^n⌉ mod 2` is the
  polynomial `rndBit` in six bits, with eight monomials of degree `≤ 3` (the paper: nine,
  degree 4).
* `csRound_correct`, `totalDegree_csRound_le`, `map_csRound`: the whole circuit
  `⌊Σ r_i / 2^n⌉ mod 2` as a polynomial of degree `≤ 3·2^{lv k}·d`, commuting with evaluation.
-/

namespace FheSchemes.CarrySave

open Finset

/-! ### Binary values -/

lemma val_succ (L : ℕ) (a : ℕ → ZMod 2) : val (L + 1) a = val L a + (a L).val * 2 ^ L := by
  simp [val, sum_range_succ]

lemma val_lt (L : ℕ) (a : ℕ → ZMod 2) : val L a < 2 ^ L := by
  induction L with
  | zero => simp [val]
  | succ L ih =>
    rw [val_succ, pow_succ]
    have : (a L).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt (a L))
    nlinarith

lemma val_succ_of_eq_zero {L : ℕ} {a : ℕ → ZMod 2} (h : a L = 0) : val (L + 1) a = val L a := by
  simp [val_succ, h]

lemma val_mono_of_vanish {L : ℕ} {a : ℕ → ZMod 2} (h : ∀ i, L ≤ i → a i = 0) (j : ℕ) :
    val (L + j) a = val L a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, val_succ_of_eq_zero (h _ (by omega)), ih]

/-- Bit `m` of the value is `a m`. -/
lemma val_div_pow_mod_two (L : ℕ) (a : ℕ → ZMod 2) {m : ℕ} (hm : m < L) :
    val L a / 2 ^ m % 2 = (a m).val := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [val_succ]
    have hb : (a L).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt (a L))
    have hV := val_lt L a
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
      have e : (a (m + j + 1)).val * 2 ^ (m + j + 1) = 2 ^ m * (2 * ((a (m + j + 1)).val * 2 ^ j)) :=
        by rw [show m + j + 1 = m + (j + 1) by ring, pow_add, pow_succ]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, ih hm]
    · subst hm
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hV]
      omega

/-! ### One level and the tree -/

variable {R : Type*} [CommRing R]

/-- **Algorithm** (one level of three-for-two adders, [DGHV10, §6.2]). -/
def csLevel : List (ℕ → R) → List (ℕ → R)
  | a :: b :: c :: rest => csSum a b c :: csCarry a b c :: csLevel rest
  | xs => xs

/-- The number of numbers after one level. -/
def lvStep (k : ℕ) : ℕ := 2 * (k / 3) + k % 3

lemma length_csLevel : ∀ xs : List (ℕ → R), (csLevel xs).length = lvStep xs.length
  | a :: b :: c :: rest => by
    simp only [csLevel, List.length_cons, length_csLevel rest, lvStep]; omega
  | [] => by simp [csLevel, lvStep]
  | [_] => by simp [csLevel, lvStep]
  | [_, _] => by simp [csLevel, lvStep]

/-- The number of levels until at most two numbers remain. -/
def lv (k : ℕ) : ℕ := if 2 < k then lv (lvStep k) + 1 else 0
termination_by k
decreasing_by simp only [lvStep]; omega

lemma lv_of_le {k : ℕ} (hk : k ≤ 2) : lv k = 0 := by rw [lv]; simp [show ¬ 2 < k by omega]

lemma lv_of_lt {k : ℕ} (hk : 2 < k) : lv k = lv (lvStep k) + 1 := by rw [lv]; simp [hk]

/-- **Algorithm** (the reduction tree): `lv k` levels. -/
def csTree (xs : List (ℕ → R)) : List (ℕ → R) := csLevel^[lv xs.length] xs

lemma length_csLevel_iterate (xs : List (ℕ → R)) (m : ℕ) :
    (csLevel^[m] xs).length = lvStep^[m] xs.length := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, length_csLevel]

lemma lvStep_iterate_lv_le (k : ℕ) : lvStep^[lv k] k ≤ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : 2 < k
    · rw [lv_of_lt hk, Function.iterate_succ_apply]
      exact ih _ (by simp only [lvStep]; omega)
    · rw [lv_of_le (by omega)]; simp; omega

lemma length_csTree_le (xs : List (ℕ → R)) : (csTree xs).length ≤ 2 := by
  rw [csTree, length_csLevel_iterate]; exact lvStep_iterate_lv_le _

/-! ### The number of levels -/

/-- `lv k ≤ m` once `2^m (k − 2) < 3^m`. -/
theorem lv_le_of {m k : ℕ} (h : 2 ^ m * (k - 2) < 3 ^ m) : lv k ≤ m := by
  induction m generalizing k with
  | zero => rw [lv_of_le (by simp at h; omega)]
  | succ m ih =>
    by_cases hk : 2 < k
    · rw [lv_of_lt hk]
      have hs : 3 * (lvStep k - 2) ≤ 2 * (k - 2) := by simp only [lvStep]; omega
      have : 2 ^ m * (lvStep k - 2) < 3 ^ m := by
        have h1 : 3 * (2 ^ m * (lvStep k - 2)) ≤ 2 ^ m * (2 * (k - 2)) := by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hs
        rw [pow_succ, pow_succ] at h
        have h2 : 2 ^ m * (2 * (k - 2)) = 2 ^ m * 2 * (k - 2) := by ring
        omega
      have := ih this; omega
    · rw [lv_of_le (by omega)]; omega

/-- **[DGHV10, §6.2]**: at most `⌈log_{3/2} k⌉` levels (the paper allows `+ 2`). -/
theorem lv_le_ceil_log {k : ℕ} (hk : 1 ≤ k) :
    lv k ≤ ⌈Real.log k / Real.log (3 / 2)⌉₊ := by
  apply lv_le_of
  set m := ⌈Real.log k / Real.log (3 / 2)⌉₊
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Real.log k ≤ m * Real.log (3 / 2) :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h2 : (k : ℝ) ≤ (3 / 2) ^ m := by
    rw [← Real.exp_log hkpos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (2 : ℝ) ^ m * k ≤ 3 ^ m := by
    have : (3 / 2 : ℝ) ^ m = 3 ^ m / 2 ^ m := div_pow _ _ _
    rw [this, le_div_iff₀ (by positivity)] at h2; linarith
  have h4 : ((2 ^ m * (k - 2) : ℕ) : ℝ) < ((3 ^ m : ℕ) : ℝ) := by
    push_cast
    have : ((k - 2 : ℕ) : ℝ) < k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · rw [Nat.sub_eq_zero_of_le h.le]; simpa using hkpos
      · rw [Nat.cast_sub h]; push_cast; linarith
    calc (2 : ℝ) ^ m * ((k - 2 : ℕ) : ℝ) < 2 ^ m * k := by gcongr
      _ ≤ 3 ^ m := h3
  exact_mod_cast h4

/-- **[DGHV10, §6.2]**: the degree factor `2^{lv k}` is at most `2·k^{1/log₂(3/2)}`
(`< 2·k^{1.71}`). -/
theorem two_pow_lv_le {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ lv k ≤ 2 * (k : ℝ) ^ (Real.log 2 / Real.log (3 / 2)) := by
  set x := Real.log k / Real.log (3 / 2)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg (by exact_mod_cast hk))
    (Real.log_nonneg (by norm_num))
  have h1 : (lv k : ℝ) ≤ x + 1 := by
    have := lv_le_ceil_log hk
    have h := Nat.ceil_lt_add_one hx
    have : (lv k : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast this
    linarith
  calc (2 : ℝ) ^ lv k = (2 : ℝ) ^ (lv k : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 * (k : ℝ) ^ (Real.log 2 / Real.log (3 / 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm,
        Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hkpos]
      congr 2; simp only [x]; ring

/-! ### The values add up -/

/-- Vanishing from bit `L` on. -/
def Vanish (L : ℕ) (a : ℕ → ZMod 2) : Prop := ∀ i, L ≤ i → a i = 0

lemma vanish_csSum {L : ℕ} {a b c : ℕ → ZMod 2} (ha : Vanish L a) (hb : Vanish L b)
    (hc : Vanish L c) : Vanish (L + 1) (csSum a b c) := fun i hi => by
  simp [csSum, ha i (by omega), hb i (by omega), hc i (by omega)]

lemma vanish_csCarry {L : ℕ} {a b c : ℕ → ZMod 2} (ha : Vanish L a) (hb : Vanish L b)
    (hc : Vanish L c) : Vanish (L + 1) (csCarry a b c) := fun i hi => by
  cases i with
  | zero => rfl
  | succ i => simp [csCarry, ha i (by omega), hb i (by omega), hc i (by omega)]

lemma vanish_succ {L : ℕ} {a : ℕ → ZMod 2} (ha : Vanish L a) : Vanish (L + 1) a :=
  fun i hi => ha i (by omega)

/-- One level keeps the total and adds one bit. -/
theorem csLevel_spec (L : ℕ) : ∀ xs : List (ℕ → ZMod 2), (∀ a ∈ xs, Vanish L a) →
    (∀ a ∈ csLevel xs, Vanish (L + 1) a) ∧
      ((csLevel xs).map (val (L + 1))).sum = (xs.map (val L)).sum
  | a :: b :: c :: rest, h => by
    have ha := h a (by simp); have hb := h b (by simp); have hc := h c (by simp)
    obtain ⟨hv, hs⟩ := csLevel_spec L rest fun x hx => h x (by simp [hx])
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [csLevel, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact vanish_csSum ha hb hc
      · exact vanish_csCarry ha hb hc
      · exact hv x hx
    · simp only [csLevel, List.map_cons, List.sum_cons, hs]
      have e := val_add_val_add_val L a b c
      rw [val_succ_of_eq_zero (show csSum a b c L = 0 by
        simp [csSum, ha L le_rfl, hb L le_rfl, hc L le_rfl])]
      omega
  | [], _ => by simp [csLevel]
  | [a], h => by
    simp only [csLevel, List.mem_singleton, forall_eq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h ⊢
    exact ⟨vanish_succ h, by rw [val_succ_of_eq_zero (h L le_rfl)]⟩
  | [a, b], h => by
    have ha := h a (by simp); have hb := h b (by simp)
    simp only [csLevel, List.mem_cons, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨?_, by rw [val_succ_of_eq_zero (ha L le_rfl), val_succ_of_eq_zero (hb L le_rfl)]⟩
    rintro x (rfl | rfl)
    · exact vanish_succ ha
    · exact vanish_succ hb

theorem csLevel_iterate_spec (L : ℕ) (m : ℕ) (xs : List (ℕ → ZMod 2))
    (h : ∀ a ∈ xs, Vanish L a) :
    (∀ a ∈ csLevel^[m] xs, Vanish (L + m) a) ∧
      ((csLevel^[m] xs).map (val (L + m))).sum = (xs.map (val L)).sum := by
  induction m generalizing L xs with
  | zero => exact ⟨h, rfl⟩
  | succ m ih =>
    obtain ⟨h1, s1⟩ := csLevel_spec L xs h
    obtain ⟨h2, s2⟩ := ih (L + 1) _ h1
    rw [Function.iterate_succ_apply, show L + (m + 1) = L + 1 + m by ring]
    exact ⟨h2, s2.trans s1⟩

/-- The two output numbers, padded with zero. -/
def out0 (xs : List (ℕ → R)) : ℕ → R := (csTree xs).getD 0 0
/-- See `out0`. -/
def out1 (xs : List (ℕ → R)) : ℕ → R := (csTree xs).getD 1 0

/-- **[DGHV10, §6.2]**: `s₁ + s₂ = Σ r_i`. -/
theorem sum_val_csTree (L : ℕ) (xs : List (ℕ → ZMod 2)) (h : ∀ a ∈ xs, Vanish L a) :
    val (L + lv xs.length) (out0 xs) + val (L + lv xs.length) (out1 xs) =
      (xs.map (val L)).sum ∧
      Vanish (L + lv xs.length) (out0 xs) ∧ Vanish (L + lv xs.length) (out1 xs) := by
  obtain ⟨hv, hs⟩ := csLevel_iterate_spec L (lv xs.length) xs h
  have hl := length_csTree_le xs
  unfold out0 out1
  rw [csTree] at hl ⊢
  set ys := csLevel^[lv xs.length] xs
  have hz : Vanish (L + lv xs.length) (0 : ℕ → ZMod 2) := fun _ _ => rfl
  have v0 : val (L + lv xs.length) (0 : ℕ → ZMod 2) = 0 := by simp [val]
  match ys, hl, hv, hs with
  | [], _, _, hs =>
    simp only [List.map_nil, List.sum_nil] at hs
    simp only [List.getD_nil, v0]; exact ⟨by omega, hz, hz⟩
  | [a], _, hv, hs =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, v0]
    simp at hs hv
    exact ⟨by omega, hv, hz⟩
  | [a, b], _, hv, hs =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp at hs hv
    exact ⟨by omega, hv.1, hv.2⟩

/-! ### Degrees and evaluation -/

theorem csLevel_degree {σ : Type*} {d : ℕ} : ∀ xs : List (ℕ → MvPolynomial σ R),
    (∀ a ∈ xs, ∀ i, (a i).totalDegree ≤ d) →
      ∀ a ∈ csLevel xs, ∀ i, (a i).totalDegree ≤ 2 * d
  | a :: b :: c :: rest, h => by
    have ha := h a (by simp); have hb := h b (by simp); have hc := h c (by simp)
    have hr := csLevel_degree rest fun x hx => h x (by simp [hx])
    intro x hx i
    simp only [csLevel, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact (totalDegree_csSum_le ha hb hc i).trans (by omega)
    · exact totalDegree_csCarry_le ha hb hc i
    · exact hr x hx i
  | [], _ => by simp [csLevel]
  | [a], h => fun x hx i => by
    simp only [csLevel] at hx
    exact (h x hx i).trans (by omega)
  | [a, b], h => fun x hx i => by
    simp only [csLevel] at hx
    exact (h x hx i).trans (by omega)

/-- **[DGHV10, §6.2]**: after the tree the bits have degree `≤ 2^{lv k}·d`. -/
theorem totalDegree_csTree_le {σ : Type*} {d : ℕ} (xs : List (ℕ → MvPolynomial σ R))
    (h : ∀ a ∈ xs, ∀ i, (a i).totalDegree ≤ d) :
    ∀ a ∈ csTree xs, ∀ i, (a i).totalDegree ≤ 2 ^ lv xs.length * d := by
  rw [csTree]
  generalize lv xs.length = m
  induction m generalizing d xs with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply, show 2 ^ (m + 1) * d = 2 ^ m * (2 * d) by ring]
    exact ih _ (csLevel_degree xs h)

lemma totalDegree_out_le {σ : Type*} {d : ℕ} (xs : List (ℕ → MvPolynomial σ R))
    (h : ∀ a ∈ xs, ∀ i, (a i).totalDegree ≤ d) (j : ℕ) (i : ℕ) :
    (((csTree xs).getD j 0) i).totalDegree ≤ 2 ^ lv xs.length * d := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : (csTree xs)[j]? with
  | none => simp
  | some a => exact totalDegree_csTree_le xs h a (List.mem_of_getElem? hj) i

variable {S : Type*} [CommRing S]

lemma map_csLevel (φ : R →+* S) : ∀ xs : List (ℕ → R),
    csLevel (xs.map (φ ∘ ·)) = (csLevel xs).map (φ ∘ ·)
  | a :: b :: c :: rest => by
    simp only [List.map_cons, csLevel, map_csLevel φ rest, List.cons.injEq, and_true]
    refine ⟨funext fun i => by simp [csSum], funext fun i => ?_⟩
    cases i <;> simp [csCarry]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

lemma map_csTree (φ : R →+* S) (xs : List (ℕ → R)) :
    csTree (xs.map (φ ∘ ·)) = (csTree xs).map (φ ∘ ·) := by
  rw [csTree, csTree, List.length_map]
  generalize lv xs.length = m
  induction m generalizing xs with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_csLevel, ih]

lemma map_out (φ : R →+* S) (xs : List (ℕ → R)) (j : ℕ) :
    (csTree (xs.map (φ ∘ ·))).getD j 0 = φ ∘ (csTree xs).getD j 0 := by
  rw [map_csTree, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (csTree xs)[j]? with
  | none => funext i; simp
  | some a => rfl

/-! ### The final rounding -/

/-- **Algorithm** (the rounding polynomial, [DGHV10, §6.2]): from bits `n, n−1, n−2` of
`s₁, s₂`, `⌊(s₁ + s₂)/2^n⌉ mod 2 = x₀ + y₀ + x₁ + y₁ + x₁y₁ + x₂y₂(1 + x₁ + y₁)`
(`x_j`, `y_j` bit `n − j`): eight monomials of degree `≤ 3` (the paper: nine, degree 4). -/
def rndBit (n : ℕ) (x y : ℕ → R) : R :=
  x n + y n + x (n - 1) + y (n - 1) + x (n - 1) * y (n - 1) +
    x (n - 2) * y (n - 2) * (1 + x (n - 1) + y (n - 1))

lemma map_rndBit (φ : R →+* S) (n : ℕ) (x y : ℕ → R) :
    φ (rndBit n x y) = rndBit n (φ ∘ x) (φ ∘ y) := by
  simp [rndBit]

lemma bit_cases (b : ZMod 2) : b.val = 0 ∨ b.val = 1 := by
  have := ZMod.val_lt b; omega

lemma natCast_val_two (b : ZMod 2) : ((b.val : ℕ) : ZMod 2) = b := ZMod.natCast_zmod_val b

/-- The arithmetic behind `rndBit_correct`. -/
lemma rnd_arith (A B t : ℕ) (ht : t ≤ 1) (hp : (A + B + t) % 4 ≠ 2) :
    (A + B + t + 2) / 4 % 2 =
      (A / 4 % 2 + B / 4 % 2 + A / 2 % 2 + B / 2 % 2 + A / 2 % 2 * (B / 2 % 2) +
        A % 2 * (B % 2) * (1 + A / 2 % 2 + B / 2 % 2)) % 2 := by
  have c : ∀ m : ℕ, m % 2 = 0 ∨ m % 2 = 1 := fun m => Nat.mod_two_eq_zero_or_one m
  rcases c A with h1 | h1 <;> rcases c (A / 2) with h2 | h2 <;> rcases c B with h3 | h3 <;>
  rcases c (B / 2) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> omega

/-- **[DGHV10, §6.2]** (final step): if the fractional part of `(s₁ + s₂)/2^n` lies in
`[0, 1/2) ∪ [3/4, 1)` (in particular if `s₁ + s₂` is within `1/4` of an integer), then `⌊(s₁ + s₂)/2^n⌉ mod 2 = rndBit n s₁ s₂`. -/
theorem rndBit_correct {n L : ℕ} (hn : 2 ≤ n) (hL : n < L) (x y : ℕ → ZMod 2)
    (hprom : (val L x + val L y) / 2 ^ (n - 2) % 4 ≠ 2) :
    ((((val L x + val L y + 2 ^ (n - 1)) / 2 ^ n : ℕ)) : ZMod 2) = rndBit n x y := by
  set u := 2 ^ (n - 2) with hu
  have hu0 : 0 < u := by positivity
  have h2u : 2 ^ (n - 1) = u * 2 := by rw [hu, ← pow_succ]; congr 1; omega
  have h4u : 2 ^ n = u * 4 := by
    rw [hu, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  set A := val L x / u
  set B := val L y / u
  have hAB : (val L x + val L y) / u = A + B + (if u ≤ val L x % u + val L y % u then 1 else 0) :=
    Nat.add_div hu0
  set t := if u ≤ val L x % u + val L y % u then 1 else 0
  have ht : t ≤ 1 := by simp only [t]; split_ifs <;> omega
  have hN : (val L x + val L y + 2 ^ (n - 1)) / 2 ^ n = (A + B + t + 2) / 4 := by
    rw [h2u, h4u, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hu0, hAB]
  -- the bits of `A` and `B`
  have bit : ∀ (a : ℕ → ZMod 2) (j : ℕ), j ≤ 2 → val L a / u / 2 ^ j % 2 = (a (n - 2 + j)).val :=
    fun a j hj => by
      rw [Nat.div_div_eq_div_mul, hu, ← pow_add]; exact val_div_pow_mod_two L a (by omega)
  have b0 : ∀ (a : ℕ → ZMod 2), val L a / u % 2 = (a (n - 2)).val := fun a => by
    simpa using bit a 0 (by norm_num)
  have b1 : ∀ (a : ℕ → ZMod 2), val L a / u / 2 % 2 = (a (n - 1)).val := fun a => by
    have := bit a 1 (by norm_num); rwa [show n - 2 + 1 = n - 1 by omega, pow_one] at this
  have b2 : ∀ (a : ℕ → ZMod 2), val L a / u / 4 % 2 = (a n).val := fun a => by
    have := bit a 2 (by norm_num)
    rwa [show n - 2 + 2 = n by omega, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
  have ax2 : A % 2 = (x (n - 2)).val := b0 x
  have ax1 : A / 2 % 2 = (x (n - 1)).val := b1 x
  have ax0 : A / 4 % 2 = (x n).val := b2 x
  have ay2 : B % 2 = (y (n - 2)).val := b0 y
  have ay1 : B / 2 % 2 = (y (n - 1)).val := b1 y
  have ay0 : B / 4 % 2 = (y n).val := b2 y
  clear b0 b1 b2 bit
  rw [hAB] at hprom
  rw [hN]
  clear_value A B t
  have key : (A + B + t + 2) / 4 % 2 =
      ((x n).val + (y n).val + (x (n - 1)).val + (y (n - 1)).val +
        (x (n - 1)).val * (y (n - 1)).val +
        (x (n - 2)).val * (y (n - 2)).val * (1 + (x (n - 1)).val + (y (n - 1)).val)) % 2 := by
    rw [← ax0, ← ax1, ← ax2, ← ay0, ← ay1, ← ay2]
    exact rnd_arith A B t ht hprom
  rw [← ZMod.natCast_mod, key, ZMod.natCast_mod]
  simp only [rndBit, Nat.cast_add, Nat.cast_mul, Nat.cast_one, natCast_val_two]

/-! ### The whole circuit -/

/-- **Algorithm** (`⌊Σ r_i/2^n⌉ mod 2` by three-for-two adders, [DGHV10, §6.2]). -/
def csRound (n : ℕ) (xs : List (ℕ → R)) : R := rndBit n (out0 xs) (out1 xs)

lemma map_csRound (φ : R →+* S) (n : ℕ) (xs : List (ℕ → R)) :
    φ (csRound n xs) = csRound n (xs.map (φ ∘ ·)) := by
  rw [csRound, csRound, map_rndBit, out0, out1, out0, out1, map_out, map_out]

/-- **[DGHV10, §6.2]**: the three-for-two circuit computes `⌊Σ r_i / 2^n⌉ mod 2` when
`Σ r_i / 2^n` is within `1/4` of an integer (it suffices: fractional part not in
`[1/2, 3/4)`). -/
theorem csRound_correct {n L : ℕ} (hn : 2 ≤ n) (hL : n < L) (xs : List (ℕ → ZMod 2))
    (h : ∀ a ∈ xs, Vanish L a)
    (hprom : (xs.map (val L)).sum / 2 ^ (n - 2) % 4 ≠ 2) :
    ((((xs.map (val L)).sum + 2 ^ (n - 1)) / 2 ^ n : ℕ) : ZMod 2) = csRound n xs := by
  obtain ⟨hs, -, -⟩ := sum_val_csTree L xs h
  rw [← hs] at hprom ⊢
  exact rndBit_correct hn (by omega) _ _ hprom

/-- **[DGHV10, §6.2]**: the circuit has degree `≤ 3·2^{lv k}·d` in the input bits (the paper:
`≤ 4·2^{⌈log_{3/2} k⌉+2}`). -/
theorem totalDegree_csRound_le {σ : Type*} {d : ℕ} (n : ℕ) (xs : List (ℕ → MvPolynomial σ R))
    (h : ∀ a ∈ xs, ∀ i, (a i).totalDegree ≤ d) :
    (csRound n xs).totalDegree ≤ 3 * (2 ^ lv xs.length * d) := by
  set D := 2 ^ lv xs.length * d
  have h0 := totalDegree_out_le xs h 0
  have h1 := totalDegree_out_le xs h 1
  set x := (csTree xs).getD 0 0
  set y := (csTree xs).getD 1 0
  have add : ∀ {p q : MvPolynomial σ R} {e : ℕ}, p.totalDegree ≤ e → q.totalDegree ≤ e →
      (p + q).totalDegree ≤ e := fun hp hq =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  have mul : ∀ {p q : MvPolynomial σ R} {e f : ℕ}, p.totalDegree ≤ e → q.totalDegree ≤ f →
      (p * q).totalDegree ≤ e + f := fun hp hq =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp hq)
  have le3 : ∀ i, (x i).totalDegree ≤ 3 * D := fun i => (h0 i).trans (by omega)
  have le3' : ∀ i, (y i).totalDegree ≤ 3 * D := fun i => (h1 i).trans (by omega)
  have one : (1 : MvPolynomial σ R).totalDegree ≤ D := by simp
  unfold csRound out0 out1 rndBit
  refine add (add (add (add (add (le3 _) (le3' _)) (le3 _)) (le3' _))
    ((mul (h0 _) (h1 _)).trans (by omega))) ?_
  exact (mul (mul (h0 _) (h1 _)) (add (add one (h0 _)) (h1 _))).trans (by omega)

end FheSchemes.CarrySave
