import FheSchemes.Common.Torus

/-!
# Gadget decomposition: base-`B` digits, exact and approximate

Scheme-independent arithmetic behind the gadget decompositions used by GSW-like schemes.

## Exact integer digits
For a base `B > 0` and an offset `o` (`o = 0`: digits in `[0, B)`; `o = ⌊B/2⌋`: balanced
digits in `[-⌊B/2⌋, B - ⌊B/2⌋)`), the greedy algorithm
`A ↦ (r, q)` with `A + o = q B + (r + o)`, `0 ≤ r + o < B`, produces digits `d_i` with
`A = ∑_{i<m} d_i B^i + B^m q_m` (`recompose`). This is the decomposition behind `BitDecomp` /
`Powersof2` of BGV12 (§3.2, generalised to base `B`) via `sum_digit_mul_powers`, and behind
[CGGI20, Algorithm 1 line 2] and [CGGI20, Algorithm 2 line 4].

## Approximate torus digits
[CGGI20, Algorithm 1, Lemma 3.7] on one torus coefficient: round `x ∈ T` to the closest
multiple `ā` of `1/B^ℓ`, then write `ā = ∑_{p=1}^{ℓ} ā_p / B^p` with integer digits.
`torusDecomp_spec` : `‖∑_p ā_p · (1/B^p) - x‖ ≤ 1/(2 B^ℓ)`.
-/

namespace FheSchemes

namespace Gadget

/-! ### Exact integer digits -/

/-- **Algorithm.** Quotient step of the greedy base-`B` decomposition with offset `o`. -/
def qStep (B o A : ℤ) : ℤ := (A + o) / B

/-- **Algorithm.** Remainder (digit) step of the greedy base-`B` decomposition with offset `o`. -/
def rStep (B o A : ℤ) : ℤ := (A + o) % B - o

theorem rStep_add_qStep (B o A : ℤ) : rStep B o A + B * qStep B o A = A := by
  have := Int.emod_add_mul_ediv (A + o) B
  unfold rStep qStep; linarith

/-- **Algorithm.** The `i`-th digit (weight `B^i`) of `A` in base `B` with offset `o`. -/
def digit (B o A : ℤ) (i : ℕ) : ℤ := rStep B o ((qStep B o)^[i] A)

/-- **Theorem.** `A = ∑_{i<m} d_i B^i + B^m q_m`. -/
theorem recompose (B o A : ℤ) (m : ℕ) :
    A = (∑ i ∈ Finset.range m, digit B o A i * B ^ i) + B ^ m * (qStep B o)^[m] A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have h := rStep_add_qStep B o ((qStep B o)^[m] A)
    have hd : digit B o A m = rStep B o ((qStep B o)^[m] A) := rfl
    rw [hd]
    linear_combination ih - B ^ m * h

theorem digit_ge (B o A : ℤ) (hB : 0 < B) (i : ℕ) : -o ≤ digit B o A i := by
  unfold digit rStep; have := Int.emod_nonneg ((qStep B o)^[i] A + o) hB.ne'; omega

theorem digit_lt (B o A : ℤ) (hB : 0 < B) (i : ℕ) : digit B o A i < B - o := by
  unfold digit rStep; have := Int.emod_lt_of_pos ((qStep B o)^[i] A + o) hB; omega

/-- **Theorem.** Balanced digits (`o = ⌊B/2⌋`) satisfy `|d| ≤ B/2` ([CGGI20, Algorithm 1 line 2]:
digits in `[[-B_g/2, B_g/2[[`). -/
theorem two_mul_abs_digit_le (B A : ℤ) (hB : 0 < B) (i : ℕ) :
    2 * |digit B (B / 2) A i| ≤ B := by
  have h1 := digit_ge B (B / 2) A hB i
  have h2 := digit_lt B (B / 2) A hB i
  rcases abs_cases (digit B (B / 2) A i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

/-- **Theorem.** Unsigned digits (`o = 0`) lie in `[0, B)`. -/
theorem digit_zero_mem (B A : ℤ) (hB : 0 < B) (i : ℕ) :
    0 ≤ digit B 0 A i ∧ digit B 0 A i < B := by
  have h1 := digit_ge B 0 A hB i
  have h2 := digit_lt B 0 A hB i
  constructor <;> omega

/-- **Theorem.** With `o = 0` the `m`-th quotient is `A / B^m`. -/
theorem qStep_zero_iterate (B A : ℤ) (hB : 0 < B) (m : ℕ) :
    (qStep B 0)^[m] A = A / B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, qStep, add_zero, pow_succ,
      Int.ediv_ediv_of_nonneg (pow_nonneg hB.le _)]

/-- **Theorem.** Exact unsigned base-`B` decomposition of `0 ≤ A < B^m`. -/
theorem recompose_exact (B A : ℤ) (hB : 0 < B) (m : ℕ) (h0 : 0 ≤ A) (h1 : A < B ^ m) :
    A = ∑ i ∈ Finset.range m, digit B 0 A i * B ^ i := by
  have := recompose B 0 A m
  rwa [qStep_zero_iterate B A hB, Int.ediv_eq_zero_of_lt h0 h1, mul_zero, add_zero] at this

/-- **Definition.** The gadget vector `(B^0 s, …, B^{m-1} s)` ("`Powersof2`" in BGV12 §3.2 for `B = 2`). -/
def powers {R : Type*} [CommRing R] (B : ℤ) (m : ℕ) (s : R) : Fin m → R :=
  fun i => (B : R) ^ (i : ℕ) * s

/-- **Theorem.** `⟨Decomp_B(c), Powers_B(s)⟩ = c · s` in any commutative ring, for digits `d` of `c`
(BGV12 §3.2 Lemma 2, generalised to base `B`). -/
theorem sum_digit_mul_powers {R : Type*} [CommRing R] (B c : ℤ) (m : ℕ) (d : Fin m → ℤ)
    (hd : ∑ i : Fin m, d i * B ^ (i : ℕ) = c) (s : R) :
    ∑ i : Fin m, (d i : R) * powers B m s i = (c : R) * s := by
  rw [← hd]; push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [powers]; ring

/-! ### Approximate decomposition on the torus -/

/-- **Definition.** The gadget value `1/B^{p+1} ∈ T` (row `p+1` of a block of the gadget matrix `H`,
[CGGI20, Lemma 3.7, equation (1)]; indices `p : Fin ℓ` stand for `1, …, ℓ`). -/
noncomputable def gadgetVal (B : ℕ) {ℓ : ℕ} (p : Fin ℓ) : Torus :=
  ((1 / (B : ℝ) ^ ((p : ℕ) + 1) : ℝ) : Torus)

/-- **Algorithm.** [CGGI20, Algorithm 1, lines 1–2] on a single torus element `x`: the integers
`ā_1, …, ā_ℓ` (here indexed by `p : Fin ℓ`, `p ↦ p+1`) with
`∑_p ā_p / B^p = ⌊B^ℓ x⌉ / B^ℓ`. The offset `o` selects the digit range `[-o, B - o)`. -/
noncomputable def torusDecomp (B : ℕ) (o : ℤ) (ℓ : ℕ) (x : Torus) : Fin ℓ → ℤ :=
  fun p => digit B o (Torus.roundScale (B ^ ℓ) x) (ℓ - 1 - p)

theorem sum_torusDecomp_eq (B : ℕ) (hB : 0 < B) (o : ℤ) (ℓ : ℕ) (x : Torus) :
    ∑ p : Fin ℓ, torusDecomp B o ℓ x p • gadgetVal B p =
      (((Torus.roundScale (B ^ ℓ) x : ℝ) / (B : ℝ) ^ ℓ : ℝ) : Torus) := by
  set A := Torus.roundScale (B ^ ℓ) x
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  -- turn the sum into a single real number
  have hsum : ∑ p : Fin ℓ, torusDecomp B o ℓ x p • gadgetVal B p =
      ((∑ i ∈ Finset.range ℓ, (digit B o A i : ℝ) * (B : ℝ) ^ i / (B : ℝ) ^ ℓ : ℝ) : Torus) := by
    simp only [torusDecomp, gadgetVal, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    rw [← Torus.coe_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun p => ((digit B o A (ℓ - 1 - p) : ℤ) : ℝ) *
      (1 / (B : ℝ) ^ (p + 1))) ℓ]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : ℓ - 1 - (ℓ - 1 - i) = i := by omega
    have h2 : ℓ - 1 - i + 1 = ℓ - i := by omega
    rw [h1, h2]
    have hp : (B : ℝ) ^ ℓ = (B : ℝ) ^ (ℓ - i) * (B : ℝ) ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; field_simp
  rw [hsum, ← Finset.sum_div]
  have hrec := recompose B o A ℓ
  have hreal : (∑ i ∈ Finset.range ℓ, (digit B o A i : ℝ) * (B : ℝ) ^ i) =
      (A : ℝ) - (B : ℝ) ^ ℓ * ((qStep B o)^[ℓ] A : ℤ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hrec
    push_cast at this; linarith
  rw [hreal, sub_div, mul_div_cancel_left₀ _ (by positivity), AddCircle.coe_sub,
    Torus.coe_intCast, sub_zero]

/-- **Theorem.** [CGGI20, Lemma 3.7] (precision part) for one torus coefficient:
`‖∑_p ā_p · (1/B^p) - x‖ ≤ 1/(2B^ℓ)`. -/
theorem torusDecomp_spec (B : ℕ) (hB : 0 < B) (o : ℤ) (ℓ : ℕ) (x : Torus) :
    ‖∑ p : Fin ℓ, torusDecomp B o ℓ x p • gadgetVal B p - x‖ ≤ 1 / (2 * (B : ℝ) ^ ℓ) := by
  rw [sum_torusDecomp_eq B hB]
  have := Torus.norm_roundScale_sub_le (M := B ^ ℓ) (pow_pos hB ℓ) x
  simpa using this

/-- **Theorem.** [CGGI20, Lemma 3.7] (quality part): balanced digits are bounded by `B/2`. -/
theorem abs_torusDecomp_le (B : ℕ) (hB : 0 < B) (ℓ : ℕ) (x : Torus) (p : Fin ℓ) :
    |(torusDecomp B ((B : ℤ) / 2) ℓ x p : ℝ)| ≤ (B : ℝ) / 2 := by
  have := two_mul_abs_digit_le B (Torus.roundScale (B ^ ℓ) x) (by exact_mod_cast hB) (ℓ - 1 - p)
  have h : (2 : ℝ) * |(torusDecomp B ((B : ℤ) / 2) ℓ x p : ℝ)| ≤ B := by
    rw [← Int.cast_abs]; exact_mod_cast this
  linarith

/-- **Theorem.** Unsigned digits are in `[0, B)` ([CGGI20, Algorithm 2 line 4] for `B = 2`: binary). -/
theorem torusDecomp_zero_mem (B : ℕ) (hB : 0 < B) (ℓ : ℕ) (x : Torus) (p : Fin ℓ) :
    0 ≤ torusDecomp B 0 ℓ x p ∧ torusDecomp B 0 ℓ x p < B :=
  digit_zero_mem B _ (by exact_mod_cast hB) _

end Gadget

end FheSchemes
