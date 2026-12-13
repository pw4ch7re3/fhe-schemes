/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LinearZeros

/-!
# The Cafure–Matera bound ([CNT12, Lemma 2], stated)

**Lemma 2** ([CNT12, §4.1], citing Cafure & Matera [6]): "Let `q` be a prime and `V` be a
hypersurface in `𝔸^N(𝔽_q)` defined as the locus of zeros of a polynomial
`P ∈ 𝔽_q[x_1, …, x_N]` of total degree `d`. Then the number of `𝔽_q`-points of `V` is bounded
as `#V(𝔽_q) ≤ d·q^{N−1}`. Moreover, if `P` is absolutely irreducible, then
`#V(𝔽_q) ≤ q^{N−1} + (d−1)(d−2)q^{N−3/2} + 5d^{13/3}q^{N−2}`."

* The first part is the Schwartz–Zippel bound, proved in `LinearZeros.card_eval_eq_zero_le`
  (`lemma_2_part1`).
* The second part (an explicit Lang–Weil bound; [Cafure–Matera 2006, Theorem 5.2] proves the
  two-sided version over every finite field) rests on the Riemann hypothesis for curves over
  finite fields and an effective Bertini theorem, neither of which is in Mathlib. It is stated
  here as the proposition `CafureMatera`, exactly in the paper's form, so that it can be
  proved separately and plugged in; `MultilinearHashCM.theorem_2_of_cafureMatera` uses it as a
  hypothesis. CNT12 Theorem 2 itself is proved without it in `MultilinearHash.theorem_2`.
-/

namespace FheSchemes

open Finset MvPolynomial

/-- **[CNT12, Lemma 2, second part]** (Cafure–Matera, stated as a proposition): for a prime
`q` and an absolutely irreducible `P ∈ 𝔽_q[x_1, …, x_N]` of total degree `D`,
`#V(𝔽_q) ≤ q^{N−1} + (D−1)(D−2)q^{N−3/2} + 5D^{13/3}q^{N−2}`. -/
def CafureMatera : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (N : ℕ) (P : MvPolynomial (Fin N) (ZMod q)),
    Irreducible (P.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))) →
      (#{x : Fin N → ZMod q | eval x P = 0} : ℝ) ≤
        (q : ℝ) ^ ((N : ℝ) - 1) +
          ((P.totalDegree : ℝ) - 1) * ((P.totalDegree : ℝ) - 2) * (q : ℝ) ^ ((N : ℝ) - 3 / 2) +
          5 * (P.totalDegree : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((N : ℝ) - 2)

/-- **[CNT12, Lemma 2, first part]**: `#V(𝔽_q) ≤ d·q^{N−1}` for `P ≠ 0` of total degree `d`. -/
theorem lemma_2_part1 (q : ℕ) [Fact q.Prime] (N : ℕ) {P : MvPolynomial (Fin N) (ZMod q)}
    (hP : P ≠ 0) :
    (#{x : Fin N → ZMod q | eval x P = 0} : ℝ) ≤ P.totalDegree * (q : ℝ) ^ ((N : ℝ) - 1) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have h := LinearZeros.card_eval_eq_zero_le hP
  rw [ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_natCast, mul_div_assoc', le_div_iff₀ hq]
  linarith

end FheSchemes
