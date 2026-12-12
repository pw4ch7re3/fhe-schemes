/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Approx.Interpolation
import FheSchemes.Common.Approx.CosDoubleAngle
import FheSchemes.Common.Approx.SineApprox

/-!
# EvalMod via cosine interpolation and double angle ([HK20, §4])

[HK20, §4] replace the Taylor/exponential evaluation of [CHKKS18] by:

1. shift and scale the input: `s = (t/q − 1/4)/2^r`, so that `cos(2π·2^r s) = sin(2πt/q)`
   ([HK20, §4]: "we approximate `cos(2πt)` instead of `sin(2πt/q)`", and §4.3 scaling);
2. evaluate an interpolation polynomial `p ≈ cos(2π·)` at `s` ([HK20, §4.1]);
3. apply the double-angle formula `r` times ([HK20, §4.3]) and multiply by `q/2π`.

Results:
* `evalModCos_cos`: on the exact cosine the algorithm returns `(q/2π) sin(2πt/q)`.
* `abs_evalModCos_sub_scaledSin_le`: if `|p(s) − cos 2πs| ≤ e` then the output is within
  `(q/2π)·cosErr r e` of `(q/2π) sin(2πt/q)`.
* `abs_evalModCos_sub_le`: for `t = qI + m` and `p` interpolating `cos(2π·)` at `n + 1` nodes in
  `[a, b] ∋ s`, the distance to `m` is at most the sine error of [CHKKS18, §3.1] plus
  `(q/2π)·cosErr r ((2π)^{n+1}/(n+1)!·|w(s)|)` ([HK20, Theorem 1, Eq. 3]).

The node placement of [HK20, §4.1] (Chebyshev nodes inside each `I_i`) only enters through
`|w(s)|`; bounding it as in [HK20] is left to a later module.
-/

namespace FheSchemes.CKKS.Bootstrapping

open Real Polynomial FheSchemes.Approx

/-- Step 1 ([HK20, §4, §4.3]): `s = (t/q − 1/4)/2^r`. -/
noncomputable def hkInput (q : ℝ) (r : ℕ) (t : ℝ) : ℝ := (t / q - 1 / 4) / 2 ^ r

/-- **Algorithm** ([HK20, §4.1–4.3]): `(q/2π)·cosIter r (p(s))`. -/
noncomputable def evalModCos (q : ℝ) (r : ℕ) (p : ℝ[X]) (t : ℝ) : ℝ :=
  q / (2 * π) * cosIter r (p.eval (hkInput q r t))

lemma two_pow_mul_hkInput {q : ℝ} (hq : q ≠ 0) (r : ℕ) (t : ℝ) :
    2 ^ r * (2 * π * hkInput q r t) = 2 * π * t / q - π / 2 := by
  unfold hkInput
  field_simp
  ring

/-- With the exact cosine, the algorithm returns `scaledSin q t = (q/2π) sin(2πt/q)`. -/
theorem evalModCos_cos {q : ℝ} (hq : q ≠ 0) (r : ℕ) (t : ℝ) :
    q / (2 * π) * cosIter r (cos (2 * π * hkInput q r t)) = scaledSin q t := by
  rw [cosIter_cos, two_pow_mul_hkInput hq, cos_sub_pi_div_two, scaledSin]

/-- **Theorem** (error of the cosine EvalMod against the scaled sine). -/
theorem abs_evalModCos_sub_scaledSin_le {q : ℝ} (hq : 0 < q) (r : ℕ) (p : ℝ[X]) (t : ℝ)
    {e : ℝ} (he : |p.eval (hkInput q r t) - cos (2 * π * hkInput q r t)| ≤ e) :
    |evalModCos q r p t - scaledSin q t| ≤ q / (2 * π) * cosErr r e := by
  rw [← evalModCos_cos hq.ne' r t, evalModCos, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < q / (2 * π))]
  gcongr
  rw [cosIter_cos]
  exact abs_cosIter_sub_le r he

/-- **Theorem** ([HK20, §4], end-to-end accuracy of EvalMod for `t = qI + m`). -/
theorem abs_evalModCos_sub_le {q : ℝ} (hq : 0 < q) (r n : ℕ) (I : ℤ) (m : ℝ) {a b : ℝ}
    (hab : a ≤ b) {T : Finset ℝ} (hT : T.card = n + 1) (hTab : (T : Set ℝ) ⊆ Set.Icc a b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hinterp : ∀ x ∈ T, p.eval x = cos (2 * π * x))
    (hs : hkInput q r (q * I + m) ∈ Set.Icc a b) :
    |evalModCos q r p (q * I + m) - m| ≤
      q / (2 * π) * (|2 * π * m / q| ^ 3 / 6) +
        q / (2 * π) * cosErr r ((2 * π) ^ (n + 1) / (n + 1).factorial *
          |(nodePoly T).eval (hkInput q r (q * I + m))|) := by
  have hint := abs_cos_sub_interp_le hab hT hTab hp hinterp hs
  rw [abs_sub_comm] at hint
  have h1 := abs_evalModCos_sub_scaledSin_le hq r p (q * I + m) hint
  have h2 := abs_scaledSin_sub_le hq I m
  calc _ = |(evalModCos q r p (q * I + m) - scaledSin q (q * I + m)) +
        (scaledSin q (q * I + m) - m)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

end FheSchemes.CKKS.Bootstrapping
