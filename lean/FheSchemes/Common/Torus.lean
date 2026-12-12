import Mathlib

/-!
# The real torus `T = ℝ/ℤ`

[CGGI20, §2, Notations]: "`T` the real Torus `ℝ/ℤ`, the set of real numbers modulo 1".
We use Mathlib's `UnitAddCircle = AddCircle (1 : ℝ)`. Its norm is
`‖x‖ = |x - round x|`, the absolute value of the representative in `[-1/2, 1/2]`, which is
the torus "norm" of [CGGI20, §2.2] (sub-homogeneous: `‖m • x‖ ≤ |m| ‖x‖`,
`norm_zsmul_le`).

Main definitions
* `Torus.lift` : a real representative of a torus element.
* `Torus.roundScale M x` : the integer `⌊M x⌉` (for some lift of `x`); `roundScale M x / M`
  is a closest multiple of `1/M` to `x` ([CGGI20, Algorithm 1 line 1, Algorithm 2 line 3,
  Algorithm 9 line 2]).
-/

namespace FheSchemes

/-- **Definition.** The real torus `T = ℝ/ℤ`. -/
abbrev Torus : Type := UnitAddCircle

namespace Torus

theorem norm_coe_le_abs (x : ℝ) : ‖(x : Torus)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

theorem norm_coe_eq (x : ℝ) : ‖(x : Torus)‖ = |x - round x| := UnitAddCircle.norm_eq

theorem coe_intCast (z : ℤ) : ((z : ℝ) : Torus) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨z, by simp⟩

theorem norm_le_half (x : Torus) : ‖x‖ ≤ 1 / 2 := by
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero
  simpa using this

theorem norm_zsmul_le' (a : ℤ) (x : Torus) : ‖a • x‖ ≤ |(a : ℝ)| * ‖x‖ := by
  simpa [Int.norm_eq_abs] using norm_zsmul_le a x

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : Torus) = ∑ i ∈ s, ((f i : ℝ) : Torus) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]

/-- **Definition.** A real representative of `x`. -/
noncomputable def lift (x : Torus) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective x)

@[simp] theorem coe_lift (x : Torus) : ((lift x : ℝ) : Torus) = x :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective x)

/-- **Algorithm.** `⌊M · x⌉ ∈ ℤ`, computed on a lift of `x`. Only its class modulo `M` is intrinsic. -/
noncomputable def roundScale (M : ℕ) (x : Torus) : ℤ := round ((M : ℝ) * lift x)

/-- **Theorem.** `roundScale M x / M` is within `1/(2M)` of `x`. -/
theorem norm_roundScale_sub_le {M : ℕ} (hM : 0 < M) (x : Torus) :
    ‖(((roundScale M x : ℝ) / M : ℝ) : Torus) - x‖ ≤ 1 / (2 * M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [show (((roundScale M x : ℝ) / M : ℝ) : Torus) - x =
      (((roundScale M x : ℝ) / M - lift x : ℝ) : Torus) by rw [AddCircle.coe_sub, coe_lift]]
  refine (norm_coe_le_abs _).trans ?_
  have h := abs_sub_round ((M : ℝ) * lift x)
  rw [abs_sub_comm] at h
  have : (roundScale M x : ℝ) / M - lift x = (round ((M : ℝ) * lift x) - M * lift x) / M := by
    unfold roundScale; field_simp
  rw [this, abs_div, abs_of_pos hM', div_le_div_iff₀ hM' (by positivity)]
  nlinarith

end Torus

end FheSchemes
