/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centered representatives modulo `q`

For `x : ZMod q` we write `[x]_q` for the unique integer `y ≡ x (mod q)` with
`y ∈ (-q/2, q/2]`.

## References

* [FV12, §2.1]: "by `ℤ_q` we denote the set of integers `(-q/2, q/2]` … For `a ∈ ℤ` we
  denote by `[a]_q` the unique integer in `ℤ_q` with `[a]_q = a mod q`."
* [BGV12, §2, Basic Notation]: "`[a]_q` … `a mod q`, with coefficients reduced into the
  range `(-q/2, q/2]`".

Mathlib's `ZMod.valMinAbs` has exactly this range (`ZMod.valMinAbs_mem_Ioc`), so we
reuse it rather than `Int.bmod` (which uses `[-q/2, q/2)` for even `q`).

-/

namespace FheSchemes

variable {q : ℕ}

/-- **Definition** (centered representative `[x]_q`, [FV12, §2.1], [BGV12, §2]).
The integer representative of `x : ZMod q` lying in `(-q/2, q/2]`. -/
def centered (x : ZMod q) : ℤ := x.valMinAbs

@[inherit_doc] scoped notation "[" x "]_q" => centered x

@[simp] lemma centered_cast (x : ZMod q) : ((centered x : ℤ) : ZMod q) = x :=
  ZMod.coe_valMinAbs x

/-- `[x]_q ∈ (-q/2, q/2]`, stated without division: `-q < 2·[x]_q ≤ q`. -/
lemma centered_mul_two_mem_Ioc [NeZero q] (x : ZMod q) :
    centered x * 2 ∈ Set.Ioc (-(q : ℤ)) q :=
  ZMod.valMinAbs_mem_Ioc x

/-- `|[x]_q| ≤ q/2`. -/
lemma natAbs_centered_le [NeZero q] (x : ZMod q) : (centered x).natAbs ≤ q / 2 :=
  ZMod.natAbs_valMinAbs_le x

/-- **Key lemma.** If an integer `y` is "small" (`|2y| < q`), then reducing it modulo `q`
and taking the centered representative gives back `y`. This is the fact behind every
decryption-correctness argument: noise that stays below `q/2` is recovered exactly. -/
theorem centered_intCast_of_small [NeZero q] {y : ℤ} (hy : 2 * |y| < q) :
    centered (y : ZMod q) = y := by
  unfold centered
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> cases abs_lt.mp (by linarith : |y| < q) <;>
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- `[x]_q ≡ x (mod q)` as integers: `[x]_q = y + k q` whenever `x = y` in `ZMod q`. -/
lemma centered_eq_add_mul (y : ℤ) :
    ∃ k : ℤ, centered (y : ZMod q) = y + k * q := by
  have h : ((centered (y : ZMod q) - y : ℤ) : ZMod q) = 0 := by simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith [hk]⟩

end FheSchemes
