/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.Qary
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Module.ZMod

/-!
# Double orthogonal of a subgroup of `𝔽_q^N`

For `q` prime, `(H^⊥)^⊥ = H` for every subgroup `H ≤ (ℤ/qℤ)^N`: subgroups are `𝔽_q`-subspaces and
the dot product is a nondegenerate symmetric bilinear form. In lattice terms: the dual of the
dual of `L_H` is `L_H` ([SS11, §2], used in the proof of Lemma 3.1).

* `dotBilin` : the dot product as a bilinear form.
* `perp_perp` : `perp (perp H) = H`.
-/

namespace FheSchemes.Gaussian

variable {q N : ℕ} [Fact q.Prime]

/-- **Definition.** The dot product on `𝔽_q^N` as a bilinear form. -/
def dotBilin (q N : ℕ) [Fact q.Prime] : LinearMap.BilinForm (ZMod q) (Fin N → ZMod q) :=
  LinearMap.mk₂ (ZMod q) dot
    (fun x y z => dot_add_left x y z)
    (fun c x y => by simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun x y z => dot_add_right x y z)
    (fun c x y => by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma dotBilin_apply (x y : Fin N → ZMod q) : dotBilin q N x y = dot x y := rfl

lemma dot_single (x : Fin N → ZMod q) (i : Fin N) : dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply]

lemma dotBilin_nondegenerate : (dotBilin q N).Nondegenerate := by
  refine ⟨fun x hx => funext fun i => ?_, fun y hy => funext fun i => ?_⟩
  · have := hx (Pi.single i 1); rwa [dotBilin_apply, dot_single] at this
  · have := hy (Pi.single i 1); rwa [dotBilin_apply, dot_comm, dot_single] at this

lemma dotBilin_isRefl : (dotBilin q N).IsRefl := fun x y h => by
  rw [dotBilin_apply, dot_comm]; exact h

lemma toZModSubmodule_perp (H : AddSubgroup (Fin N → ZMod q)) :
    AddSubgroup.toZModSubmodule q (perp H) =
      (dotBilin q N).orthogonal (AddSubgroup.toZModSubmodule q H) := by
  ext y
  simp only [AddSubgroup.mem_toZModSubmodule, LinearMap.BilinForm.mem_orthogonal_iff,
    dotBilin_apply, mem_perp]

/-- **Theorem.** `(H^⊥)^⊥ = H` for `q` prime. -/
theorem perp_perp (H : AddSubgroup (Fin N → ZMod q)) : perp (perp H) = H := by
  apply (AddSubgroup.toZModSubmodule q).injective
  rw [toZModSubmodule_perp, toZModSubmodule_perp]
  exact LinearMap.BilinForm.orthogonal_orthogonal dotBilin_nondegenerate dotBilin_isRefl _

/-- `H^⊥ ≤ K ↔ K^⊥ ≤ H` for `q` prime. -/
lemma perp_le_iff {H K : AddSubgroup (Fin N → ZMod q)} : perp H ≤ K ↔ perp K ≤ H := by
  have anti : ∀ {A B : AddSubgroup (Fin N → ZMod q)}, A ≤ B → perp B ≤ perp A :=
    fun h _ hy a ha => hy a (h ha)
  constructor
  · intro h; have := anti h; rwa [perp_perp] at this
  · intro h; have := anti h; rwa [perp_perp] at this

end FheSchemes.Gaussian
