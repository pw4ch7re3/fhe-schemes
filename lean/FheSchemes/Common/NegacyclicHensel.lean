/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Hensel lifting of units in `ℤ_{p^e}[X]/(X^N + 1)`  ([DM15, §2, Lemma 3])

[DM15, Lemma 3] ("Hensel Lemma for powers of prime integers"): "Let `R` be the ring
`ℤ[X]/(F(X))` for some monic polynomial `F ∈ ℤ[X]`. For any prime `p`, if `u ∈ R_{p^e}` is
invertible mod `p` (i.e. it is invertible in `R_p`) then `u` is also invertible in `R_{p^e}`."
We prove it for `F = X^N + 1`, and the extension used in the proof of [DM15, Lemma 4]: "a matrix
`M ∈ R_Q^{k×k}` is invertible if and only if its determinant over `R_Q` is invertible", so a
matrix invertible modulo `p` is invertible modulo `p^e`.

* `isNilpotent_of_reduce_eq_zero` : the kernel of `R_{p^e} → R_p` consists of multiples of `p`,
  hence of nilpotents.
* `reduce_surjective`, `isUnit_of_isUnit_reduce` : [DM15, Lemma 3].
* `isUnit_of_isUnit_map_reduce` : the matrix version.
-/

namespace FheSchemes.Rq

open NegacyclicRing

variable {p e N : ℕ} [NeZero N] [hp : Fact p.Prime]

theorem eq_mul_of_cast_eq_zero (he : 1 ≤ e) (c : ZMod (p ^ e))
    (hc : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) c = 0) :
    c = (p : ZMod (p ^ e)) * ((c.val / p : ℕ) : ZMod (p ^ e)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : ((c.val : ℕ) : ZMod p) = 0 := by
    rw [← hc, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_zero_iff] at h1
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.mul_div_cancel' h1]
  push_cast; rfl

/-- **Theorem.** An element of `R_{p^e}` that vanishes in `R_p` is nilpotent. -/
theorem isNilpotent_of_reduce_eq_zero [Fact (1 < p ^ e)] (he : 1 ≤ e) (x : Rq (p ^ e) N)
    (hx : reduce (dvd_pow_self p (by omega : e ≠ 0)) x = 0) : IsNilpotent x := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  set y : Rq (p ^ e) N := ofCoeffs fun i => (((coeff x i).val / p : ℕ) : ZMod (p ^ e))
  have hxy : x = (p : ZMod (p ^ e)) • y := by
    apply coeff_injective
    ext i
    rw [map_smul, coeff_ofCoeffs, Pi.smul_apply, smul_eq_mul]
    refine eq_mul_of_cast_eq_zero he _ ?_
    rw [← coeff_reduce, hx, map_zero, Pi.zero_apply]
  refine ⟨e, ?_⟩
  rw [hxy, smul_pow]
  have : ((p : ZMod (p ^ e))) ^ e = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [this, zero_smul]

/-- `R_{p^e} → R_p` is surjective. -/
theorem reduce_surjective [Fact (1 < p ^ e)] (he : e ≠ 0) :
    Function.Surjective (reduce (N := N) (dvd_pow_self p he)) := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  intro z
  refine ⟨ofCoeffs fun i => ((coeff z i).val : ZMod (p ^ e)), ?_⟩
  rw [reduce, map_ofCoeffs]
  conv_rhs => rw [← ofCoeffs_coeff z]
  congr 1
  ext i
  simp

/-- **Theorem** ([DM15, Lemma 3], `F = X^N + 1`). A unit modulo `p` is a unit modulo `p^e`. -/
theorem isUnit_of_isUnit_reduce [Fact (1 < p ^ e)] (he : 1 ≤ e) {x : Rq (p ^ e) N}
    (hx : IsUnit (reduce (dvd_pow_self p (by omega : e ≠ 0)) x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := reduce_surjective (N := N) (p := p) (by omega : e ≠ 0) ↑hx.unit⁻¹
  have h0 : reduce (dvd_pow_self p (by omega : e ≠ 0)) (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, map_one, IsUnit.mul_val_inv, sub_self]
  have hn := isNilpotent_of_reduce_eq_zero he _ h0
  have hu : IsUnit (x * y) := by
    have := hn.isUnit_add_one
    rwa [sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left hu

/-- **Theorem** ([DM15, proof of Lemma 4]). A square matrix over `R_{p^e}` whose reduction modulo
`p` is invertible is invertible. -/
theorem isUnit_of_isUnit_map_reduce [Fact (1 < p ^ e)] (he : 1 ≤ e) {k : Type*} [Fintype k]
    [DecidableEq k] {D : Matrix k k (Rq (p ^ e) N)}
    (hD : IsUnit (D.map (reduce (dvd_pow_self p (by omega : e ≠ 0))))) : IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det] at hD ⊢
  have h := RingHom.map_det (reduce (N := N) (dvd_pow_self p (by omega : e ≠ 0))) D
  rw [RingHom.mapMatrix_apply] at h
  rw [← h] at hD
  exact isUnit_of_isUnit_reduce he hD

end FheSchemes.Rq
