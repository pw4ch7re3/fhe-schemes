/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hensel lifting of units in `ℤ_{p^e}[X]/(F)`  ([DM15, §2, Lemma 3])

[DM15, Lemma 3] ("Hensel Lemma for powers of prime integers"): "Let `R` be the ring
`ℤ[X]/(F(X))` for some monic polynomial `F ∈ ℤ[X]`. For any prime `p`, if `u ∈ R_{p^e}` is
invertible mod `p` (i.e. it is invertible in `R_p`) then `u` is also invertible in `R_{p^e}`."
We prove it for every `F ∈ ℤ[X]` (monicity is not needed), together with the extension used in
the proof of [DM15, Lemma 4]: "a matrix `M ∈ R_Q^{k×k}` is invertible if and only if its
determinant over `R_Q` is invertible", so a matrix invertible modulo `p` is invertible modulo
`p^e`.

* `Hensel.isUnit_of_isUnit_map`, `Hensel.isUnit_of_isUnit_mapMatrix` : units and invertible
  matrices lift along a surjective ring hom with nil kernel.
* `Hensel.RQ F Q = ℤ_Q[X]/(F)`, `Hensel.reduce`, `Hensel.isNilpotent_of_reduce_eq_zero` : the
  kernel of `R_{p^e} → R_p` is `p·R_{p^e}`, hence nil.
* `Hensel.isUnit_of_isUnit_reduce` : [DM15, Lemma 3]; `Hensel.isUnit_of_isUnit_map_reduce` : the
  matrix version.
* `Rq.isUnit_of_isUnit_reduce`, `Rq.isUnit_of_isUnit_map_reduce` : the case `F = X^N + 1` on the
  repository's `Rq (p^e) N` (used by `NegacyclicMod3` for [DM15, Lemma 4]).
-/

namespace FheSchemes.Hensel

open Polynomial

/-- **Theorem.** Units lift along a surjective ring homomorphism whose kernel consists of
nilpotents (the argument of [DM15, Lemma 3]: if `u v ≡ 1`, then `u v = 1 + n` with `n`
nilpotent, which is a unit). -/
theorem isUnit_of_isUnit_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hs : Function.Surjective φ) (hn : ∀ x, φ x = 0 → IsNilpotent x) {x : A}
    (hx : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hs ↑hx.unit⁻¹
  have h0 : φ (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, map_one, IsUnit.mul_val_inv, sub_self]
  have hu := (hn _ h0).isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- **Theorem** ([DM15, proof of Lemma 4]: "a matrix is invertible if and only if its determinant
is invertible"). Invertible matrices lift along the same kind of homomorphism. -/
theorem isUnit_of_isUnit_mapMatrix {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hs : Function.Surjective φ) (hn : ∀ x, φ x = 0 → IsNilpotent x) {k : Type*} [Fintype k]
    [DecidableEq k] {D : Matrix k k A} (hD : IsUnit (D.map φ)) : IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det] at hD ⊢
  have h := RingHom.map_det φ D
  rw [RingHom.mapMatrix_apply] at h
  rw [← h] at hD
  exact isUnit_of_isUnit_map φ hs hn hD

variable {p e : ℕ} [hp : Fact p.Prime]

theorem eq_mul_of_cast_eq_zero (he : 1 ≤ e) (c : ZMod (p ^ e))
    (hc : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) c = 0) :
    c = (p : ZMod (p ^ e)) * ((c.val / p : ℕ) : ZMod (p ^ e)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : ((c.val : ℕ) : ZMod p) = 0 := by
    rw [← hc, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_zero_iff] at h1
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.mul_div_cancel' h1]
  push_cast; rfl

/-- `R_Q = ℤ_Q[X]/(F)` for `F ∈ ℤ[X]` ([DM15, §2]: `R = ℤ[X]/(F)`, `R_Q = R/QR`). -/
abbrev RQ (F : ℤ[X]) (Q : ℕ) := AdjoinRoot (F.map (Int.castRingHom (ZMod Q)))

theorem map_map_castHom (F : ℤ[X]) {Q Q' : ℕ} (h : Q ∣ Q') :
    (F.map (Int.castRingHom (ZMod Q'))).map (ZMod.castHom h (ZMod Q)) =
      F.map (Int.castRingHom (ZMod Q)) := by
  rw [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom h (ZMod Q)).comp (Int.castRingHom _))
    (Int.castRingHom _)]

/-- **Definition.** The reduction `R_{Q'} → R_Q` for `Q ∣ Q'`. -/
noncomputable def reduce (F : ℤ[X]) {Q Q' : ℕ} (h : Q ∣ Q') : RQ F Q' →+* RQ F Q :=
  AdjoinRoot.map (ZMod.castHom h (ZMod Q)) _ _ (map_map_castHom F h).symm.dvd

theorem reduce_mk (F : ℤ[X]) {Q Q' : ℕ} (h : Q ∣ Q') (q : (ZMod Q')[X]) :
    reduce F h (AdjoinRoot.mk _ q) = AdjoinRoot.mk _ (q.map (ZMod.castHom h (ZMod Q))) := by
  rw [reduce, AdjoinRoot.map, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def,
    eval₂_map]
  rfl

theorem reduce_surjective (F : ℤ[X]) {Q Q' : ℕ} (h : Q ∣ Q') :
    Function.Surjective (reduce F h) := by
  intro z
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨q', rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (ZMod.castHom h _)) q
  exact ⟨AdjoinRoot.mk _ q', reduce_mk F h q'⟩

/-- **Theorem.** The kernel of `R_{p^e} → R_p` consists of nilpotents: an element vanishing
modulo `p` is `p·r` for some `r`, and `p^e = 0` in `R_{p^e}`. -/
theorem isNilpotent_of_reduce_eq_zero (F : ℤ[X]) (he : 1 ≤ e) (x : RQ F (p ^ e))
    (hx : reduce F (dvd_pow_self p (by omega : e ≠ 0)) x = 0) : IsNilpotent x := by
  set c := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [reduce_mk, AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨h, hh⟩ := hx
  obtain ⟨h', rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective c) h
  set Fe := F.map (Int.castRingHom (ZMod (p ^ e)))
  have hs : (q - Fe * h').map c = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hh, map_map_castHom, sub_self]
  have hmem : q - Fe * h' ∈ Ideal.map (C : ZMod (p ^ e) →+* (ZMod (p ^ e))[X])
      (Ideal.span {(p : ZMod (p ^ e))}) := by
    refine Ideal.mem_map_C_iff.2 fun n => Ideal.mem_span_singleton'.2 ?_
    refine ⟨(((q - Fe * h').coeff n).val / p : ℕ), ?_⟩
    rw [mul_comm]
    refine (eq_mul_of_cast_eq_zero he _ ?_).symm
    rw [← Polynomial.coeff_map, hs, coeff_zero]
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hq : q = Fe * h' + r * C (p : ZMod (p ^ e)) := by rw [hr]; ring
  refine ⟨e, ?_⟩
  rw [hq, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, ← map_pow, mul_pow, ← C_pow,
    ← Nat.cast_pow, ZMod.natCast_self, C_0, mul_zero, map_zero]

/-- **Theorem** ([DM15, Lemma 3]). Let `R = ℤ[X]/(F)` (any `F ∈ ℤ[X]`; the paper takes `F`
monic) and `p` prime. If `u ∈ R_{p^e}` is invertible mod `p` then it is invertible in
`R_{p^e}`. -/
theorem isUnit_of_isUnit_reduce (F : ℤ[X]) (he : 1 ≤ e) {u : RQ F (p ^ e)}
    (hu : IsUnit (reduce F (dvd_pow_self p (by omega : e ≠ 0)) u)) : IsUnit u :=
  isUnit_of_isUnit_map _ (reduce_surjective F _) (isNilpotent_of_reduce_eq_zero F he) hu

/-- **Theorem** ([DM15, proof of Lemma 4]). A square matrix over `R_{p^e}` whose reduction
modulo `p` is invertible is invertible. -/
theorem isUnit_of_isUnit_map_reduce (F : ℤ[X]) (he : 1 ≤ e) {k : Type*} [Fintype k]
    [DecidableEq k] {D : Matrix k k (RQ F (p ^ e))}
    (hD : IsUnit (D.map (reduce F (dvd_pow_self p (by omega : e ≠ 0))))) : IsUnit D :=
  isUnit_of_isUnit_mapMatrix _ (reduce_surjective F _) (isNilpotent_of_reduce_eq_zero F he) hD

end FheSchemes.Hensel

namespace FheSchemes.Rq

open NegacyclicRing

variable {p e N : ℕ} [NeZero N] [hp : Fact p.Prime]

/-- **Theorem.** An element of `R_{p^e}` that vanishes in `R_p` is nilpotent. -/
theorem isNilpotent_of_reduce_eq_zero [Fact (1 < p ^ e)] (he : 1 ≤ e) (x : Rq (p ^ e) N)
    (hx : reduce (dvd_pow_self p (by omega : e ≠ 0)) x = 0) : IsNilpotent x := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  set y : Rq (p ^ e) N := ofCoeffs fun i => (((coeff x i).val / p : ℕ) : ZMod (p ^ e))
  have hxy : x = (p : ZMod (p ^ e)) • y := by
    apply coeff_injective
    ext i
    rw [map_smul, coeff_ofCoeffs, Pi.smul_apply, smul_eq_mul]
    refine Hensel.eq_mul_of_cast_eq_zero he _ ?_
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
    (hx : IsUnit (reduce (dvd_pow_self p (by omega : e ≠ 0)) x)) : IsUnit x :=
  Hensel.isUnit_of_isUnit_map _ (reduce_surjective (by omega))
    (isNilpotent_of_reduce_eq_zero he) hx

/-- **Theorem** ([DM15, proof of Lemma 4], `F = X^N + 1`). A square matrix over `R_{p^e}` whose
reduction modulo `p` is invertible is invertible. -/
theorem isUnit_of_isUnit_map_reduce [Fact (1 < p ^ e)] (he : 1 ≤ e) {k : Type*} [Fintype k]
    [DecidableEq k] {D : Matrix k k (Rq (p ^ e) N)}
    (hD : IsUnit (D.map (reduce (dvd_pow_self p (by omega : e ≠ 0))))) : IsUnit D :=
  Hensel.isUnit_of_isUnit_mapMatrix _ (reduce_surjective (by omega))
    (isNilpotent_of_reduce_eq_zero he) hD

end FheSchemes.Rq
