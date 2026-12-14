/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.RingTheory.AdjoinRoot
import FheSchemes.Common.Centered

/-!
# The negacyclic ring `R[X]/(X^N + 1)` and its coefficient embedding

For a commutative ring `R` and `N > 0` we set `R_N := R[X]/(X^N + 1)`.
The two instances used throughout the project are

* `R = ℤ[X]/(X^N+1)` with `N` a power of two ([BGV12, §2, Basic Notation], [FV12, §2.1]:
  "the most popular choice … `f(x) = x^d + 1` with `d = 2^n`");
* `R_q = R/qR = ℤ_q[X]/(X^N+1)` with `ℤ_q = ZMod q` ([BGV12, §2]: "we use `R_q` to denote
  `R/qR`").

We use Mathlib's `AdjoinRoot (X^N + 1)`, i.e. the quotient `R[X] ⧸ (X^N + 1)`.

*Assumption.* We do not require `N` to be a power of two here: the coefficient
embedding and the infinity norm make sense for any `N > 0`. Statements that need
`X^N+1` to be cyclotomic (ring of integers, canonical embedding, expansion factor `δ_R`)
will add that hypothesis where they are proved.

## Main definitions

* `NegacyclicRing R N` : `R[X]/(X^N+1)`.
* `Rq q N` : `ZMod q [X]/(X^N+1)`.
* `NegacyclicRing.coeff` : the `R`-linear coefficient map `R_N → (Fin N → R)`
  (coefficients of the unique representative of degree `< N`).
* `NegacyclicRing.ofCoeffs` : its inverse.
* `Rq.infNorm` : `‖x‖_∞ = max_i |[x_i]_q|` ([FV12, §2.1]).
-/

open Polynomial

namespace FheSchemes

/-- **Definition.** The negacyclic polynomial `X^N + 1 ∈ R[X]`. -/
noncomputable def negacyclicPoly (R : Type*) [CommRing R] (N : ℕ) : R[X] := X ^ N + C 1

lemma negacyclicPoly_monic (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    (negacyclicPoly R N).Monic :=
  monic_X_pow_add_C 1 (NeZero.ne N)

/-- **Definition.** `R_N := R[X]/(X^N + 1)`. -/
abbrev NegacyclicRing (R : Type*) [CommRing R] (N : ℕ) := AdjoinRoot (negacyclicPoly R N)

/-- **Definition** ([BGV12, §2]). `R_q := R/qR = ℤ_q[X]/(X^N + 1)`. -/
abbrev Rq (q N : ℕ) := NegacyclicRing (ZMod q) N

namespace NegacyclicRing

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

/-- **Definition** (coefficient embedding). The `i`-th coefficient of the representative of
`x` of degree `< N`. -/
noncomputable def coeff : NegacyclicRing R N →ₗ[R] (Fin N → R) where
  toFun x i := (AdjoinRoot.modByMonicHom (negacyclicPoly_monic R N) x).coeff i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- **Definition.** The element of `R_N` with prescribed coefficients `v_0, …, v_{N-1}`. -/
noncomputable def ofCoeffs (v : Fin N → R) : NegacyclicRing R N :=
  AdjoinRoot.mk _ (∑ i : Fin N, monomial i (v i))

lemma coeff_apply (x : NegacyclicRing R N) (i : Fin N) :
    coeff x i = (AdjoinRoot.modByMonicHom (negacyclicPoly_monic R N) x).coeff i := rfl

omit [NeZero N] in
private lemma natDegree_negacyclicPoly [Nontrivial R] : (negacyclicPoly R N).natDegree = N :=
  natDegree_X_pow_add_C

/-- `coeff (ofCoeffs v) = v`. -/
@[simp] theorem coeff_ofCoeffs [Nontrivial R] (v : Fin N → R) : coeff (ofCoeffs v) = v := by
  ext i
  set g := negacyclicPoly R N
  have hdeg : (∑ j : Fin N, monomial (j : ℕ) (v j)).degree < g.degree := by
    rw [degree_eq_natDegree (negacyclicPoly_monic R N).ne_zero, natDegree_negacyclicPoly]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 fun j _ => ?_
    exact lt_of_le_of_lt (degree_monomial_le _ _) (WithBot.coe_lt_coe.2 j.2)
  simp only [coeff_apply, ofCoeffs, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (negacyclicPoly_monic R N)).2 hdeg, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (fun h => hj (Fin.ext h.symm))
  · simp

/-- `ofCoeffs (coeff x) = x`: every element is determined by its `N` coefficients. -/
@[simp] theorem ofCoeffs_coeff [Nontrivial R] (x : NegacyclicRing R N) : ofCoeffs (coeff x) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
  set g := negacyclicPoly R N
  have hg := negacyclicPoly_monic R N
  have hg1 : g ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_negacyclicPoly, natDegree_one] at this
    exact NeZero.ne N this
  have hlt : (p %ₘ g).natDegree < N := by
    simpa [natDegree_negacyclicPoly] using natDegree_modByMonic_lt p hg hg1
  have key : (∑ i : Fin N, monomial (i : ℕ) ((p %ₘ g).coeff i)) = p %ₘ g := by
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i ((p %ₘ g).coeff i)) N]
    exact (as_sum_range' _ N hlt).symm
  simp only [ofCoeffs, coeff_apply, AdjoinRoot.modByMonicHom_mk]
  rw [key]
  exact AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p)

/-- `coeff` is injective. -/
theorem coeff_injective [Nontrivial R] : Function.Injective (coeff : NegacyclicRing R N → _) :=
  fun x y h => by rw [← ofCoeffs_coeff x, ← ofCoeffs_coeff y, h]

omit [NeZero N] in
/-- `ofCoeffs` is additive. -/
lemma ofCoeffs_add (v w : Fin N → R) : ofCoeffs (v + w) = ofCoeffs v + ofCoeffs w := by
  simp [ofCoeffs, Finset.sum_add_distrib]

end NegacyclicRing

namespace Rq

variable {q N : ℕ} [NeZero N]

/-- **Definition** (infinity norm, [FV12, §2.1]: "`‖a‖` is defined as `max_i |a_i|`"), applied
to the centered representative: `‖x‖_∞ := max_i |[x_i]_q|`.

[BGV12, §2] instead uses the Euclidean norm of the coefficient vector, and CKKS the
canonical-embedding norm; those will be added next to this one when needed. -/
noncomputable def infNorm (x : Rq q N) : ℕ :=
  Finset.univ.sup fun i : Fin N => (centered (NegacyclicRing.coeff x i)).natAbs

lemma natAbs_centered_coeff_le_infNorm (x : Rq q N) (i : Fin N) :
    (centered (NegacyclicRing.coeff x i)).natAbs ≤ infNorm x :=
  Finset.le_sup (f := fun i : Fin N => (centered (NegacyclicRing.coeff x i)).natAbs)
    (Finset.mem_univ i)

end Rq

end FheSchemes
