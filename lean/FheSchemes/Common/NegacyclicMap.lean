/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMul

/-!
# Change of coefficient ring `R[X]/(X^N+1) → S[X]/(X^N+1)`

A ring homomorphism `f : R → S` induces `NegacyclicRing.map f : R_N → S_N`, acting on
coefficients. The case used by modulus switching is reduction `R_{Q'} → R_Q` for `Q ∣ Q'`
([KPZ21, §2.2.1]: "encryptions can be performed equivalently at any level `i`, i.e.,
modulo `Q_i`", since `Q₀ | Q₁ | … | Q_L`).
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

variable {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}

/-- **Definition.** The ring homomorphism `R[X]/(X^N+1) → S[X]/(X^N+1)` induced by `f`. -/
noncomputable def map (f : R →+* S) : NegacyclicRing R N →+* NegacyclicRing S N :=
  AdjoinRoot.lift ((AdjoinRoot.of (negacyclicPoly S N)).comp f) (AdjoinRoot.root _) (by
    have h : AdjoinRoot.root (negacyclicPoly S N) ^ N + 1 = 0 := by
      have : AdjoinRoot.mk (negacyclicPoly S N) (X ^ N + C 1) = 0 := AdjoinRoot.mk_self
      rwa [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at this
    show eval₂ _ _ (X ^ N + C 1) = 0
    rw [eval₂_add, eval₂_X_pow, eval₂_C]
    simpa using h)

lemma map_ofCoeffs (f : R →+* S) (v : Fin N → R) :
    map f (ofCoeffs v) = ofCoeffs fun i => f (v i) := by
  rw [ofCoeffs_eq_sum, ofCoeffs_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  rfl

lemma coeff_map [NeZero N] [Nontrivial R] [Nontrivial S] (f : R →+* S)
    (x : NegacyclicRing R N) (i : Fin N) : coeff (map f x) i = f (coeff x i) := by
  conv_lhs => rw [← ofCoeffs_coeff x, map_ofCoeffs, coeff_ofCoeffs]

end NegacyclicRing

namespace Rq

/-- **Definition** (reduction `R_{Q'} → R_Q` for `Q ∣ Q'`). -/
noncomputable def reduce {Q Q' N : ℕ} (h : Q ∣ Q') : Rq Q' N →+* Rq Q N :=
  NegacyclicRing.map (ZMod.castHom h (ZMod Q))

lemma coeff_reduce {Q Q' N : ℕ} [NeZero N] [Fact (1 < Q)] [Fact (1 < Q')] (h : Q ∣ Q')
    (x : Rq Q' N) (i : Fin N) :
    NegacyclicRing.coeff (reduce h x) i = ZMod.castHom h (ZMod Q) (NegacyclicRing.coeff x i) :=
  NegacyclicRing.coeff_map _ x i

end Rq

end FheSchemes
