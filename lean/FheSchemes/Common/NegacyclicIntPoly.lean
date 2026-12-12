/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicMap

/-!
# Integer polynomials `R = ℤ[X]/(X^N+1)` and their reduction modulo `q`

NTRU-based schemes ([LTV12, §2.7], [LN14, §2.4]) keep the secret key `f` and all small
quantities (`g`, `s`, `e`) in `R = ℤ[X]/⟨φ(x)⟩` and the ciphertexts in `R_q`. This file
collects the facts about `R` used there:

* `NegacyclicRing.Rz N` : `ℤ[X]/(X^N+1)`, and `red q : R → R_q`, coefficient-wise reduction
  (a ring homomorphism, `NegacyclicRing.map`);
* `coeff_mul` : the coefficients of a product are the negacyclic convolution of the
  coefficients; `abs_coeff_mul_le` : the expansion bound `‖x·y‖_∞ ≤ N·‖x‖_∞·‖y‖_∞`
  ([LTV12, Corollary 2.5] for `φ = x^N + 1`);
* `coeff_intCast` : an integer `m ∈ ℤ ⊂ R` is the constant polynomial `m`.
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

/-- **Definition.** The ring `R = ℤ[X]/(X^N+1)` of integer polynomials. -/
abbrev Rz (N : ℕ) := NegacyclicRing ℤ N

variable {N : ℕ}

/-- **Definition** (reduction modulo `q`). `R → R_q`, `x ↦ [x]_q` coefficient-wise. -/
noncomputable def red (q : ℕ) : Rz N →+* Rq q N := map (Int.castRingHom (ZMod q))

lemma red_ofCoeffs (q : ℕ) (v : Fin N → ℤ) :
    red q (ofCoeffs v) = ofCoeffs fun i => ((v i : ℤ) : ZMod q) :=
  map_ofCoeffs _ v

variable [NeZero N]

lemma coeff_red {q : ℕ} [Fact (1 < q)] (x : Rz N) (i : Fin N) :
    coeff (red q x) i = ((coeff x i : ℤ) : ZMod q) :=
  coeff_map _ x i

/-- **Theorem.** `coeff (x·y) = negConv (coeff x) (coeff y)`. -/
theorem coeff_mul (x y : Rz N) : coeff (x * y) = negConv (coeff x) (coeff y) := by
  conv_lhs => rw [← ofCoeffs_coeff x, ← ofCoeffs_coeff y, ofCoeffs_mul, coeff_ofCoeffs]

/-- **Theorem** (expansion factor `N` of `X^N + 1`). -/
theorem abs_coeff_mul_le {x y : Rz N} {A B : ℤ} (hx : ∀ i, |coeff x i| ≤ A)
    (hy : ∀ j, |coeff y j| ≤ B) (k : Fin N) : |coeff (x * y) k| ≤ N * A * B := by
  rw [coeff_mul]
  exact abs_negConv_le hx hy k

omit [NeZero N] in
private lemma natDegree_negacyclicPoly' : (negacyclicPoly ℤ N).natDegree = N :=
  natDegree_X_pow_add_C

/-- **Theorem.** The constant `c ∈ R` has coefficients `(c, 0, …, 0)`. -/
theorem coeff_of (c : ℤ) (i : Fin N) :
    coeff (AdjoinRoot.of (negacyclicPoly ℤ N) c) i = if (i : ℕ) = 0 then c else 0 := by
  have hdeg : (C c).degree < (negacyclicPoly ℤ N).degree := by
    rw [degree_eq_natDegree (negacyclicPoly_monic ℤ N).ne_zero, natDegree_negacyclicPoly']
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  rw [coeff_apply, AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (negacyclicPoly_monic ℤ N)).2 hdeg, coeff_C]

/-- **Theorem.** The integer `m ∈ R` is the constant polynomial `m`. -/
theorem coeff_intCast (m : ℤ) (i : Fin N) :
    coeff (m : Rz N) i = if (i : ℕ) = 0 then m else 0 := by
  rw [← coeff_of, eq_intCast]

lemma abs_coeff_intCast_le (m : ℤ) (i : Fin N) : |coeff (m : Rz N) i| ≤ |m| := by
  rw [coeff_intCast]; split_ifs <;> simp

lemma coeff_zsmul (k : ℤ) (x : Rz N) (i : Fin N) : coeff (k • x) i = k * coeff x i := by
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul]

end NegacyclicRing

end FheSchemes
