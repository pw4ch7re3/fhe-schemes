/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicRingAut

/-!
# The two models of `X ↦ X^t` agree

`NegacyclicPoly.aut N t` ([LMKCDEY23, §2.1], used by TFHE) acts on coefficient vectors through
the antiperiodic extension, `ψ_t(v)_j = v̂(t⁻¹ j)`; `NegacyclicRing.autR t` ([CKKS17, §3.4],
[CHKKS18, §4.1], used by the RLWE schemes) is the ring homomorphism `m(X) ↦ m(X^t)` of
`ℤ[X]/(X^N + 1)`. Here we prove that they are the same map on coefficients
(`toPoly_autR`): the coefficient vector of `κ_t(x)` is `ψ_t` of the coefficient vector of `x`.

The proof goes through the `ℤ[X]`-module structure of `NegacyclicPoly ℤ N`:
`toPoly (X·x) = X • toPoly x` (`toPoly_root_mul`), so `toPoly (p mod X^N+1) = p • toPoly 1`
(`toPoly_mk`); `κ_t(p mod X^N+1) = p(X^{t mod 2N}) mod X^N+1` (`autR_mk`); `ψ_t` fixes
`toPoly 1` (`aut_toPoly_one`); and `ψ_t(p • v) = p(X^t) • ψ_t(v)` (`NegacyclicPoly.aut_smul`).
-/

open Polynomial

namespace FheSchemes

namespace NegacyclicRing

open NegacyclicPoly

variable {N : ℕ} [NeZero N]

/-- **Definition.** The coefficient vector of `x ∈ ℤ[X]/(X^N+1)` as an element of `A_N[X]`
with `A = ℤ`. -/
noncomputable def toPoly : NegacyclicRing ℤ N →+ NegacyclicPoly ℤ N where
  toFun x := NegacyclicPoly.ofFun (coeff x)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma toPoly_coeff (x : NegacyclicRing ℤ N) (i : Fin N) : (toPoly x).coeff i = coeff x i := rfl

lemma toPoly_injective : Function.Injective (toPoly (N := N)) := fun x y h =>
  coeff_injective (funext fun i => by rw [← toPoly_coeff, ← toPoly_coeff, h])

lemma toPoly_zsmul (a : ℤ) (x : NegacyclicRing ℤ N) : toPoly (a • x) = a • toPoly x := by
  ext i
  rw [NegacyclicPoly.zsmul_coeff, toPoly_coeff, toPoly_coeff]
  show coeff (a • x) i = a • coeff x i
  rw [map_smul]; rfl

/-- **Theorem.** Multiplication by `X` is the negacyclic shift: `toPoly (X·x) = X • toPoly x`. -/
theorem toPoly_root_mul (x : NegacyclicRing ℤ N) :
    toPoly (AdjoinRoot.root (negacyclicPoly ℤ N) * x) = (X : ℤ[X]) • toPoly x := by
  have hx := root_mul_ofCoeffs (coeff x)
  rw [ofCoeffs_coeff] at hx
  rw [hx]
  ext i
  rw [toPoly_coeff, coeff_ofCoeffs, ← pow_one (X : ℤ[X]), X_pow_smul_coeff, Nat.cast_one,
    negShift]
  by_cases hi : (i : ℕ) = 0
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have h1 : ((i : ℕ) : ℤ) - 1 = (N - 1 : ℕ) + (N : ℤ) * (-1) := by
      have := NeZero.pos N; omega
    rw [h1, aext_add_mul, aext_of_mem _ ⟨N - 1, by have := NeZero.pos N; omega⟩]
    simp [toPoly_coeff]
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    have h1 : ((i : ℕ) : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
    rw [h1, aext_of_mem _ ⟨i - 1, by omega⟩]
    rfl

/-- **Theorem.** `toPoly (p mod X^N+1) = p • toPoly 1`. -/
theorem toPoly_mk (p : ℤ[X]) :
    toPoly (AdjoinRoot.mk (negacyclicPoly ℤ N) p) = p • toPoly 1 := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [C_smul, ← toPoly_zsmul, AdjoinRoot.mk_C, zsmul_eq_mul, mul_one]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X, mul_comm, toPoly_root_mul, ih,
      ← mul_smul, mul_comm]

omit [NeZero N] in
/-- **Theorem.** `κ_t(p mod X^N+1) = p(X^{t mod 2N}) mod X^N+1`, i.e. `autR` is induced by
`NegacyclicPoly.autRing`. -/
theorem autR_mk (t : ℕ) (ht : Odd t) (p : ℤ[X]) :
    autR t ht (AdjoinRoot.mk (negacyclicPoly ℤ N) p)
      = AdjoinRoot.mk (negacyclicPoly ℤ N) (autRing N t p) := by
  have : (autR (R := ℤ) (N := N) t ht).comp (AdjoinRoot.mk _)
      = (AdjoinRoot.mk (negacyclicPoly ℤ N)).comp (autRing N t) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [autRing]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, autR_root, autRing,
        Polynomial.coe_compRingHom_apply, X_comp, mono, map_pow]
      have hc : ((t : ℤ) % (2 * (N : ℤ))) = ((t % (2 * N) : ℕ) : ℤ) := by push_cast; rfl
      have hm : (monoExp N (t : ℤ) : ℕ) = t % (2 * N) := by
        rw [monoExp, hc, Int.toNat_natCast]
      have hroot : AdjoinRoot.root (negacyclicPoly ℤ N) ^ (2 * N) = 1 := by
        rw [mul_comm, pow_mul, root_pow_N]; norm_num
      rw [hm]
      conv_lhs => rw [← Nat.div_add_mod t (2 * N), pow_add, pow_mul, hroot, one_pow, one_mul]
  exact congrArg (fun g => g p) this

/-- **Lemma.** `ψ_t` fixes the constant `1`. -/
theorem aut_toPoly_one {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) :
    aut N t (toPoly (1 : NegacyclicRing ℤ N)) = toPoly 1 := by
  have h1 : toPoly (1 : NegacyclicRing ℤ N) = (1 : ℤ[X]) • toPoly 1 := (one_smul _ _).symm
  have hone : autRing N t 1 = 1 := map_one _
  -- `ψ_t(1 • v) = 1(X^t) • ψ_t(v)` does not determine `ψ_t(v)`; compute coefficients instead.
  ext j
  rw [aut_coeff]
  have hc : ∀ i : Fin N, (toPoly (1 : NegacyclicRing ℤ N)).coeff i = if (i : ℕ) = 0 then 1 else 0 := by
    intro i
    have : (1 : NegacyclicRing ℤ N) = ofCoeffs (Pi.single ⟨0, NeZero.pos N⟩ 1) := by
      rw [← map_one (AdjoinRoot.mk (negacyclicPoly ℤ N)), ofCoeffs]
      congr 1
      rw [Finset.sum_eq_single ⟨0, NeZero.pos N⟩]
      · simp
      · intro b _ hb; rw [Pi.single_eq_of_ne hb]; simp
      · simp
    rw [toPoly_coeff, this, coeff_ofCoeffs, Pi.single_apply]
    simp only [Fin.ext_iff]
  rw [hc]
  set u := autInv N t
  have hu : IsCoprime u (N : ℤ) := by
    have hm := mul_autInv (N := N) ht
    have : IsCoprime u ((2 * N : ℕ) : ℤ) := by
      obtain ⟨c, hc⟩ := hm.symm.dvd
      refine ⟨t, -c, ?_⟩
      simp only [u]
      linear_combination hc
    push_cast at this
    exact this.of_mul_right_right
  by_cases hj : (j : ℕ) = 0
  · have : u * (j : ℤ) = ((0 : Fin N) : ℕ) := by simp [hj]
    rw [this, aext_of_mem, hc]
    simp [hj]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hj)]
    unfold aext
    have hmod : (modIdx N (u * j) : ℕ) ≠ 0 := by
      intro h0
      have h := modIdx_val (N := N) (u * j)
      rw [h0, Nat.cast_zero] at h
      have hd : (N : ℤ) ∣ u * j := Int.dvd_of_emod_eq_zero h.symm
      have hdj : (N : ℤ) ∣ (j : ℤ) := hu.symm.dvd_of_dvd_mul_left hd
      have hlt : (j : ℤ) < N := by exact_mod_cast j.2
      have hpos : (0 : ℤ) < j := by omega
      have := Int.le_of_dvd hpos hdj
      omega
    split_ifs <;> simp [hc, hmod]

/-- **Theorem** (the two models of `X ↦ X^t` agree). For `t` odd and invertible modulo `2N`, the
coefficient vector of `κ_t(x)` is `ψ_t` of the coefficient vector of `x`. -/
theorem toPoly_autR (t : ℕ) (ht : Odd t) (hcop : IsCoprime (t : ℤ) (2 * N : ℕ))
    (x : NegacyclicRing ℤ N) : toPoly (autR t ht x) = aut N t (toPoly x) := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [autR_mk, toPoly_mk, toPoly_mk, aut_smul hcop, aut_toPoly_one hcop]

end NegacyclicRing

end FheSchemes
