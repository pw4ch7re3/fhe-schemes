import FheSchemes.Schemes.TFHE.Variants.RingKeySwitch
import FheSchemes.Schemes.TFHE.Canonical
import FheSchemes.Common.NegacyclicAut

/-!
# The automorphisms of `T_N[X]` as an `AutAction`  ([LMKCDEY23, §2.1])

The concrete instance behind the abstract `AutAction` used by `Variants/LMKCDEY`:
`ψ_t(a(X)) = a(X^t)` on `ℤ[X]` and on `T_N[X]`, admissible for `t` invertible modulo `2N`.
It discharges the hypotheses of `IsSample.lmkCore_rotation`:

* `canonicalAut_mono` : `ψ_t(X^e v) = X^{te} ψ_t(v)` (hypothesis `hX`),
* `mono_smul_eq_of_modEq` : `X^a` depends only on `a mod 2N` (hypothesis `hper`),
* `isCoprime_of_odd` : for `N = 2^ν`, every odd `t` (in particular `±5`) is admissible.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

variable {N : ℕ} [NeZero N]

/-- **Definition.** `ψ_t` on `ℤ[X]` and `T_N[X]` ([LMKCDEY23, §2.1]). -/
noncomputable def canonicalAut (N : ℕ) [NeZero N] : AutAction ℤ[X] (TN N) where
  Adm t := IsCoprime t (2 * N : ℕ)
  σ := autRing N
  τ := aut N
  τ_smul _ ht r v := aut_smul ht r v
  norm_τ_le := norm_aut_le

theorem canonicalAut_mono (t : ℤ) (ht : (canonicalAut N).Adm t) (e : ℤ) (w : TN N) :
    (canonicalAut N).τ t ((monoAction N).mono e • w) =
      (monoAction N).mono (t * e) • (canonicalAut N).τ t w :=
  aut_mono_smul ht e w

theorem mono_smul_eq_of_modEq (a b : ℤ) (h : a ≡ b [ZMOD (2 * N : ℕ)]) (w : TN N) :
    (monoAction N).mono a • w = (monoAction N).mono b • w := by
  ext i
  change (mono N a • w).coeff i = (mono N b • w).coeff i
  rw [mono_smul_coeff, mono_smul_coeff]
  obtain ⟨z, hz⟩ := Int.ModEq.dvd h.symm
  push_cast at hz
  rw [show (i : ℤ) - b = (i : ℤ) - a + 2 * N * z by linarith, aext_add_two_mul]

/-- **Theorem.** For `N = 2^ν`, every odd `t` is invertible modulo `2N`. -/
theorem isCoprime_of_odd {ν : ℕ} (hN : N = 2 ^ ν) {t : ℤ} (ht : Odd t) :
    IsCoprime t (2 * N : ℕ) := by
  rw [hN, ← pow_succ']
  push_cast
  refine IsCoprime.pow_right ?_
  obtain ⟨k, hk⟩ := ht
  exact ⟨1, -k, by rw [hk]; ring⟩

end TFHE

end FheSchemes
