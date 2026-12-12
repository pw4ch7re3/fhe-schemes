/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# CRT component maps `ℤ_q → ℤ_{r_i}`  ([AP14, §5.2], [HAO15, §4.1])

[AP14, §5.2]: "Let `q = ∏_{i=1}^t r_i` for pairwise coprime `r_i` … By the Chinese Remainder
Theorem, `ℤ_q ≅ ℤ_{r_1} × ⋯ × ℤ_{r_t}`"; the components are `φ_i(x) = x mod r_i`.

* `crtMap` : `φ_i = x ↦ x mod r_i` as an additive map `ℤ_q → ℤ_{r_i}` (for `r_i ∣ q`);
* `crtMap_eq_zero` : if all `φ_i(y) = 0` and the `r_i` are pairwise coprime with
  `q ∣ ∏ r_i`, then `y = 0` (the kernel half of CRT);
* `crtMap_injective` : hence the `φ_i` are jointly injective.

These are the facts that the bootstrapping theorems of `GSW/Bootstrapping/{AP14, HAO15}` take as
the hypothesis `hinj`.
-/

namespace FheSchemes

open Function

variable {t q : ℕ} {r : Fin t → ℕ}

/-- **Definition** ([AP14, §5.2]). `φ_i : ℤ_q → ℤ_{r_i}`, `x ↦ x mod r_i`. -/
def crtMap (hdvd : ∀ i, r i ∣ q) (i : Fin t) : ZMod q →+ ZMod (r i) :=
  (ZMod.castHom (hdvd i) (ZMod (r i))).toAddMonoidHom

@[simp] lemma crtMap_apply (hdvd : ∀ i, r i ∣ q) (i : Fin t) (x : ZMod q) :
    crtMap hdvd i x = ZMod.castHom (hdvd i) (ZMod (r i)) x := rfl

/-- **Theorem** (CRT, kernel). If `r_i` are pairwise coprime, `r_i ∣ q`, `q ∣ ∏ r_i` and every
`φ_i(y) = 0`, then `y = 0`. -/
theorem crtMap_eq_zero [NeZero q] (hdvd : ∀ i, r i ∣ q) (hcop : Pairwise (Nat.Coprime on r))
    (hq : q ∣ ∏ i, r i) (y : ZMod q) (hy : ∀ i, crtMap hdvd i y = 0) : y = 0 := by
  have hdv : ∀ i, (r i : ℤ) ∣ (y.val : ℤ) := by
    intro i
    have h := hy i
    simp only [crtMap_apply, ZMod.castHom_apply] at h
    have h2 : ((y.val : ℕ) : ZMod (r i)) = 0 := by
      rw [← h, ← ZMod.cast_natCast (hdvd i) y.val, ZMod.natCast_zmod_val]
    exact Int.natCast_dvd_natCast.2 ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have hcopZ : Pairwise (IsCoprime on fun i => (r i : ℤ)) := fun i j hij =>
    Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hcop hij)
  have hP : (∏ i, (r i : ℤ)) ∣ (y.val : ℤ) := Fintype.prod_dvd_of_coprime hcopZ hdv
  have hQ : q ∣ y.val := by
    refine Int.natCast_dvd_natCast.1 ((Int.natCast_dvd_natCast.2 hq).trans ?_)
    push_cast
    exact hP
  have : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hQ (ZMod.val_lt y)
  exact (ZMod.val_eq_zero y).1 this

/-- **Theorem** (CRT, injectivity; the hypothesis `hinj` of `GSW.AP.IsAP.bootstrap`). -/
theorem crtMap_injective [NeZero q] (hdvd : ∀ i, r i ∣ q) (hcop : Pairwise (Nat.Coprime on r))
    (hq : q ∣ ∏ i, r i) (v x : ZMod q) (h : ∀ i, crtMap hdvd i v = crtMap hdvd i x) : v = x :=
  sub_eq_zero.1 (crtMap_eq_zero hdvd hcop hq _ fun i => by rw [map_sub, h i, sub_self])

end FheSchemes
