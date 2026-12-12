/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.PubKeyRLWE.Algorithms
import FheSchemes.Common.InfNorm

/-!
# Evaluation identities for public-key encryption and addition

* `eval_keyGen` : `pk(s) = τ·e` ("`A·s = 2e`" in [BGV12, §3.1]).
* `eval_enc` ([KPZ21, §2.2.1, Eq. (1)]): `ct(s) = μ + τ·(u·e + e₁·s + e₀)`.
* `eval_add` ([KPZ21, §2.2.1]): `ct_add(s) = ct(s) + ct'(s)`.
* `eval2_tensor` ([KPZ21, §2.2.1]): `ct_mult(s) = ct(s)·ct'(s)`.
* `infNorm_freshNoise_le` ([KPZ21, §3.1]: "the noise of fresh ciphertexts … is bounded by
  `B_err(2δ_R B_key + 1)`").
-/

namespace FheSchemes.PubKeyRLWE

open Rq

variable {Q N : ℕ}

lemma eval_keyGen (τ : ℕ) (s a e : Rq Q N) : eval s (keyGen τ s a e) = (τ : Rq Q N) * e := by
  simp only [eval, keyGen]; ring

/-- **Theorem** ([KPZ21, §2.2.1, Eq. (1)]). -/
theorem eval_enc (τ : ℕ) (s a e μ u e₀ e₁ : Rq Q N) :
    eval s (enc τ (keyGen τ s a e) μ u e₀ e₁) = μ + (τ : Rq Q N) * freshNoise s e u e₀ e₁ := by
  simp only [eval, enc, keyGen, freshNoise]; ring

/-- **Theorem** ([KPZ21, §2.2.1]). -/
theorem eval_add (s : Rq Q N) (ct ct' : Ct Q N) : eval s (add ct ct') = eval s ct + eval s ct' := by
  simp only [eval, add]; ring

/-- **Theorem** ([KPZ21, §2.2.1]: `(c₀ + c₁·s)·(c₀' + c₁'·s)` is the evaluation of `ct_mult`). -/
theorem eval2_tensor (s : Rq Q N) (ct ct' : Ct Q N) :
    eval2 s (tensor ct ct') = eval s ct * eval s ct' := by
  simp only [eval2, tensor, eval]; ring

/-- **Theorem** (fresh noise bound, [KPZ21, §3.1]). If `‖u‖_∞, ‖s‖_∞ ≤ B_key`,
`‖e‖_∞, ‖e₀‖_∞, ‖e₁‖_∞ ≤ B_err` and `δ` is an expansion factor, then
`‖u·e + e₁·s + e₀‖_∞ ≤ B_err·(2·δ·B_key + 1)`. -/
theorem infNorm_freshNoise_le [NeZero N] [NeZero Q] {δ Bkey Berr : ℕ}
    (hδ : ExpansionBound Q N δ) {s e u e₀ e₁ : Rq Q N}
    (hs : infNorm s ≤ Bkey) (hu : infNorm u ≤ Bkey) (he : infNorm e ≤ Berr)
    (he₀ : infNorm e₀ ≤ Berr) (he₁ : infNorm e₁ ≤ Berr) :
    infNorm (freshNoise s e u e₀ e₁) ≤ Berr * (2 * δ * Bkey + 1) := by
  have h1 : infNorm (u * e) ≤ δ * Bkey * Berr :=
    (hδ u e).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) he)
  have h2 : infNorm (e₁ * s) ≤ δ * Berr * Bkey :=
    (hδ e₁ s).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ he₁) hs)
  calc infNorm (freshNoise s e u e₀ e₁)
      ≤ infNorm (u * e) + infNorm (e₁ * s) + infNorm e₀ :=
        (infNorm_add_le _ _).trans (Nat.add_le_add_right (infNorm_add_le _ _) _)
    _ ≤ δ * Bkey * Berr + δ * Berr * Bkey + Berr := by gcongr
    _ = Berr * (2 * δ * Bkey + 1) := by ring

end FheSchemes.PubKeyRLWE
