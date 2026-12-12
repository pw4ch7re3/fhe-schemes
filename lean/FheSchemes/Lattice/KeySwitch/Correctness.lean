/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.KeySwitch.Algorithms
import FheSchemes.Lattice.PubKeyRLWE.Correctness
import FheSchemes.Lattice.Decomp.Correctness

/-!
# Correctness of key switching and relinearization

* `eval_switchPoly` : `⟨D(c), ks⟩(s_B) = c·s_A + τ·⟨D(c), e⃗⟩` (uses [BGV12, Lemma 2] /
  [KPZ21, Lemma B.1], `Decomp.sum_digits_mul_powers`).
* `eval_keySwitch` ([KPZ21, App. B.1.1]; [BGV12, Lemma 3]):
  `ct_B(s_B) = ct_A(s_A) + τ·⟨D(c₁), e⃗⟩`.
* `eval_relin` : `relin(ct)(s) = ct(s) + τ·⟨D(d₂), e⃗⟩` for a degree-2 `ct`.
* `infNorm_ksNoise_le` ([KPZ21, App. B.1.1]: `‖v_BV‖_∞ ≤ ℓ_{ω,Q} δ_R ω B_err / 2`):
  with unsigned digits, `‖⟨D(c), e⃗⟩‖_∞ ≤ ℓ·δ·(ω - 1)·B_err`.
-/

namespace FheSchemes.KeySwitch

open PubKeyRLWE Decomp Rq

variable {Q N : ℕ} [NeZero N] [Fact (1 < Q)]

/-- **Theorem** (the common step). -/
theorem eval_switchPoly (τ : ℕ) {B ℓ : ℕ} (hB : Q ≤ B ^ ℓ) (sA sB : Rq Q N)
    (a e : Fin ℓ → Rq Q N) (c : Rq Q N) :
    eval sB (switchPoly B ℓ (keyGen τ B ℓ sA sB a e) c) = c * sA + (τ : Rq Q N) * ksNoise B ℓ c e := by
  rw [← sum_digits_mul_powers hB c sA, ksNoise, Finset.mul_sum]
  simp only [eval, switchPoly, keyGen, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Theorem** (key switching, [KPZ21, App. B.1.1], [BGV12, Lemma 3]). -/
theorem eval_keySwitch (τ : ℕ) {B ℓ : ℕ} (hB : Q ≤ B ^ ℓ) (sA sB : Rq Q N)
    (a e : Fin ℓ → Rq Q N) (ct : Ct Q N) :
    eval sB (keySwitch B ℓ (keyGen τ B ℓ sA sB a e) ct)
      = eval sA ct + (τ : Rq Q N) * ksNoise B ℓ ct.c1 e := by
  have h := eval_switchPoly τ hB sA sB a e ct.c1
  simp only [eval] at h ⊢
  simp only [keySwitch]
  linear_combination h

/-- **Theorem** (relinearization, [KPZ21, Remark 2.1]). With a key from `s²` to `s`. -/
theorem eval_relin (τ : ℕ) {B ℓ : ℕ} (hB : Q ≤ B ^ ℓ) (s : Rq Q N) (a e : Fin ℓ → Rq Q N)
    (ct : Ct2 Q N) :
    eval s (relin B ℓ (keyGen τ B ℓ (s ^ 2) s a e) ct)
      = eval2 s ct + (τ : Rq Q N) * ksNoise B ℓ ct.d2 e := by
  have h := eval_switchPoly τ hB (s ^ 2) s a e ct.d2
  simp only [eval] at h ⊢
  simp only [relin, eval2]
  linear_combination h

/-- **Theorem** (key-switching noise, [KPZ21, App. B.1.1]). -/
theorem infNorm_ksNoise_le [NeZero Q] {δ B ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hB0 : 0 < B)
    (c : Rq Q N) {e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr) :
    infNorm (ksNoise B ℓ c e) ≤ ℓ * (δ * (B - 1) * Berr) := by
  rw [ksNoise]
  have hsum : ∀ (S : Finset (Fin ℓ)),
      infNorm (∑ j ∈ S, digits B ℓ c j * e j) ≤ S.card * (δ * (B - 1) * Berr) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have h1 : infNorm (digits B ℓ c j * e j) ≤ δ * (B - 1) * Berr :=
        (hδ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (infNorm_digits_le hB0 ℓ c j))
          (he j))
      calc infNorm (digits B ℓ c j * e j + ∑ x ∈ S, digits B ℓ c x * e x)
          ≤ δ * (B - 1) * Berr + S.card * (δ * (B - 1) * Berr) :=
            (infNorm_add_le _ _).trans (Nat.add_le_add h1 ih)
        _ = (S.card + 1) * (δ * (B - 1) * Berr) := by ring
  simpa using hsum Finset.univ

end FheSchemes.KeySwitch
