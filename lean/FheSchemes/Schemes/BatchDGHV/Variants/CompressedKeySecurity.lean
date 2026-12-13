/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Variants.CompressedKey
import FheSchemes.Schemes.DGHV.Variants.CompressedKeySecurity

/-!
# A compressed key element is statistically close to a simulated one ([CLT13, App. D.2])

[CLT13, App. D.2, proof of Theorem 3]: "Following the same strategy as in [CNT12], the random
oracle can be programmed so that the distribution of the public key is statistically close to
that of the batch scheme without compressed public keys." The batch counterpart of
[CNT12, Lemma 1] is not stated in the paper; we state and prove it.

For one key element with residues `a ← R` (e.g. `a_j = 2r_{i,j}` for `x_i`), `π = ∏ p_j`,
`C(a) = CRT_{p_0,…,p_{ℓ−1}}(a)`, `x_0 = q_0·π` and `X = 2^k` (`k = λ + log₂ℓ + ℓη`):

* real (`elemReal`): `χ ← ℤ ∩ [0, x_0)`, `ξ ← ℤ ∩ [0, X/π)`, `Δ = [χ]_π + ξ·π − C(a)`;
* simulated (`elemSim`): `x = q·π + C(a)` with `q ← ℤ ∩ [0, q_0)` (a key element of the batch
  scheme, `keyOf`), `Δ ← ℤ ∩ [0, X)`, `χ = x + Δ`.

`elem_tv_le`: `d ≤ 4|c_0|/x_0 + (2Ξ + 1)/q_0 + 9π/X` (`Ξ = ⌈X/π⌉`, `c_0 = −⌊(π−1)/2⌋`), by the
hybrids (cf. the corrected proof of [CNT12, Lemma 1], which conditions on the shared coins):

0. `χ ← [c_0, c_0 + x_0)`, so that `χ = c + k·π` with `c = [χ]_π ← [c_0, c_0 + π)` and
   `k ← [0, q_0)` independent: then `Δ = c + ξ·π − C(a)` and `χ − Δ = (k − ξ)·π + C(a)`;
1. conditioned on `(c, ξ, a)`: `k − ξ` versus `q ← [0, q_0)`, cost `(2Ξ + 1)/q_0`;
2. conditioned on `(q, a)`: `c + ξ·π` is uniform on `[c_0, c_0 + Ξπ)`, so `Δ` is uniform on
   `[c_0 − C(a), …)` versus `[0, X)`, cost `≤ (4·2π + π)/X`.
-/

namespace FheSchemes.BatchDGHV.Compressed

open PMF ApproxGCD

section Elem

variable {A : Type*} (π q0 Ξ X : ℕ) [NeZero π] [NeZero q0] [NeZero Ξ] [NeZero X]
  (R : PMF A) (C : A → ℤ)

/-- The pair `(χ, Δ)` with `χ = x + Δ`. -/
def outC (x Δ : ℤ) : ℤ × ℤ := (x + Δ, Δ)

/-- **Definition** (one real compressed key element `(χ, Δ)`, [CLT13, App. D.1]). -/
noncomputable def elemReal : PMF (ℤ × ℤ) :=
  (icoU 0 (q0 * π)).bind fun χ => (uniform (Fin Ξ)).bind fun ξ => R.map fun a =>
    (χ, centered (χ : ZMod π) + ((ξ : ℕ) : ℤ) * π - C a)

/-- **Definition** (one simulated element: a batch key element `x = q·π + C(a)` and
`Δ ← [0, X)`). -/
noncomputable def elemSim : PMF (ℤ × ℤ) :=
  (icoU 0 q0).bind fun q => R.bind fun a => (icoU 0 X).map fun d => outC (q * π + C a) d

/-- `c_0 = −⌊(π − 1)/2⌋`, the least centered residue modulo `π`. -/
def c0 : ℤ := -(((π : ℤ) - 1) / 2)

/-- Hybrid 0: `χ ← [c_0, c_0 + x_0)`. -/
noncomputable def hybC0 : PMF (ℤ × ℤ) :=
  (icoU (c0 π) (q0 * π)).bind fun χ => (uniform (Fin Ξ)).bind fun ξ => R.map fun a =>
    (χ, centered (χ : ZMod π) + ((ξ : ℕ) : ℤ) * π - C a)

/-- Hybrid 0 with the coins `χ = c_0 + b + k·π` split, `k` sampled last. -/
noncomputable def hybC0' : PMF (ℤ × ℤ) :=
  (uniform (Fin π)).bind fun b => (uniform (Fin Ξ)).bind fun ξ => R.bind fun a =>
    (uniform (Fin q0)).map fun k : Fin q0 =>
      outC ((((k : ℕ) : ℤ) - ((ξ : ℕ) : ℤ)) * π + C a)
        (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a)

/-- Hybrid 1: the quotient `k − ξ` replaced by `q ← [0, q_0)`. -/
noncomputable def hybC1 : PMF (ℤ × ℤ) :=
  (uniform (Fin π)).bind fun b => (uniform (Fin Ξ)).bind fun ξ => R.bind fun a =>
    (icoU 0 q0).map fun q => outC (q * π + C a) (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a)

/-- Hybrid 1 reordered: `Δ ← [c_0 − C(a), c_0 − C(a) + Ξπ)`. -/
noncomputable def hybC1' : PMF (ℤ × ℤ) :=
  (icoU 0 q0).bind fun q => R.bind fun a =>
    (icoU (c0 π - C a) (Ξ * π)).map fun d => outC (q * π + C a) d

lemma centered_c0_add {b : ℕ} (hb : b < π) (k : ℤ) :
    centered (((c0 π + (b + π * k) : ℤ)) : ZMod π) = c0 π + b := by
  have hcast : (((c0 π + (b + π * k) : ℤ)) : ZMod π) = ((c0 π + b : ℤ) : ZMod π) := by
    push_cast; simp
  rw [hcast]
  unfold centered
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> unfold c0 <;> omega

theorem hybC0_eq : hybC0 π q0 Ξ R C = hybC0' π q0 Ξ R C := by
  unfold hybC0 hybC0'
  rw [icoU_mul, bind_bind]
  simp only [bind_map, Function.comp_def]
  have e : ∀ (k : Fin q0) (b : Fin π),
      ((uniform (Fin Ξ)).bind fun ξ : Fin Ξ => R.map fun a =>
        ((c0 π + (((b : ℕ) : ℤ) + π * ((k : ℕ) : ℤ)) : ℤ),
          centered (((c0 π + (((b : ℕ) : ℤ) + π * ((k : ℕ) : ℤ)) : ℤ)) : ZMod π) +
            ((ξ : ℕ) : ℤ) * π - C a)) =
      ((uniform (Fin Ξ)).bind fun ξ : Fin Ξ => R.map fun a =>
        outC ((((k : ℕ) : ℤ) - ((ξ : ℕ) : ℤ)) * π + C a)
          (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a)) := by
    intro k b
    congr 1; funext ξ; congr 1; funext a
    rw [centered_c0_add π b.isLt]
    simp only [outC, Prod.mk.injEq, and_true]
    ring
  simp only [e]
  simp only [← bind_pure_comp, Function.comp_def]
  simp only [bind_comm (uniform (Fin q0))]

/-- **Step 0**: `d(real, H_0) ≤ 4|c_0|/x_0`. -/
theorem tvC_step0 :
    tv (elemReal π q0 Ξ R C) (hybC0 π q0 Ξ R C) ≤
      ((4 * (c0 π).natAbs : ℕ) : ENNReal) / (q0 * π : ℕ) := by
  unfold elemReal hybC0
  refine (tv_bind_left _ _ _).trans ?_
  rw [tv_comm]
  have := tv_icoU_translate 0 (c0 π) (q0 * π)
  simpa using this

/-- **Step 1**: `d(H_0, H_1) ≤ (2Ξ + 1)/q_0`. -/
theorem tvC_step1 :
    tv (hybC0' π q0 Ξ R C) (hybC1 π q0 Ξ R C) ≤ ((2 * Ξ + 1 : ℕ) : ENNReal) / (q0 : ℕ) := by
  unfold hybC0' hybC1
  refine tv_bind_right _ _ _ fun b _ => tv_bind_right _ _ _ fun ξ _ =>
    tv_bind_right _ _ _ fun a _ => ?_
  have e : ((uniform (Fin q0)).map fun k : Fin q0 =>
      outC ((((k : ℕ) : ℤ) - ((ξ : ℕ) : ℤ)) * π + C a)
        (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a)) =
      (icoU (-((ξ : ℕ) : ℤ)) q0).map fun q =>
        outC (q * π + C a) (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a) := by
    rw [icoU, map_comp]; congr 1; funext k; simp only [Function.comp_apply]; congr 2; ring
  rw [e]
  refine (tv_map _ _ _).trans ?_
  exact tv_icoU_shift_down (by positivity) (by exact_mod_cast ξ.isLt.le) le_rfl (by omega)

theorem hybC1_eq : hybC1 π q0 Ξ R C = hybC1' π q0 Ξ R C := by
  unfold hybC1 hybC1'
  have e : ∀ (q : ℤ) (a : A), (icoU (c0 π - C a) (Ξ * π)).map (fun d => outC (q * π + C a) d) =
      (uniform (Fin Ξ)).bind fun ξ : Fin Ξ => (uniform (Fin π)).map fun b : Fin π =>
        outC (q * π + C a) (c0 π + (b : ℕ) + ((ξ : ℕ) : ℤ) * π - C a) := by
    intro q a
    rw [icoU_mul, map_bind]
    congr 1; funext ξ; rw [map_comp]; congr 1; funext b
    simp only [Function.comp_apply]; congr 1; ring
  simp only [e]
  simp only [map_bind, ← bind_pure_comp, Function.comp_def, bind_bind, pure_bind]
  simp only [bind_comm (icoU 0 q0)]
  simp only [bind_comm R]
  simp only [bind_comm (uniform (Fin π)) (uniform (Fin Ξ))]

/-- **Step 2**: `d(H_1, sim) ≤ (8π + π)/X` when `X ≤ Ξπ ≤ X + π`. -/
theorem tvC_step2 (hX1 : X ≤ Ξ * π) (hX2 : Ξ * π ≤ X + π) (hC : ∀ a, 0 ≤ C a ∧ C a < π) :
    tv (hybC1' π q0 Ξ R C) (elemSim π q0 X R C) ≤ ((4 * (2 * π) + π : ℕ) : ENNReal) / (X : ℕ) := by
  unfold hybC1' elemSim
  refine tv_bind_right _ _ _ fun q _ => tv_bind_right _ _ _ fun a _ => ?_
  refine (tv_map _ _ _).trans ?_
  have hs : |C a - c0 π| ≤ ((2 * π : ℕ) : ℤ) := by
    obtain ⟨h0, h1⟩ := hC a
    rw [abs_le]; push_cast; unfold c0; constructor <;> omega
  have := tv_icoU_shift (s := C a - c0 π) (n := Ξ * π) (m := X) (R := 2 * π) (d := π) hs hX1 hX2
  simpa using this

/-- **Batch counterpart of [CNT12, Lemma 1]**: a real compressed key element is statistically
close to a simulated one. -/
theorem elem_tv_le (hX1 : X ≤ Ξ * π) (hX2 : Ξ * π ≤ X + π) (hC : ∀ a, 0 ≤ C a ∧ C a < π) :
    tv (elemReal π q0 Ξ R C) (elemSim π q0 X R C) ≤
      ((4 * (c0 π).natAbs : ℕ) : ENNReal) / (q0 * π : ℕ) +
        ((2 * Ξ + 1 : ℕ) : ENNReal) / (q0 : ℕ) + ((4 * (2 * π) + π : ℕ) : ENNReal) / (X : ℕ) := by
  have h1 := tv_triangle (elemReal π q0 Ξ R C) (hybC0 π q0 Ξ R C) (elemSim π q0 X R C)
  have h2 := tv_triangle (hybC0' π q0 Ξ R C) (hybC1 π q0 Ξ R C) (elemSim π q0 X R C)
  rw [hybC0_eq] at h1
  rw [hybC1_eq] at h2
  have s0 := tvC_step0 π q0 Ξ R C
  have s1 := tvC_step1 π q0 Ξ R C
  have s2 := tvC_step2 π q0 Ξ X R C hX1 hX2 hC
  rw [hybC0_eq] at s0
  rw [hybC1_eq] at s1
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add le_rfl h2
    _ ≤ _ := by rw [← add_assoc]; gcongr

end Elem

end FheSchemes.BatchDGHV.Compressed
