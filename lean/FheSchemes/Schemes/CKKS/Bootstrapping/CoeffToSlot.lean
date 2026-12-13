/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Encoding

/-!
# CoeffToSlot and SlotToCoeff as linear maps ([CHKKS18, §4.1, §5.1])

[CHKKS18, §4.1]: decoding `τ : m ↦ (m(ζ_j))_{j<N/2}` is the Vandermonde matrix `U`, `z = U·m`,
and its inverse is `m = (1/N)(Ū^T z + U^T z̄)`. [CHKKS18, §5.1] split `U = [U₀ | U₁]` into two
`N/2 × N/2` blocks:

* **CoeffToSlot**: `z'_k = (1/N)(Ū_k^T z' + U_k^T z̄')` puts `(t_{kN/2}, …, t_{kN/2+N/2−1})` into
  the slots (`coeffToSlot_slots`);
* **SlotToCoeff**: `z = U₀ z₀ + U₁ z₁` maps the two slot vectors back (`slotToCoeff_eq_slots`),
  so SlotToCoeff ∘ CoeffToSlot is the identity on decodings of real polynomials
  (`slotToCoeff_coeffToSlot`).

We state these with the repository's slot set `T : Transversal N n` ([CKKS17, §3.2]), which
contains [CHKKS18]'s `ζ_j = ζ^{5^j}` as a special case; `N = 2n` (`two_mul_card`). The
homomorphic evaluation (diagonal method, rotations by `X ↦ X^{5^k}`) is not part of this file.

Error behaviour (worst case, slot `∞`-norm): CoeffToSlot does not amplify a slot error
(`norm_coeffToSlot_sub_le`), SlotToCoeff amplifies it by at most `N`
(`norm_slotToCoeff_sub_le`).
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical Complex Finset

variable {N n : ℕ} [NeZero N]

omit [NeZero N] in
lemma two_mul_card (T : Transversal N n) : 2 * n = N := by
  have := Fintype.card_congr T.e
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- The slot of index `a`: `z_a = m(ζ_{t(a)})` ([CHKKS18, §4.1] `z = U·m`). -/
noncomputable def slots (T : Transversal N n) (c : Fin N → ℝ) (a : Fin n) : ℂ :=
  ∑ i : Fin N, (c i : ℂ) * root N (T.e (Sum.inl a)) ^ (i : ℕ)

/-- The slot root `ζ_{t(a)}`. -/
noncomputable def sroot (T : Transversal N n) (a : Fin n) : ℂ := root N (T.e (Sum.inl a))

lemma embedR_rev_ofCoeffs (c : Fin N → ℝ) (j : Fin N) :
    embedR j.rev (ofCoeffs c) = (starRingEnd ℂ) (embedR j (ofCoeffs c)) := by
  rw [embedR_ofCoeffs, embedR_ofCoeffs, map_sum, ← conj_root]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, conj_ofReal]

/-- **Theorem** ([CHKKS18, §4.1], `τ⁻¹`): `N·m_i = Σ_a (conj(ζ_a)^i z_a + ζ_a^i conj(z_a))`. -/
theorem coeff_eq_slots (T : Transversal N n) (c : Fin N → ℝ) (i : Fin N) :
    (N : ℂ) * (c i : ℂ) = ∑ a : Fin n,
      ((starRingEnd ℂ) (sroot T a) ^ (i : ℕ) * slots T c a +
        sroot T a ^ (i : ℕ) * (starRingEnd ℂ) (slots T c a)) := by
  rw [coeff_eq_sum, ← T.e.sum_comp, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hs : embedR (T.e (Sum.inl a)) (ofCoeffs c) = slots T c a := by
    rw [embedR_ofCoeffs]; rfl
  rw [T.inr_eq, embedR_rev_ofCoeffs, hs, ← conj_root, Complex.conj_conj]
  simp only [sroot]
  ring

/-- **Algorithm** (CoeffToSlot, [CHKKS18, §5.1]): block `k ∈ {0, 1}` of
`(1/N)(Ū^T z + U^T z̄)`. -/
noncomputable def coeffToSlot (T : Transversal N n) (k : Fin 2) (z : Fin n → ℂ) (a : Fin n) : ℂ :=
  (N : ℂ)⁻¹ * ∑ b : Fin n, ((starRingEnd ℂ) (sroot T b) ^ ((k : ℕ) * n + a) * z b +
    sroot T b ^ ((k : ℕ) * n + a) * (starRingEnd ℂ) (z b))

omit [NeZero N] in
lemma idx_lt (T : Transversal N n) (k : Fin 2) (a : Fin n) : (k : ℕ) * n + a < N := by
  have := two_mul_card T; have := k.isLt; have := a.isLt
  interval_cases (k : ℕ) <;> omega

/-- **Theorem** ([CHKKS18, §5.1]): CoeffToSlot puts `t_{kN/2 + a}` in slot `a`. -/
theorem coeffToSlot_slots (T : Transversal N n) (c : Fin N → ℝ) (k : Fin 2) (a : Fin n) :
    coeffToSlot T k (slots T c) a = (c ⟨k * n + a, idx_lt T k a⟩ : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [coeffToSlot, ← coeff_eq_slots T c ⟨k * n + a, idx_lt T k a⟩, ← mul_assoc,
    inv_mul_cancel₀ hN, one_mul]

/-- **Algorithm** (SlotToCoeff, [CHKKS18, §5.1]): `z = U₀ z₀ + U₁ z₁`. -/
noncomputable def slotToCoeff (T : Transversal N n) (z₀ z₁ : Fin n → ℂ) (b : Fin n) : ℂ :=
  ∑ a : Fin n, (sroot T b ^ (a : ℕ) * z₀ a + sroot T b ^ (n + a) * z₁ a)

omit [NeZero N] in
/-- **Theorem** ([CHKKS18, §5.1]): SlotToCoeff of the two halves of `m` is `τ(m)`. -/
theorem slotToCoeff_eq_slots (T : Transversal N n) (c : Fin N → ℝ) :
    slotToCoeff T (fun a => (c ⟨a, by have := two_mul_card T; omega⟩ : ℂ))
      (fun a => (c ⟨n + a, by have := two_mul_card T; omega⟩ : ℂ)) = slots T c := by
  funext b
  have hN := two_mul_card T
  rw [slotToCoeff, slots, sum_add_distrib]
  -- split `Fin N` as `Fin n ⊕ Fin n` via `finSumFinEquiv`
  have e : Fin (n + n) = Fin N := by rw [← two_mul, hN]
  rw [show (∑ i : Fin N, (c i : ℂ) * root N (T.e (Sum.inl b)) ^ (i : ℕ)) =
      ∑ i : Fin (n + n), (c (Fin.cast (by omega) i) : ℂ) * sroot T b ^ (i : ℕ) from
    (Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => by simp [sroot]).symm,
    Fin.sum_univ_add]
  congr 1 <;> refine sum_congr rfl fun a _ => ?_ <;> rw [mul_comm]
  · rfl
  · congr 3

/-- **Theorem**: SlotToCoeff ∘ CoeffToSlot is the identity on `τ(m)`, `m` real. -/
theorem slotToCoeff_coeffToSlot (T : Transversal N n) (c : Fin N → ℝ) :
    slotToCoeff T (coeffToSlot T 0 (slots T c)) (coeffToSlot T 1 (slots T c)) = slots T c := by
  conv_rhs => rw [← slotToCoeff_eq_slots T c]
  congr 1 <;> funext a <;> rw [coeffToSlot_slots] <;> simp

/-- **Lemma** (CoeffToSlot does not amplify slot errors). -/
theorem norm_coeffToSlot_sub_le (T : Transversal N n) (k : Fin 2) (z e : Fin n → ℂ) {B : ℝ}
    (he : ∀ b, ‖e b‖ ≤ B) (a : Fin n) :
    ‖coeffToSlot T k (z + e) a - coeffToSlot T k z a‖ ≤ B := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hlin : coeffToSlot T k (z + e) a - coeffToSlot T k z a = coeffToSlot T k e a := by
    unfold coeffToSlot
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun b _ => by simp only [Pi.add_apply, map_add]; ring
  rw [hlin, coeffToSlot, norm_mul, norm_inv, Complex.norm_natCast]
  have hroot : ∀ b, ‖sroot T b‖ = 1 := fun b => norm_root _
  have hterm : ∀ b, ‖(starRingEnd ℂ) (sroot T b) ^ ((k : ℕ) * n + a) * e b +
      sroot T b ^ ((k : ℕ) * n + a) * (starRingEnd ℂ) (e b)‖ ≤ 2 * B := by
    intro b
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_conj, hroot, one_pow, one_mul]
    linarith [he b]
  have hsum := norm_sum_le_of_le (univ : Finset (Fin n)) fun b _ => hterm b
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [inv_mul_le_iff₀ hN]
  calc _ ≤ (n : ℝ) * (2 * B) := hsum
    _ = (N : ℝ) * B := by rw [← two_mul_card T]; push_cast; ring

omit [NeZero N] in
/-- **Lemma** (SlotToCoeff amplifies slot errors by at most `N`). -/
theorem norm_slotToCoeff_sub_le (T : Transversal N n) (z₀ z₁ e₀ e₁ : Fin n → ℂ) {B : ℝ}
    (he₀ : ∀ a, ‖e₀ a‖ ≤ B) (he₁ : ∀ a, ‖e₁ a‖ ≤ B) (b : Fin n) :
    ‖slotToCoeff T (z₀ + e₀) (z₁ + e₁) b - slotToCoeff T z₀ z₁ b‖ ≤ N * B := by
  have hlin : slotToCoeff T (z₀ + e₀) (z₁ + e₁) b - slotToCoeff T z₀ z₁ b =
      slotToCoeff T e₀ e₁ b := by
    simp only [slotToCoeff, Pi.add_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [hlin, slotToCoeff]
  have hroot : ‖sroot T b‖ = 1 := norm_root _
  have hterm : ∀ a : Fin n, ‖sroot T b ^ (a : ℕ) * e₀ a + sroot T b ^ (n + a) * e₁ a‖ ≤ 2 * B := by
    intro a
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, hroot, one_pow, one_mul]
    linarith [he₀ a, he₁ a]
  have hsum := norm_sum_le_of_le (univ : Finset (Fin n)) fun a _ => hterm a
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc _ ≤ (n : ℝ) * (2 * B) := hsum
    _ = (N : ℝ) * B := by rw [← two_mul_card T]; push_cast; ring

/-- **Theorem** (the slot pipeline of [CHKKS18, Fig. 2] in exact arithmetic). Let `t` be the
coefficients after ModRaise and `g` a slot-wise approximation of the reduction with
`|g(t_i) − m_i| ≤ η` (e.g. `evalModSin`, `evalModCos`). Then
CoeffToSlot → `g` → SlotToCoeff returns `τ(m)` up to `N·η` in every slot. -/
theorem slotToCoeff_g_coeffToSlot (T : Transversal N n) (t m : Fin N → ℝ) (g : ℝ → ℝ) {η : ℝ}
    (hg : ∀ i, |g (t i) - m i| ≤ η) (b : Fin n) :
    ‖slotToCoeff T (fun a => (g (coeffToSlot T 0 (slots T t) a).re : ℂ))
        (fun a => (g (coeffToSlot T 1 (slots T t) a).re : ℂ)) b - slots T m b‖ ≤ N * η := by
  rw [← slotToCoeff_eq_slots T m]
  have h := norm_slotToCoeff_sub_le T
    (fun a => (m ⟨a, by have := two_mul_card T; omega⟩ : ℂ))
    (fun a => (m ⟨n + a, by have := two_mul_card T; omega⟩ : ℂ))
    (fun a => ((g (t ⟨a, by have := two_mul_card T; omega⟩) -
      m ⟨a, by have := two_mul_card T; omega⟩ : ℝ) : ℂ))
    (fun a => ((g (t ⟨n + a, by have := two_mul_card T; omega⟩) -
      m ⟨n + a, by have := two_mul_card T; omega⟩ : ℝ) : ℂ))
    (B := η) (fun a => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg _)
    (fun a => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg _) b
  convert h using 3
  congr 1 <;> funext a <;> simp [coeffToSlot_slots]

end FheSchemes.CKKS.Bootstrapping
