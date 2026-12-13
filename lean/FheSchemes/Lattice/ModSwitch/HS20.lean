/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Centered
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# HElib modulus switching on one coefficient ([HS20, §4.1, §4.1.2])

[HS20, §4.1] switches a ciphertext from modulus `Q` to `q` (both coprime to the plaintext
modulus `P`) coefficientwise on the canonical representatives `c ∈ ℤ`:

* `a := ⌊(q/Q)·c⌉` (`hsA`) and `b := q·c − Q·a` (`hsB`), so `q·c = Q·a + b` (Eq. (24)) with
  `b ∈ [−Q/2, Q/2]` (`two_mul_abs_hsB_le`);
* `d` with `Q·d ≡ b (mod P)` and `d ∈ [−P/2, P/2]` (`hsD`): unique for odd `P`; for even `P` and
  a tie `±P/2`, "the one that is chosen has the same sign as the corresponding coefficient of
  `b_i` (or is chosen at random if the corresponding coefficient of `b_i` is zero)". We take
  `d = [b·Q⁻¹]_P ∈ (−P/2, P/2]` and flip `P/2` to `−P/2` when `b < 0`; for `b = 0` the random
  choice is fixed to `+P/2` (every statement below holds for either choice);
* `c' := a + d` (`hsC`).

Results.

* `hsC_mul`: `Q·c' = q·c + (Q·d − b)` and `hsD_dvd`: `P ∣ Q·d − b`, hence
  `q·c ≡ Q·c' (mod P)` ([HS20, Eq. (25)]).
* `two_mul_abs_hsE_le` ([HS20, §4.1.2]): `|Q·d − b| ≤ Q·P/2`, i.e. every coefficient of
  `ê = d − b/Q` lies in `[−P/2, P/2]` (this uses the tie-breaking rule when `P` is even).
-/

namespace FheSchemes.ModSwitch.HS20

/-- **Algorithm** (`a = ⌊(q/Q)·c⌉`, [HS20, §4.1]). -/
def hsA (Q q : ℕ) (c : ℤ) : ℤ := round ((q : ℚ) * c / Q)

/-- **Algorithm** (rounding error `b = q·c − Q·a`, [HS20, Eq. (24)]). -/
def hsB (Q q : ℕ) (c : ℤ) : ℤ := q * c - Q * hsA Q q c

/-- **Algorithm** (`d` with `Q·d ≡ b (mod P)`, `d ∈ [−P/2, P/2]`, [HS20, §4.1]). -/
noncomputable def hsD (P Q : ℕ) (b : ℤ) : ℤ :=
  let r := centered ((b : ZMod P) * (Q : ZMod P)⁻¹)
  if 2 * r = P ∧ b < 0 then -r else r

/-- **Algorithm** (`c' = a + d`, [HS20, §4.1]). -/
noncomputable def hsC (P Q q : ℕ) (c : ℤ) : ℤ := hsA Q q c + hsD P Q (hsB Q q c)

/-- `ê·Q = Q·d − b`. -/
noncomputable def hsE (P Q q : ℕ) (c : ℤ) : ℤ := Q * hsD P Q (hsB Q q c) - hsB Q q c

/-- [HS20, Eq. (24)]: `q·c = Q·a + b`. -/
lemma hsB_eq (Q q : ℕ) (c : ℤ) : (q : ℤ) * c = Q * hsA Q q c + hsB Q q c := by
  rw [hsB]; ring

/-- `Q·c' = q·c + (Q·d − b)`. -/
lemma hsC_mul (P Q q : ℕ) (c : ℤ) : (Q : ℤ) * hsC P Q q c = q * c + hsE P Q q c := by
  rw [hsC, hsE, hsB]; ring

/-- `b ∈ [−Q/2, Q/2]`. -/
lemma two_mul_abs_hsB_le {Q : ℕ} (hQ : 0 < Q) (q : ℕ) (c : ℤ) : 2 * |hsB Q q c| ≤ Q := by
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  have h := abs_sub_round ((q : ℚ) * c / Q)
  have e : ((hsB Q q c : ℤ) : ℚ) = Q * ((q : ℚ) * c / Q - round ((q : ℚ) * c / Q)) := by
    rw [hsB, hsA]; push_cast; field_simp
  have h2 : 2 * |((hsB Q q c : ℤ) : ℚ)| ≤ Q := by
    rw [e, abs_mul, abs_of_pos hQ']
    nlinarith
  exact_mod_cast h2

lemma two_mul_abs_le {x B : ℤ} (h1 : -B ≤ 2 * x) (h2 : 2 * x ≤ B) : 2 * |x| ≤ B := by
  rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- `Q·d ≡ b (mod P)`. -/
lemma hsD_dvd {P Q : ℕ} (hPQ : Nat.Coprime Q P) (b : ℤ) : (P : ℤ) ∣ Q * hsD P Q b - b := by
  set r := centered ((b : ZMod P) * (Q : ZMod P)⁻¹) with hr
  have hr' : (P : ℤ) ∣ Q * r - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr, centered_cast, mul_comm (b : ZMod P), ← mul_assoc, ZMod.coe_mul_inv_eq_one Q hPQ,
      one_mul, sub_self]
  simp only [hsD, ← hr]
  split_ifs with h
  · have : (Q : ℤ) * -r - b = (Q * r - b) - Q * (2 * r) := by ring
    rw [this, h.1]
    exact dvd_sub hr' (dvd_mul_left _ _)
  · exact hr'

/-- `d ∈ [−P/2, P/2]`. -/
lemma two_mul_abs_hsD_le {P : ℕ} [NeZero P] (Q : ℕ) (b : ℤ) : 2 * |hsD P Q b| ≤ P := by
  have h := centered_mul_two_mem_Ioc ((b : ZMod P) * (Q : ZMod P)⁻¹)
  simp only [hsD]
  split_ifs <;> refine two_mul_abs_le ?_ ?_ <;> linarith [h.1, h.2]

/-- **Lemma** ([HS20, §4.1.2]). If `b ∈ [−Q/2, Q/2]`, then `|Q·d − b| ≤ Q·P/2`: each coefficient of
`ê = d − b/Q` lies in `[−P/2, P/2]`. -/
lemma two_mul_abs_hsD_sub_le {P Q : ℕ} [NeZero P] (hQ : 0 < Q) {b : ℤ} (hb : 2 * |b| ≤ Q) :
    2 * |(Q : ℤ) * hsD P Q b - b| ≤ Q * P := by
  set r := centered ((b : ZMod P) * (Q : ZMod P)⁻¹) with hr
  have h := centered_mul_two_mem_Ioc ((b : ZMod P) * (Q : ZMod P)⁻¹)
  rw [← hr] at h
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hb1 := neg_abs_le b
  have hb2 := le_abs_self b
  have hP : (1 : ℤ) ≤ P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne P)
  simp only [hsD, ← hr]
  split_ifs with ht
  · -- tie with `b < 0`: `d = −P/2`
    obtain ⟨h2r, hbneg⟩ := ht
    rw [abs_of_neg hbneg] at hb
    have hQr : (Q : ℤ) * (2 * r) = Q * P := by rw [h2r]
    have hQP : (Q : ℤ) ≤ Q * P := le_mul_of_one_le_right hQ'.le hP
    refine two_mul_abs_le ?_ ?_ <;> linarith
  · by_cases h2 : 2 * r = P
    · -- tie with `b ≥ 0`: `d = P/2`
      have hb0 : 0 ≤ b := by
        by_contra hneg
        exact ht ⟨h2, lt_of_not_ge hneg⟩
      rw [abs_of_nonneg hb0] at hb
      have hQr : (Q : ℤ) * (2 * r) = Q * P := by rw [h2]
      have hQP : (Q : ℤ) ≤ Q * P := le_mul_of_one_le_right hQ'.le hP
      refine two_mul_abs_le ?_ ?_ <;> linarith
    · -- no tie: `2|r| ≤ P − 1`
      have hlt : r * 2 < P := lt_of_le_of_ne h.2 (by omega)
      refine two_mul_abs_le ?_ ?_ <;> nlinarith [h.1]

/-- **Lemma** ([HS20, §4.1.2]). `|Q·d − b| ≤ Q·P/2` for the `b` of `hsB`. -/
lemma two_mul_abs_hsE_le {P Q : ℕ} [NeZero P] (hQ : 0 < Q) (q : ℕ) (c : ℤ) :
    2 * |hsE P Q q c| ≤ Q * P :=
  two_mul_abs_hsD_sub_le hQ (two_mul_abs_hsB_le hQ q c)

/-- [HS20, Eq. (25)]: `P ∣ Q·d − b`. -/
lemma hsE_dvd {P Q : ℕ} (hPQ : Nat.Coprime Q P) (q : ℕ) (c : ℤ) : (P : ℤ) ∣ hsE P Q q c :=
  hsD_dvd hPQ _

end FheSchemes.ModSwitch.HS20
