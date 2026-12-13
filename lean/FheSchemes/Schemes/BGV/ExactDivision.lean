/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Correctness

/-!
# BGV: exact division by `p^{r₁}` ([GV23, §2.3])

[GV23, §2.3]: "Given a plaintext modulus `p^{r₁+r₂}` and an encryption of `p^{r₁}m`, we perform
exact division to compute an encryption of `m` under plaintext modulus `p^{r₂}`. … for BGV, the
complexity is similar to multiplication by a constant. This operation does not add noise."

For BGV this is multiplication of both components by `p^{−r₁} mod Q` (`gcd(p, Q) = 1`).

* `scalePow r₁ m ∈ R_{p^{r₁+r₂}}`: the plaintext `p^{r₁}m` for `m ∈ R_{p^{r₂}}`;
  `centered_scalePow`: `[p^{r₁}m]_{p^{r₁+r₂}} = p^{r₁}[m]_{p^{r₂}}` for odd `p`.
* `exactDiv`, `exactDiv_encrypts` (**[GV23, §2.3]**): same noise bound `B`.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing

variable {Q N : ℕ} [NeZero N]

/-- **Definition.** `p^{r₁}·m ∈ R_{p^{r₁+r₂}}` for `m ∈ R_{p^{r₂}}`, via the centered lift. -/
noncomputable def scalePow (p r₁ r₂ : ℕ) (m : Rq (p ^ r₂) N) : Rq (p ^ (r₁ + r₂)) N :=
  ofCoeffs fun i => (((p : ℤ) ^ r₁ * centered (coeff m i) : ℤ) : ZMod (p ^ (r₁ + r₂)))

/-- `[p^{r₁}m]_{p^{r₁+r₂}} = p^{r₁}[m]_{p^{r₂}}` coefficientwise, for odd `p`. -/
lemma centered_scalePow {p : ℕ} (hp : Odd p) (r₁ r₂ : ℕ) (m : Rq (p ^ r₂) N) (i : Fin N) :
    centered (coeff (scalePow p r₁ r₂ m) i) = (p : ℤ) ^ r₁ * centered (coeff m i) := by
  have hp0 : 0 < p := hp.pos
  have : NeZero (p ^ r₂) := ⟨by positivity⟩
  have : NeZero (p ^ (r₁ + r₂)) := ⟨by positivity⟩
  have hnt : Nontrivial (ZMod (p ^ (r₁ + r₂))) ∨ p ^ (r₁ + r₂) = 1 := by
    rcases Nat.lt_or_ge 1 (p ^ (r₁ + r₂)) with h | h
    · exact Or.inl (ZMod.nontrivial_iff.2 h.ne')
    · exact Or.inr (le_antisymm h (Nat.one_le_iff_ne_zero.2 (by positivity)))
  rcases hnt with hnt | h1
  · rw [scalePow, coeff_ofCoeffs]
    refine centered_intCast_of_small ?_
    have hc := natAbs_centered_le (coeff m i)
    have hodd : Odd (p ^ r₂) := hp.pow
    have h2 : 2 * (centered (coeff m i)).natAbs < p ^ r₂ := by
      have := Nat.mul_div_le (p ^ r₂) 2
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [abs_mul, abs_pow, Nat.abs_cast, Int.abs_eq_natAbs, pow_add]
    have : (2 : ℤ) * (centered (coeff m i)).natAbs < (p ^ r₂ : ℕ) := by exact_mod_cast h2
    calc 2 * ((p : ℤ) ^ r₁ * ((centered (coeff m i)).natAbs : ℤ))
        = (p : ℤ) ^ r₁ * (2 * (centered (coeff m i)).natAbs) := by ring
      _ < (p : ℤ) ^ r₁ * (p ^ r₂ : ℕ) := by
          exact mul_lt_mul_of_pos_left this (by positivity)
      _ = ((p ^ r₁ * p ^ r₂ : ℕ) : ℤ) := by push_cast; ring
  · -- `p^{r₁+r₂} = 1` forces `r₁ = r₂ = 0`... or `p = 1`; then both sides are `0`.
    have hp1 : p = 1 ∨ r₁ + r₂ = 0 := by
      rcases Nat.eq_zero_or_pos (r₁ + r₂) with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.pow_eq_one.1 h1 |>.resolve_right (by omega))
    have hz : ∀ (q : ℕ) (x : ZMod q), q = 1 → centered x = 0 := by
      intro q x hq; subst hq; simp [centered, Subsingleton.elim x 0]
    have hr₂ : p ^ r₂ = 1 := by
      rcases hp1 with h | h
      · simp [h]
      · simp [show r₂ = 0 by omega]
    rw [hz _ _ h1, hz _ _ hr₂, mul_zero]

/-- **Algorithm** (exact division, [GV23, §2.3]). Multiply both components by `p^{−r₁} mod Q`. -/
noncomputable def exactDiv (p r₁ : ℕ) (ct : Ct Q N) : Ct Q N :=
  ⟨(((p ^ r₁ : ℕ) : ZMod Q)⁻¹ : ZMod Q) • ct.c0, (((p ^ r₁ : ℕ) : ZMod Q)⁻¹ : ZMod Q) • ct.c1⟩

lemma eval_exactDiv (p r₁ : ℕ) (s : Rq Q N) (ct : Ct Q N) :
    eval s (exactDiv p r₁ ct) = (((p ^ r₁ : ℕ) : ZMod Q)⁻¹ : ZMod Q) • eval s ct := by
  simp only [eval, exactDiv, smul_add, smul_mul_assoc]

/-- `[p^{r₁}m]_{p^{r₁+r₂}}` lifted to `R_Q` is `p^{r₁}·[m]_{p^{r₂}}`. -/
lemma liftCentered_scalePow [Fact (1 < Q)] {p : ℕ} (hp : Odd p) (r₁ r₂ : ℕ)
    (m : Rq (p ^ r₂) N) :
    liftCentered Q (scalePow p r₁ r₂ m) = ((p ^ r₁ : ℕ) : ZMod Q) • liftCentered Q m := by
  have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < Q).ne'
  refine coeff_injective (funext fun i => ?_)
  rw [map_smul, Pi.smul_apply, liftCentered, liftCentered, coeff_ofCoeffs, coeff_ofCoeffs,
    centered_scalePow hp, smul_eq_mul]
  push_cast; ring

/-- **Theorem** (exact division, [GV23, §2.3]). If `gcd(p^{r₁}, Q) = 1` and `ct` encrypts
`p^{r₁}m` under plaintext modulus `p^{r₁+r₂}` with noise `B`, then `exactDiv ct` encrypts `m`
under plaintext modulus `p^{r₂}` with the same noise `B` ("this operation does not add noise"). -/
theorem exactDiv_encrypts [Fact (1 < Q)] {p : ℕ} (hp : Odd p) {r₁ r₂ : ℕ}
    (hcop : (p ^ r₁).Coprime Q) {s : Rq Q N} {m : Rq (p ^ r₂) N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts (p ^ (r₁ + r₂)) s (scalePow p r₁ r₂ m) ct B) :
    Encrypts (p ^ r₂) s m (exactDiv p r₁ ct) B := by
  obtain ⟨v, hv, hvB⟩ := h
  refine ⟨v, ?_, hvB⟩
  set u : ZMod Q := ((p ^ r₁ : ℕ) : ZMod Q)⁻¹
  have hu : u * ((p ^ r₁ : ℕ) : ZMod Q) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ hcop
  have hcast : ((p ^ (r₁ + r₂) : ℕ) : Rq Q N) = ((p ^ r₁ : ℕ) : ZMod Q) • ((p ^ r₂ : ℕ) : Rq Q N) := by
    rw [Algebra.smul_def, map_natCast, ← Nat.cast_mul, ← pow_add]
  rw [eval_exactDiv, hv, liftCentered_scalePow hp, hcast, smul_mul_assoc, ← smul_add, smul_smul, hu,
    one_smul]

end FheSchemes.BGV
