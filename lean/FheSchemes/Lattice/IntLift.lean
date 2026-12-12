/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CanonicalEmbeddingReal
import FheSchemes.Common.InfNorm

/-!
# Integer lifts of `R_q` elements and scaled rounding

For `x ∈ R_q` let `[x]_q ∈ R = ℤ[X]/(X^N+1)` be the centered lift (`Canonical.liftZ`,
[CKKS17, §2.1]: "we identify `ℤ ∩ (-q/2, q/2]` as a representative of `ℤ_q`").
A congruence `a ≡ b (mod q)` in `R` is written `a = b + q·k` with `k ∈ R`.

* `map_liftZ` : `[x]_q mod q = x`;
* `exists_eq_natCast_mul` : `a mod q = 0 → a = q·k`;
* `liftZ_add`, `liftZ_mul`, `liftZ_map` : the lift commutes with `+`, `·`, reduction up to `qR`;
* `canNorm_liftZ_le` : `‖[x]_q‖^can_∞ ≤ N·q/2`;
* `roundScale r a = ⌊r·a⌉` (coefficientwise) and `map_roundScale` : `⌊r·a⌉ = r·a + τ`,
  `‖τ‖_∞ ≤ 1/2`, hence `‖τ‖^can_∞ ≤ N/2`. This is the rounding of [CKKS17, §3.3] (`RS`) and
  [CKKS17, §3.4] (`P⁻¹·d₂·evk`).
-/

namespace FheSchemes.IntLift

open NegacyclicRing Canonical

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

variable {q : ℕ}

lemma coeff_liftZ (x : Rq q N) (i : Fin N) : coeff (liftZ x) i = centered (coeff x i) := by
  rw [liftZ, coeff_ofCoeffs]

theorem map_liftZ [Fact (1 < q)] (x : Rq q N) : (π q) (liftZ x) = x := by
  refine ext_coeff fun i => ?_
  rw [coeff_map, coeff_liftZ, eq_intCast, centered_cast]

theorem exists_eq_natCast_mul [Fact (1 < q)] (x : NegacyclicRing ℤ N) (h : (π q) x = 0) :
    ∃ y : NegacyclicRing ℤ N, x = (q : NegacyclicRing ℤ N) * y := by
  have hd : ∀ i, (q : ℤ) ∣ coeff x i := fun i => by
    have := congrArg (fun z => coeff z i) h
    simp only [coeff_map, eq_intCast, map_zero, Pi.zero_apply] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 this
  refine ⟨ofCoeffs fun i => coeff x i / q, ext_coeff fun i => ?_⟩
  rw [NegacyclicRing.coeff_natCast_mul, coeff_ofCoeffs]
  exact (Int.mul_ediv_cancel' (hd i)).symm

theorem liftZ_map [Fact (1 < q)] (x : NegacyclicRing ℤ N) :
    ∃ k, liftZ ((π q) x) = x + (q : NegacyclicRing ℤ N) * k := by
  obtain ⟨k, hk⟩ := exists_eq_natCast_mul (q := q) (liftZ ((π q) x) - x)
    (by rw [map_sub, map_liftZ, sub_self])
  exact ⟨k, by linear_combination hk⟩

theorem liftZ_add [Fact (1 < q)] (x y : Rq q N) :
    ∃ k, liftZ (x + y) = liftZ x + liftZ y + (q : NegacyclicRing ℤ N) * k := by
  obtain ⟨k, hk⟩ := exists_eq_natCast_mul (q := q) (liftZ (x + y) - (liftZ x + liftZ y))
    (by rw [map_sub, map_add, map_liftZ, map_liftZ, map_liftZ, sub_self])
  exact ⟨k, by linear_combination hk⟩

theorem liftZ_mul [Fact (1 < q)] (x y : Rq q N) :
    ∃ k, liftZ (x * y) = liftZ x * liftZ y + (q : NegacyclicRing ℤ N) * k := by
  obtain ⟨k, hk⟩ := exists_eq_natCast_mul (q := q) (liftZ (x * y) - liftZ x * liftZ y)
    (by rw [map_sub, map_mul, map_liftZ, map_liftZ, map_liftZ, sub_self])
  exact ⟨k, by linear_combination hk⟩

/-- **Theorem.** `‖[x]_q‖^can_∞ ≤ N·q/2`. -/
theorem canNorm_liftZ_le [NeZero q] (x : Rq q N) : canNorm (liftZ x) ≤ N * ((q : ℝ) / 2) := by
  rw [← canNormR_map]
  refine canNormR_le_of_coeff fun i => ?_
  rw [coeff_map, coeff_liftZ, eq_intCast, ← Int.cast_abs]
  have h := natAbs_centered_le (coeff x i)
  have h2 : 2 * |centered (coeff x i)| ≤ q := by rw [Int.abs_eq_natAbs]; omega
  have : (2 : ℝ) * ((|centered (coeff x i)| : ℤ) : ℝ) ≤ q := by exact_mod_cast h2
  linarith

/-- **Algorithm** (scaled rounding of one integer, `z ↦ ⌊r·z⌉`). -/
noncomputable def roundMulInt (r : ℝ) (z : ℤ) : ℤ := round (r * (z : ℝ))

/-- **Algorithm** (scaled rounding `⌊r·a⌉ ∈ R` of `a ∈ R`, coefficientwise). -/
noncomputable def roundScale (r : ℝ) (a : NegacyclicRing ℤ N) : NegacyclicRing ℤ N :=
  ofCoeffs fun i => roundMulInt r (coeff a i)

/-- **Theorem.** `⌊r·a⌉ = r·a + τ` with every `|τ_i| ≤ 1/2`, so `‖τ‖^can_∞ ≤ N/2`. -/
theorem map_roundScale (r : ℝ) (a : NegacyclicRing ℤ N) :
    ∃ τ, ι (roundScale r a) = algebraMap ℝ _ r * ι a + τ ∧ canNormR τ ≤ N * (1 / 2) := by
  refine ⟨ι (roundScale r a) - algebraMap ℝ _ r * ι a, by ring, canNormR_le_of_coeff fun i => ?_⟩
  rw [map_sub, Pi.sub_apply, coeff_algebraMap_mul, coeff_map, coeff_map, roundScale,
    coeff_ofCoeffs, eq_intCast, eq_intCast, roundMulInt]
  generalize coeff a i = z
  have := abs_sub_round (r * (Int.cast z : ℝ))
  rw [abs_sub_comm] at this
  exact this

end FheSchemes.IntLift
