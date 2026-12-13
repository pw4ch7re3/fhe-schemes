/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CanonicalEmbeddingReal
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Inverting the canonical embedding of `ℝ[X]/(X^N + 1)` ([CKKS17, §2.2, §3.2])

[CKKS17, §3.2]: "the image of canonical embedding map is the subring
`H = {(z_j) : z_j = conj(z_{-j})}`", and the encoding uses `σ⁻¹`. For `X^N + 1` the roots
`ζ_j = exp(iπ(2j+1)/N)` satisfy `conj ζ_j = ζ_{N-1-j}` (`conj_root`) and the orthogonality
relations (`sum_root_pow_mul_conj_pow`, `sum_pow_root_mul_conj`), which give

* `coeff_eq_sum` : `N·a_i = Σ_j σ_j(a)·conj(ζ_j)^i`, hence `|a_i| ≤ ‖a‖^can_∞`
  (`abs_coeff_le_canNormR`);
* `invEmbedR` and `embedR_invEmbedR` : every `w ∈ H` is `σ(a)` for the real polynomial
  `a_l = N⁻¹·Σ_j w_j·conj(ζ_j)^l`, i.e. `σ : S → H` is onto ([CKKS17, §3.2]: "the
  encoding/decoding algorithms are isometric ring isomorphisms between `(S, ‖·‖^can_∞)` and
  `(ℂ^{N/2}, ‖·‖_∞)`").
-/

namespace FheSchemes.Canonical

open NegacyclicRing Complex

variable {N : ℕ} [NeZero N]

/-- Geometric sum of the `N`-th root of unity `exp(2πi d/N)`, `|d| < N`. -/
lemma sum_exp_pow (d : ℤ) (hd : |d| < N) :
    ∑ l ∈ Finset.range N, exp (2 * Real.pi * I * d / N) ^ l = if d = 0 then (N : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  split_ifs with h0
  · subst h0; simp
  · have hpow : exp (2 * Real.pi * I * d / N) ^ N = 1 := by
      rw [← exp_nat_mul]
      have : (N : ℂ) * (2 * Real.pi * I * d / N) = (d : ℂ) * (2 * Real.pi * I) := by
        field_simp
      rw [this, exp_int_mul_two_pi_mul_I]
    have hne : exp (2 * Real.pi * I * d / N) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hdn : (d : ℂ) * (2 * Real.pi * I) = (n * N : ℂ) * (2 * Real.pi * I) := by
        calc (d : ℂ) * (2 * Real.pi * I) = N * (2 * Real.pi * I * d / N) := by field_simp
          _ = N * (n * (2 * Real.pi * I)) := by rw [hn]
          _ = (n * N : ℂ) * (2 * Real.pi * I) := by ring
      have hdn' : d = n * N := by exact_mod_cast mul_right_cancel₀ hpi hdn
      have : n = 0 := by
        by_contra hn0
        have : (N : ℤ) ≤ |d| := by
          rw [hdn', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)]
          exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hn0)
        omega
      exact h0 (by simp [hdn', this])
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

lemma conj_root (j : Fin N) : (starRingEnd ℂ) (root N j) = root N j.rev := by
  rw [root, root, ← exp_conj]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have : (starRingEnd ℂ) (((Real.pi * (2 * j + 1) / N : ℝ) : ℂ) * I)
      = (((Real.pi * (2 * (j.rev : ℕ) + 1) / N : ℝ) : ℂ) * I) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [map_mul, conj_ofReal, conj_I, Fin.val_rev]
    have hj : (j : ℕ) + 1 ≤ N := j.isLt
    push_cast [Nat.cast_sub hj]
    field_simp
    ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

omit [NeZero N] in
lemma root_pow_mul_conj_pow (j : Fin N) (l i : ℕ) :
    root N j ^ l * (starRingEnd ℂ) (root N j) ^ i
      = exp (Real.pi * I * ((l : ℤ) - i : ℤ) / N)
        * exp (2 * Real.pi * I * ((l : ℤ) - i : ℤ) / N) ^ (j : ℕ) := by
  rw [root, ← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  rw [map_mul, conj_ofReal, conj_I]
  push_cast
  ring

/-- **Theorem** (orthogonality over the roots). For `l, i < N`,
`Σ_j ζ_j^l·conj(ζ_j)^i = N·[l = i]`. -/
theorem sum_root_pow_mul_conj_pow {l i : ℕ} (hl : l < N) (hi : i < N) :
    ∑ j : Fin N, root N j ^ l * (starRingEnd ℂ) (root N j) ^ i = if l = i then (N : ℂ) else 0 := by
  simp_rw [root_pow_mul_conj_pow]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j => exp (2 * Real.pi * I * ((l : ℤ) - i : ℤ) / N) ^ j) N,
    sum_exp_pow _ (by rw [abs_lt]; omega)]
  by_cases h : l = i
  · subst h; simp
  · have : ((l : ℤ) - i) ≠ 0 := by omega
    simp [h, this]

/-- **Theorem** (orthogonality over the exponents). `Σ_{l<N} (ζ_k·conj ζ_j)^l = N·[k = j]`. -/
theorem sum_pow_root_mul_conj (j k : Fin N) :
    ∑ l ∈ Finset.range N, (root N k * (starRingEnd ℂ) (root N j)) ^ l
      = if k = j then (N : ℂ) else 0 := by
  have : root N k * (starRingEnd ℂ) (root N j)
      = exp (2 * Real.pi * I * (((k : ℕ) : ℤ) - (j : ℕ) : ℤ) / N) := by
    simp only [root]
    rw [← exp_conj, ← exp_add]
    congr 1
    rw [map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  rw [this, sum_exp_pow _ (by rw [abs_lt]; omega)]
  by_cases h : k = j
  · subst h; simp
  · have : (((k : ℕ) : ℤ) - (j : ℕ)) ≠ 0 := by
      intro h'; exact h (Fin.ext (by omega))
    simp [h, this]

/-- **Theorem** (coefficients from the embedding). `N·a_i = Σ_j σ_j(a)·conj(ζ_j)^i`. -/
theorem coeff_eq_sum (c : Fin N → ℝ) (i : Fin N) :
    (N : ℂ) * (c i : ℂ)
      = ∑ j : Fin N, embedR j (ofCoeffs c) * (starRingEnd ℂ) (root N j) ^ (i : ℕ) := by
  simp_rw [embedR_ofCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [sum_root_pow_mul_conj_pow i.isLt i.isLt, mul_comm]; simp
  · intro b _ hb
    rw [sum_root_pow_mul_conj_pow b.isLt i.isLt]
    have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- **Theorem.** `|a_i| ≤ ‖a‖^can_∞`. -/
theorem abs_coeff_le_canNormR (x : NegacyclicRing ℝ N) (i : Fin N) :
    |coeff x i| ≤ canNormR x := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨c, rfl⟩ : ∃ c, x = ofCoeffs c := ⟨_, (ofCoeffs_coeff x).symm⟩
  rw [coeff_ofCoeffs]
  have h := congrArg norm (coeff_eq_sum c i)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
  have : (N : ℝ) * |c i| ≤ N * canNormR (ofCoeffs c) := by
    rw [h]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin N, ‖embedR j (ofCoeffs c) * (starRingEnd ℂ) (root N j) ^ (i : ℕ)‖
        ≤ ∑ _j : Fin N, canNormR (ofCoeffs c) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, norm_pow, RCLike.norm_conj, norm_root, one_pow, mul_one]
          exact norm_embedR_le (ofCoeffs c) j
      _ = N * canNormR (ofCoeffs c) := by simp
  exact le_of_mul_le_mul_left this hN

/-- **Definition** (`σ⁻¹`). `a_l = Re(N⁻¹·Σ_j w_j·conj(ζ_j)^l)`. -/
noncomputable def invEmbedR (w : Fin N → ℂ) : NegacyclicRing ℝ N :=
  ofCoeffs fun l => ((N : ℂ)⁻¹ * ∑ j : Fin N, w j * (starRingEnd ℂ) (root N j) ^ (l : ℕ)).re

/-- **Theorem** (`σ` is onto `H`, [CKKS17, §3.2]). If `w_{N-1-j} = conj(w_j)` then
`σ(σ⁻¹(w)) = w`. -/
theorem embedR_invEmbedR {w : Fin N → ℂ} (hw : ∀ j, w j.rev = (starRingEnd ℂ) (w j))
    (k : Fin N) : embedR k (invEmbedR w) = w k := by
  have hreal : ∀ l : ℕ, (((N : ℂ)⁻¹ * ∑ j : Fin N, w j * (starRingEnd ℂ) (root N j) ^ l).re : ℂ)
      = (N : ℂ)⁻¹ * ∑ j : Fin N, w j * (starRingEnd ℂ) (root N j) ^ l := by
    intro l
    refine Complex.conj_eq_iff_re.1 ?_
    rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.revPerm_apply, map_mul, map_pow, hw, conj_root, Complex.conj_conj, Fin.rev_rev]
  rw [invEmbedR, embedR_ofCoeffs]
  simp_rw [hreal]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have step : ∀ i : Fin N, (N : ℂ)⁻¹ * (∑ j : Fin N, w j * (starRingEnd ℂ) (root N j) ^ (i : ℕ))
      * root N k ^ (i : ℕ)
      = ∑ j : Fin N, (N : ℂ)⁻¹ * w j * (root N k * (starRingEnd ℂ) (root N j)) ^ (i : ℕ) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [step]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => by
    rw [Fin.sum_univ_eq_sum_range (fun i => (root N k * (starRingEnd ℂ) (root N j)) ^ i) N,
      sum_pow_root_mul_conj]).trans ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]; field_simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end FheSchemes.Canonical
