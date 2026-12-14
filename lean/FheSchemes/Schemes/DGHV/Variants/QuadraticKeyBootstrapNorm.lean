/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyBootstrap
import FheSchemes.Common.MvPolyBound
import FheSchemes.Common.GradeSchoolBound

/-!
# Theorem 5.1 of CMNT11: the size of the decryption circuit ([CMNT11, §5.2])

The proof of [CMNT11, Theorem 5.1] states that `m` "is a polynomial `f` of the ciphertext bits
and the secret key satisfying `d = deg f = 2^{n+1}` and `‖f‖₁ ≤ 2Θ`", and uses this with
Remark 3.3 to conclude permittedness. Remark 3.3 is about the integer arithmetic circuit, so
`f` is the grade-school circuit over `ℤ` (`decPolyZ`; it reduces to `decPoly` mod 2).

* `map_decPolyZ`: `decPolyZ` mod 2 is `decPoly`.
* `eval_le_l1_ones`: `|f(1,…,1)| ≤ ‖f‖₁`.
* `paper_norm_bound_false` (**finding**): for `Θ = 8`, `n = 1`, `f(1,…,1) = 367 > 2Θ = 16`, so
  the paper's bound `‖f‖₁ ≤ 2Θ` fails. (Already `W_1` of the last column is `e_2` of `Θ` bits,
  with `C(Θ, 2)` monomials.)
* `evalBound_decPolyZ`: the correct bound `|f(x)| ≤ 3(Θ+n+1)^{2^{n+2}}·B^{2^{n+2}}` for inputs
  of size `≤ B` (from `Common/GradeSchoolBound`), i.e. `log ‖f‖₁` is replaced by about
  `d·log(Θ + n + 1)`.
* `theorem_5_1`: the augmented decryption circuits `dAddZ`, `dMulZ` are permitted when
  `decL²·(τ·2^{ρ'+2})^{2^{n+3}} ≤ 2^{η−3−n_λ}`; `theorem_5_1_cond` turns this into
  `η ≥ 2^{n+3}(ρ' + 2 + log τ) + 2^{n+3}·log(Θ+n+1) + 7 + n_λ`, and `theorem_5_1_params` shows
  that with `log(Θ+n+1) ≤ ρ'` the condition `η ≥ 2^{n+3}(2ρ' + 2 + log τ) + 7 + n_λ` suffices,
  so the paper's choice `η ≥ ρ'·Θ(λ log² λ)` still works.
-/
open MvPolynomial FheSchemes.GradeSchool FheSchemes.MvPoly

namespace FheSchemes.DGHV.CMNT11
variable {Θ : ℕ}

/-- `a_{k,c} = s_k·z_{k,c}` over `ℤ`. -/
noncomputable def aPolyZ (k : Fin Θ) (c : ℕ) : MvPolynomial (DecVar Θ) ℤ :=
  X (some (.inl k)) * X (some (.inr (k, c)))

/-- The grade-school decryption circuit of [CMNT11, §5.2] over `ℤ`. -/
noncomputable def decPolyZ (n : ℕ) : MvPolynomial (DecVar Θ) ℤ :=
  X none + out aPolyZ (n + 1) + out aPolyZ n

theorem map_decPolyZ (n : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod 2)) (decPolyZ (Θ := Θ) n) = decPoly n := by
  have ha : (fun k c => MvPolynomial.map (Int.castRingHom (ZMod 2)) (aPolyZ (Θ := Θ) k c)) = aPoly := by
    funext k c; simp [aPolyZ, aPoly]
  simp only [decPolyZ, decPoly, map_add, map_X]
  rw [map_out, map_out, ha]

lemma eval_one_decPolyZ (n : ℕ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (decPolyZ (Θ := Θ) n) =
      1 + out (Θ := Θ) (fun _ _ => (1 : ℤ)) (n + 1) + out (Θ := Θ) (fun _ _ => 1) n := by
  have ha : (fun k c => MvPolynomial.eval (fun _ => (1 : ℤ)) (aPolyZ (Θ := Θ) k c)) = fun _ _ => 1 := by
    funext k c; simp [aPolyZ]
  simp only [decPolyZ, map_add, eval_X]
  rw [map_out, map_out, ha]

theorem eval_le_l1_ones {σ : Type*} (f : MvPolynomial σ ℤ) : |MvPolynomial.eval (fun _ => (1 : ℤ)) f| ≤ l1 f := by
  have h := abs_eval_le f (fun _ => (1 : ℤ)) (B := 1) le_rfl (by simp)
  rw [one_pow, mul_one] at h
  exact_mod_cast h

/-- **Finding** ([CMNT11, §5.2, proof of Theorem 5.1]): `‖f‖₁ ≤ 2Θ` fails for `Θ = 8`, `n = 1`. -/
theorem paper_norm_bound_false : ¬ (l1 (decPolyZ (Θ := 8) 1) ≤ 2 * 8) := by
  intro h
  have h1 := eval_le_l1_ones (decPolyZ (Θ := 8) 1)
  have h2 : out (Θ := 8) (fun _ _ => (1 : ℤ)) 2 = 330 := by decide
  have h3 : out (Θ := 8) (fun _ _ => (1 : ℤ)) 1 = 36 := by decide
  rw [eval_one_decPolyZ, h2, h3] at h1
  norm_num at h1
  omega

/-! ### A correct bound and Theorem 5.1 -/

lemma evalBound_aPolyZ (k : Fin Θ) (c : ℕ) : EvalBound (aPolyZ k c) 1 2 := by
  unfold aPolyZ
  simpa using (evalBound_X (some (.inl k) : DecVar Θ)).mul (evalBound_X (some (.inr (k, c))))

/-- The bound `3·(Θ + n + 1)^{2^{n+2}}` replacing the paper's `‖f‖₁ ≤ 2Θ`. -/
noncomputable def decL (Θ n : ℕ) : ℝ := 3 * ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2)

lemma two_le_decL (hΘ : 1 ≤ Θ) (n : ℕ) : 2 ≤ decL Θ n := by
  have : (1 : ℝ) ≤ ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ Θ + n + 1 by omega))
  unfold decL; linarith

/-- **The decryption circuit over `ℤ` is bounded by `(decL Θ n, 2^{n+2})`.** -/
theorem evalBound_decPolyZ (hΘ : 1 ≤ Θ) (n : ℕ) :
    EvalBound (decPolyZ (Θ := Θ) n) (decL Θ n) (2 ^ (n + 2)) := by
  have h1 := evalBound_out aPolyZ hΘ evalBound_aPolyZ (n + 1)
  have h0 := evalBound_out aPolyZ hΘ evalBound_aPolyZ n
  have hX := evalBound_X (σ := DecVar Θ) none
  have hb : (1 : ℝ) ≤ ((Θ + n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Θ + n + 1 by omega)
  refine ((hX.add h1).add h0).mono ?_ ?_
  · have e1 : ((Θ + (n + 1) : ℕ) : ℝ) ^ (2 ^ (n + 1 + 1) - 1) ≤
        ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2) := by
      rw [show Θ + (n + 1) = Θ + n + 1 by omega]
      exact pow_le_pow_right₀ hb (Nat.sub_le _ _)
    have hp : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e0 : ((Θ + n : ℕ) : ℝ) ^ (2 ^ (n + 1) - 1) ≤ ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2) := by
      calc ((Θ + n : ℕ) : ℝ) ^ (2 ^ (n + 1) - 1) ≤ ((Θ + n + 1 : ℕ) : ℝ) ^ (2 ^ (n + 1) - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show Θ + n ≤ Θ + n + 1 by omega)) _
        _ ≤ ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2) := pow_le_pow_right₀ hb ((Nat.sub_le _ _).trans hp)
    have e2 : (1 : ℝ) ≤ ((Θ + n + 1 : ℕ) : ℝ) ^ 2 ^ (n + 2) := one_le_pow₀ hb
    unfold decL; linarith
  · have h3 : 2 ^ (n + 1) * 2 = 2 ^ (n + 2) := by ring
    have h4 : 2 ^ n * 2 ≤ 2 ^ (n + 2) :=
      calc 2 ^ n * 2 = 2 ^ (n + 1) := (pow_succ 2 n).symm
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    simp only [max_le_iff]; omega

/-- The augmented decryption circuits ([CMNT11, §5.2]; [DGHV10, Def. 2.5]): two decryptions,
on disjoint variables, added or multiplied. -/
noncomputable def dAddZ (n : ℕ) : MvPolynomial (DecVar Θ ⊕ DecVar Θ) ℤ :=
  rename Sum.inl (decPolyZ n) + rename Sum.inr (decPolyZ n)

noncomputable def dMulZ (n : ℕ) : MvPolynomial (DecVar Θ ⊕ DecVar Θ) ℤ :=
  rename Sum.inl (decPolyZ n) * rename Sum.inr (decPolyZ n)

lemma evalBound_dAddZ (hΘ : 1 ≤ Θ) (n : ℕ) :
    EvalBound (dAddZ (Θ := Θ) n) (decL Θ n ^ 2) (2 ^ (n + 3)) := by
  have h := ((evalBound_decPolyZ hΘ n).rename Sum.inl).add ((evalBound_decPolyZ hΘ n).rename Sum.inr)
  have hL := two_le_decL hΘ n
  exact h.mono (by nlinarith) (by rw [max_self]; exact Nat.pow_le_pow_right (by norm_num) (by omega))

lemma evalBound_dMulZ (hΘ : 1 ≤ Θ) (n : ℕ) :
    EvalBound (dMulZ (Θ := Θ) n) (decL Θ n ^ 2) (2 ^ (n + 3)) := by
  have h := ((evalBound_decPolyZ hΘ n).rename Sum.inl).mul ((evalBound_decPolyZ hΘ n).rename Sum.inr)
  exact h.mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- **Theorem 5.1** ([CMNT11, §5.2]), with the bound `decL` in place of the paper's
`‖f‖₁ ≤ 2Θ`: if `decL² · (τ·2^{ρ'+2})^{2^{n+3}} ≤ 2^{η−3−n_λ}`, both augmented decryption
circuits are permitted. (`decPolyZ` mod 2 is `decPoly`, which computes the squashed
decryption: `map_decPolyZ`, `eval_decPoly_expand`.) -/
theorem theorem_5_1 {ρ' η τ lam : ℕ} (hΘ : 1 ≤ Θ) (hτ : 1 ≤ τ) (n : ℕ)
    (hc : decL Θ n ^ 2 * ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ 2 ^ (n + 3) ≤
      (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam)) :
    PermittedQ ρ' η τ lam (dAddZ (Θ := Θ) n) ∧ PermittedQ ρ' η τ lam (dMulZ (Θ := Θ) n) := by
  have hL : (1 : ℝ) ≤ decL Θ n ^ 2 := by nlinarith [two_le_decL hΘ n]
  exact ⟨permittedQ_of_evalBound hτ (evalBound_dAddZ hΘ n) hL hc,
    permittedQ_of_evalBound hτ (evalBound_dMulZ hΘ n) hL hc⟩

/-- **The parameter condition of Theorem 5.1 in bits.** With `τ ≤ 2^{t₁}` and
`Θ + n + 1 ≤ 2^{t₂}`, it holds once
`η ≥ 2^{n+3}·(ρ' + 2 + t₁) + 2^{n+3}·t₂ + 7 + n_λ`. Compared with the paper's Remark 3.3 use
(`d·(ρ' + 2 + log τ) + log ‖f‖₁ + 3 + n_λ ≤ η` with `log ‖f‖₁ ≤ log 2Θ`), the extra term is
`d·log(Θ + n + 1)`. -/
theorem theorem_5_1_cond {ρ' η τ lam t₁ t₂ : ℕ} (n : ℕ) (hτ2 : τ ≤ 2 ^ t₁)
    (hΘ2 : Θ + n + 1 ≤ 2 ^ t₂)
    (hη : 2 ^ (n + 3) * (ρ' + 2 + t₁) + 2 ^ (n + 3) * t₂ + 7 + nLam lam ≤ η) :
    decL Θ n ^ 2 * ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ 2 ^ (n + 3) ≤
      (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam) := by
  set D := 2 ^ (n + 3)
  have hD : 2 ^ (n + 2) * 2 = D := by simp only [D]; ring
  have h1 : decL Θ n ^ 2 ≤ (2 : ℝ) ^ (4 + t₂ * D) := by
    have hb : ((Θ + n + 1 : ℕ) : ℝ) ≤ 2 ^ t₂ := by exact_mod_cast hΘ2
    calc decL Θ n ^ 2 = 9 * ((Θ + n + 1 : ℕ) : ℝ) ^ D := by
          rw [decL, mul_pow, ← pow_mul, hD]; norm_num
      _ ≤ 16 * ((2 : ℝ) ^ t₂) ^ D := by gcongr; norm_num
      _ = (2 : ℝ) ^ (4 + t₂ * D) := by rw [pow_add, ← pow_mul]; norm_num
  have h2 : ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ D ≤ (2 : ℝ) ^ ((ρ' + 2 + t₁) * D) := by
    have hb : (τ : ℝ) ≤ 2 ^ t₁ := by exact_mod_cast hτ2
    calc ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ D ≤ ((2 : ℝ) ^ t₁ * 2 ^ (ρ' + 2)) ^ D := by gcongr
      _ = (2 : ℝ) ^ ((ρ' + 2 + t₁) * D) := by rw [← pow_add, ← pow_mul, add_comm t₁]
  calc decL Θ n ^ 2 * ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ D
      ≤ (2 : ℝ) ^ (4 + t₂ * D) * (2 : ℝ) ^ ((ρ' + 2 + t₁) * D) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (((4 + t₂ * D + (ρ' + 2 + t₁) * D : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, ← pow_add]
    _ ≤ (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : 4 + t₂ * D + (ρ' + 2 + t₁) * D + 3 + nLam lam ≤ η := by
          simp only [D] at *; nlinarith
        have h' : ((4 + t₂ * D + (ρ' + 2 + t₁) * D + 3 + nLam lam : ℕ) : ℝ) ≤ η := by
          exact_mod_cast this
        push_cast at h' ⊢; linarith

/-- **Theorem 5.1 with the §3.2 parameters** ([CMNT11, §3.2, §5.2]). If moreover
`log(Θ + n + 1) ≤ ρ'` (so `t₂ ≤ ρ'`), the condition is implied by
`η ≥ 2^{n+3}·(2ρ' + 2 + t₁) + 7 + n_λ`: the extra term costs at most a factor 2 on the
`d·ρ'` term, which the paper's `η ≥ ρ'·Θ(λ log² λ)` (with `d = O(λ)`) absorbs. -/
theorem theorem_5_1_params {ρ' η τ lam t₁ t₂ : ℕ} (hΘ : 1 ≤ Θ) (hτ : 1 ≤ τ) (n : ℕ)
    (hτ2 : τ ≤ 2 ^ t₁) (hΘ2 : Θ + n + 1 ≤ 2 ^ t₂) (ht : t₂ ≤ ρ')
    (hη : 2 ^ (n + 3) * (2 * ρ' + 2 + t₁) + 7 + nLam lam ≤ η) :
    PermittedQ ρ' η τ lam (dAddZ (Θ := Θ) n) ∧ PermittedQ ρ' η τ lam (dMulZ (Θ := Θ) n) := by
  refine theorem_5_1 hΘ hτ n (theorem_5_1_cond n hτ2 hΘ2 ?_)
  have : 2 ^ (n + 3) * t₂ ≤ 2 ^ (n + 3) * ρ' := Nat.mul_le_mul_left _ ht
  nlinarith

end FheSchemes.DGHV.CMNT11
