/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyBootstrap
import FheSchemes.Common.MvPolyBound

/-!
# The `ℓ1` norm of the CMNT11 decryption polynomial ([CMNT11, §5.2, proof of Theorem 5.1])

The proof of [CMNT11, Theorem 5.1] states that `m` "is a polynomial `f` of the ciphertext bits
and the secret key satisfying `d = deg f = 2^{n+1}` and `‖f‖₁ ≤ 2Θ`", and uses this with
Remark 3.3 to conclude permittedness. Remark 3.3 is about the integer arithmetic circuit, so
`f` is the same grade-school circuit over `ℤ` (`decPolyZ`; it reduces to `decPoly` mod 2).

* `map_decPolyZ`: `decPolyZ` mod 2 is `decPoly`.
* `eval_le_l1_ones`: `|f(1,…,1)| ≤ ‖f‖₁`.
* `paper_norm_bound_false`: for `Θ = 8`, `n = 1`, `f(1,…,1) = 367 > 2Θ = 16`, so the paper's
  bound `‖f‖₁ ≤ 2Θ` fails. (Already `W_1` of the last column is `e_2` of `Θ` bits, with
  `C(Θ, 2)` monomials.)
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
end FheSchemes.DGHV.CMNT11
