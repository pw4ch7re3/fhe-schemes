import FheSchemes.Schemes.TFHE.Variants.FINALBase
import FheSchemes.Schemes.TFHE.Canonical

/-!
# FINAL on `T_N[X]`: constant coefficients and modulus switching  ([BIPPS22, §4.4, §4.5])

* `coeff_zero_smul_eq_sum` : `(f · c)₀ = ∑_i w_i c_i` with `w_i = (X^i f)₀ = Φ(f)_{i,0}`, the
  identity behind `y · P · Φ(f) · E` in the proof of [BIPPS22, Lemma 7]; it discharges the
  hypothesis `hev` of `IsMntru.ntruToMntru` for `T_N[X]`.
* `modSwitch`, `IsNtruSample.modSwitch` : [BIPPS22, §4.4, Lemma 6] in the torus reading:
  rounding every coefficient to the grid `(1/q)ℤ` (deterministic rounding instead of the
  paper's randomized rounding) adds `f · ε` with `‖ε‖∞ ≤ 1/(2q)` to the noise.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly

variable {N : ℕ} [NeZero N]

/-- **Definition.** Reading integer coefficients as multiples of `a ∈ T`. -/
def scaleBy (a : Torus) : NegacyclicPoly ℤ N →+ TN N where
  toFun v := ofFun fun j => v.coeff j • a
  map_zero' := by ext j; simp
  map_add' v w := by ext j; simp [add_smul]

theorem aext_scaleBy (a : Torus) (v : NegacyclicPoly ℤ N) (m : ℤ) :
    aext (scaleBy a v) m = aext v m • a := by
  unfold aext; split_ifs <;> simp [scaleBy, neg_smul]

theorem scaleBy_X_smul (a : Torus) (v : NegacyclicPoly ℤ N) :
    scaleBy a ((X : ℤ[X]) • v) = (X : ℤ[X]) • scaleBy a v := by
  ext j
  rw [← pow_one (X : ℤ[X]), X_pow_smul_coeff, aext_scaleBy]
  change ((X ^ 1 : ℤ[X]) • v).coeff j • a = _
  rw [X_pow_smul_coeff]

theorem scaleBy_smul (a : Torus) (r : ℤ[X]) (v : NegacyclicPoly ℤ N) :
    scaleBy a (r • v) = r • scaleBy a v := by
  induction r using Polynomial.induction_on generalizing v with
  | C b =>
    rw [C_smul, C_smul]
    ext j; simp [scaleBy, mul_smul]
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, mul_smul, ih, scaleBy_X_smul, ← mul_smul]

/-- **Definition.** `w_i = (X^i f)₀`, the `(i, 0)` entry of the anticirculant matrix `Φ(f)`. -/
noncomputable def phiCol0 (f : ℤ[X]) (i : Fin N) : ℤ :=
  ((f * X ^ (i : ℕ)) • (const (1 : ℤ) : NegacyclicPoly ℤ N)).coeff 0

theorem sum_X_pow_smul_const (c : TN N) :
    ∑ i : Fin N, (X ^ (i : ℕ) : ℤ[X]) • (const (c.coeff i) : TN N) = c := by
  ext j
  rw [sum_coeff]
  simp only [X_pow_smul_const_coeff]
  rw [Finset.sum_ite_eq]; simp

/-- **Theorem.** `(f · c)₀ = ∑_i w_i c_i` with `w_i = (X^i f)₀` ([BIPPS22, proof of Lemma 7]). -/
theorem coeff_zero_smul_eq_sum (f : ℤ[X]) (c : TN N) :
    (f • c).coeff 0 = ∑ i, phiCol0 f i • c.coeff i := by
  conv_lhs => rw [← sum_X_pow_smul_const c]
  rw [Finset.smul_sum, sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (const (c.coeff i) : TN N) = scaleBy (c.coeff i) (const (1 : ℤ)) := by
    ext j; simp [scaleBy, const_coeff]
  rw [← mul_smul, hc, ← scaleBy_smul]
  simp [scaleBy, phiCol0]

/-- **Definition.** The constant coefficient `ev(x) = x₀`. -/
def coeffZero : TN N →+ Torus where
  toFun x := x.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Definition.** [BIPPS22, §4.4] modulus switching, torus reading: round every coefficient
to the nearest multiple of `1/q`. -/
noncomputable def modSwitch (q : ℕ) (c : TN N) : TN N :=
  ofFun fun i => (((Torus.roundScale q (c.coeff i) : ℝ) / q : ℝ) : Torus)

omit [NeZero N] in
theorem norm_modSwitch_sub_le {q : ℕ} (hq : 0 < q) (c : TN N) :
    ‖modSwitch q c - c‖ ≤ 1 / (2 * q) :=
  norm_le_of_forall (by positivity) fun i => by
    simpa [modSwitch] using Torus.norm_roundScale_sub_le hq (c.coeff i)

/-- **Theorem.** [BIPPS22, Lemma 6] (worst case, deterministic rounding): `ModSwitch(c)` is a
sample of the same message with noise `≤ η + κ_f/(2q)`, `κ_f` an operator bound of `f`. -/
theorem IsNtruSample.modSwitch {f : ℤ[X]} {κf : ℝ} (hκf : 0 ≤ κf)
    (hf : ∀ m : TN N, ‖f • m‖ ≤ κf * ‖m‖) {q : ℕ} (hq : 0 < q) {c μ : TN N} {η : ℝ}
    (hc : IsNtruSample f c μ η) :
    IsNtruSample f (TFHE.modSwitch q c) μ (η + κf * (1 / (2 * q))) := by
  unfold IsNtruSample at *
  rw [show TFHE.modSwitch q c - μ = (c - μ) + (TFHE.modSwitch q c - c) by abel, smul_add]
  exact (norm_add_le _ _).trans (add_le_add hc
    ((hf _).trans (mul_le_mul_of_nonneg_left (norm_modSwitch_sub_le hq c) hκf)))

/-- **Theorem.** [BIPPS22, Lemma 7] on `T_N[X]` (worst case; our bound). -/
theorem IsMntru.ntruToMntru_canonical {n ℓ : ℕ} {g : Fin ℓ → Torus}
    (D : ScalarDecomp ℤ Torus ℓ g) {f : ℤ[X]} {W : ℝ}
    (hW : ∑ i : Fin N, |(phiCol0 f i : ℝ)| ≤ W)
    {F : Fin (n + 1) → Fin (n + 1) → ℤ} {ksk : Fin N → Fin ℓ → Fin (n + 1) → Torus} {A : ℝ}
    (hksk : ∀ i p, IsMntru F (ksk i p) (phiCol0 f i • g p) A)
    {c μ : TN N} {η : ℝ} (hc : IsNtruSample f c μ η) :
    IsMntru F (TFHE.ntruToMntru D (fun (x : TN N) (i : Fin N) => x.coeff i) ksk c)
      (coeffZero (f • μ)) (N * ℓ * D.κ * A + W * D.ε + η) :=
  IsMntru.ntruToMntru (R := ℤ[X]) (M := TN N) (T := Torus) D
    (fun (x : TN N) (i : Fin N) => x.coeff i) coeffZero (fun x => norm_coeff_le x 0)
    (phiCol0 f) (fun x => coeff_zero_smul_eq_sum f x) hW hksk hc

end TFHE

end FheSchemes
