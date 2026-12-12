import Mathlib

/-!
# Negacyclic polynomials with coefficients in an abelian group

For an abelian group `A` (in TFHE: the torus `T = ℝ/ℤ`) and `N > 0`, this file
builds `A_N[X] = A[X]/(X^N + 1)` as the type `NegacyclicPoly A N` of coefficient
vectors `Fin N → A`, together with its `ℤ[X]`-module structure in which `X` acts
by the negacyclic shift

  `X · (v₀, …, v_{N-1}) = (-v_{N-1}, v₀, …, v_{N-2})`.

With `A = T` this is `T_N[X]` of [CGGI20, §2, Notations], and the fact that it is a
`ℤ_N[X]`-module is the remark closing [CGGI20, §2 before 2.1]. Since `X^N` acts
as `-1`, the action of `ℤ[X]` factors through `ℤ_N[X] = ℤ[X]/(X^N + 1)`; we keep
`ℤ[X]` as the ring of scalars so that no quotient bookkeeping is needed.

The norm is the sup norm over coefficients ([CGGI20, §2.2] and Definition 2.4), which for
`A = T` is the `ℓ∞` norm of the representative with coefficients in `]-1/2, 1/2]`.

Main results
* `NegacyclicPoly.X_pow_smul_coeff` : `(X^k • v)_i = aext v (i - k)`, where `aext v`
  is the `N`-antiperiodic extension of the coefficients (the "N-antiperiodic
  indexes" of [CGGI20, §4.2]).
* `NegacyclicPoly.mono` : `X^m` for `m ∈ ℤ` (taken mod `2N`), with
  `mono_smul_coeff`, `mono_smul_mono_smul`, `norm_mono_smul_le`.
* `NegacyclicPoly.norm_smul_le_l1` : `‖r • v‖ ≤ ‖r‖₁ ‖v‖`.
-/

namespace FheSchemes

open Polynomial

/-- **Definition.** `A_N[X] = A[X]/(X^N+1)`, represented by its coefficient vector
(the unique representative of degree `< N`). -/
@[ext] structure NegacyclicPoly (A : Type*) (N : ℕ) where
  /-- Build a polynomial from its coefficient vector. -/
  ofFun ::
  /-- The coefficient vector. -/
  coeff : Fin N → A

namespace NegacyclicPoly

variable {A : Type*} {N : ℕ}

/-- **Definition.** The coefficient-vector equivalence `A_N[X] ≃ A^N`. -/
def equivFun : NegacyclicPoly A N ≃ (Fin N → A) where
  toFun := coeff
  invFun := ofFun
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem ofFun_coeff (f : Fin N → A) : (ofFun f).coeff = f := rfl

instance [AddCommGroup A] : AddCommGroup (NegacyclicPoly A N) := equivFun.addCommGroup

section AddCommGroup
variable [AddCommGroup A]

@[simp] theorem zero_coeff (i : Fin N) : (0 : NegacyclicPoly A N).coeff i = 0 := rfl
@[simp] theorem add_coeff (v w : NegacyclicPoly A N) (i : Fin N) :
    (v + w).coeff i = v.coeff i + w.coeff i := rfl
@[simp] theorem neg_coeff (v : NegacyclicPoly A N) (i : Fin N) : (-v).coeff i = -v.coeff i := rfl
@[simp] theorem sub_coeff (v w : NegacyclicPoly A N) (i : Fin N) :
    (v - w).coeff i = v.coeff i - w.coeff i := rfl

/-- **Definition.** `coeff` as an additive group homomorphism into `A^N`. -/
def coeffHom : NegacyclicPoly A N →+ (Fin N → A) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeffHom_injective : Function.Injective (coeffHom (A := A) (N := N)) :=
  fun _ _ h => NegacyclicPoly.ext h

@[simp] theorem zsmul_coeff (z : ℤ) (v : NegacyclicPoly A N) (i : Fin N) :
    (z • v).coeff i = z • v.coeff i := by
  change coeffHom (z • v) i = _
  rw [map_zsmul]; rfl

@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → NegacyclicPoly A N) (i : Fin N) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  change coeffHom (∑ j ∈ s, f j) i = _
  rw [map_sum, Finset.sum_apply]; rfl

end AddCommGroup

variable [SeminormedAddCommGroup A]

instance : SeminormedAddCommGroup (NegacyclicPoly A N) :=
  SeminormedAddCommGroup.induced _ _ (coeffHom (A := A) (N := N))

theorem norm_def (v : NegacyclicPoly A N) : ‖v‖ = ‖v.coeff‖ := rfl

theorem norm_coeff_le (v : NegacyclicPoly A N) (i : Fin N) : ‖v.coeff i‖ ≤ ‖v‖ :=
  norm_le_pi_norm (f := v.coeff) i

theorem norm_le_of_forall {v : NegacyclicPoly A N} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖v.coeff i‖ ≤ r) : ‖v‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg (x := v.coeff) hr).2 h

/-! ### The antiperiodic extension of the coefficients -/

section Ext

variable [NeZero N]

theorem N_pos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

/-- **Definition.** The index `m mod N`, as an element of `Fin N`. -/
def modIdx (N : ℕ) [NeZero N] (m : ℤ) : Fin N :=
  ⟨(m % N).toNat, by
    have h0 : (0 : ℤ) < N := N_pos
    have := Int.emod_lt_of_pos m h0; have := Int.emod_nonneg m h0.ne'; omega⟩

theorem modIdx_val (m : ℤ) : ((modIdx N m : ℕ) : ℤ) = m % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg m N_pos.ne')

/-- **Definition.** The `N`-antiperiodic extension `ℤ → A` of the coefficient vector:
`aext v (j + N) = - aext v j` and `aext v j = v_j` for `0 ≤ j < N`
(the "N-antiperiodic indexes" of [CGGI20, §4.2]). -/
def aext (v : NegacyclicPoly A N) (m : ℤ) : A :=
  if Even (m / N) then v.coeff (modIdx N m) else -v.coeff (modIdx N m)

theorem aext_of_mem (v : NegacyclicPoly A N) (i : Fin N) : aext v (i : ℤ) = v.coeff i := by
  have hi : ((i : ℕ) : ℤ) / N = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.2)
  have hm : modIdx N (i : ℤ) = i := by
    ext; have := modIdx_val (N := N) (i : ℤ)
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)] at this; exact_mod_cast this
  simp [aext, hi, hm]

theorem aext_add_mul (v : NegacyclicPoly A N) (m q : ℤ) :
    aext v (m + N * q) = if Even q then aext v m else -aext v m := by
  have hN : (N : ℤ) ≠ 0 := N_pos.ne'
  have hdiv : (m + N * q) / N = m / N + q := by
    rw [Int.add_mul_ediv_left _ _ hN]
  have hmod : modIdx N (m + N * q) = modIdx N m := by
    ext; have h1 := modIdx_val (N := N) (m + N * q); have h2 := modIdx_val (N := N) m
    have : (m + N * q) % N = m % N := by simp
    omega
  unfold aext
  rw [hdiv, hmod]
  by_cases hq : Even q <;> by_cases ha : Even (m / N) <;>
    simp [hq, ha, Int.even_add]

theorem aext_sub_N (v : NegacyclicPoly A N) (m : ℤ) : aext v (m - N) = -aext v m := by
  have := aext_add_mul v m (-1)
  rw [show m + (N : ℤ) * -1 = m - N by ring] at this
  rw [this]; simp

theorem aext_add_two_mul (v : NegacyclicPoly A N) (m q : ℤ) :
    aext v (m + 2 * N * q) = aext v m := by
  have := aext_add_mul v m (2 * q)
  rw [show (N : ℤ) * (2 * q) = 2 * N * q by ring] at this
  rw [this]; simp

theorem norm_aext_le (v : NegacyclicPoly A N) (m : ℤ) : ‖aext v m‖ ≤ ‖v‖ := by
  unfold aext; split_ifs
  · exact norm_coeff_le _ _
  · rw [norm_neg]; exact norm_coeff_le _ _

/-- **Theorem.** If the coefficients of `w` are those of `v` shifted by `k`, the same holds for the
antiperiodic extensions. -/
theorem aext_of_forall {v w : NegacyclicPoly A N} {k : ℤ}
    (h : ∀ i : Fin N, w.coeff i = aext v ((i : ℤ) - k)) (m : ℤ) : aext w m = aext v (m - k) := by
  have hm : m = m % N + N * (m / N) := (Int.emod_add_mul_ediv m N).symm
  have hw : aext w (m % N) = aext v (m % N - k) := by
    have := h (modIdx N m)
    rw [← aext_of_mem, modIdx_val] at this
    exact this
  rw [hm, aext_add_mul, hw, show m % N + N * (m / N) - k = (m % N - k) + N * (m / N) by ring,
    aext_add_mul]

end Ext

/-! ### The negacyclic shift (multiplication by `X`) -/

section Shift

variable [NeZero N]

/-- **Definition.** Multiplication by `X` on `A_N[X]`: `(X v)_i = aext v (i - 1)`. -/
def shift : NegacyclicPoly A N →+ NegacyclicPoly A N where
  toFun v := ofFun fun i => aext v ((i : ℤ) - 1)
  map_zero' := by
    ext i; simp [aext]
  map_add' v w := by
    ext i; simp only [aext, ofFun_coeff, add_coeff]; split_ifs <;> abel

theorem shift_coeff (v : NegacyclicPoly A N) (i : Fin N) :
    (shift v).coeff i = aext v ((i : ℤ) - 1) := rfl

theorem shift_iterate_coeff (k : ℕ) (v : NegacyclicPoly A N) (i : Fin N) :
    (shift^[k] v).coeff i = aext v ((i : ℤ) - k) := by
  induction k generalizing i with
  | zero => simp [aext_of_mem]
  | succ k ih =>
    rw [Function.iterate_succ_apply', shift_coeff, aext_of_forall ih]
    congr 1; push_cast; ring

/-- **Definition.** The shift as a `ℤ`-linear endomorphism. -/
def shiftₗ : Module.End ℤ (NegacyclicPoly A N) := (shift (A := A) (N := N)).toIntLinearMap

/-- **Definition.** `A_N[X]` is a `ℤ[X]`-module, `X` acting by the negacyclic shift
([CGGI20, §2]: "`(T_N[X]^k, +, ·)` is a `ℤ_N[X]`-module"). -/
noncomputable instance instModule : Module ℤ[X] (NegacyclicPoly A N) :=
  Module.compHom _ (aeval (shiftₗ (A := A) (N := N))).toRingHom

theorem smul_def (r : ℤ[X]) (v : NegacyclicPoly A N) :
    r • v = aeval (shiftₗ (A := A) (N := N)) r v := rfl

theorem X_pow_smul_coeff (k : ℕ) (v : NegacyclicPoly A N) (i : Fin N) :
    ((X ^ k : ℤ[X]) • v).coeff i = aext v ((i : ℤ) - k) := by
  rw [smul_def, map_pow, aeval_X, pow_apply_eq_iterate]
  exact shift_iterate_coeff k v i

theorem C_smul (a : ℤ) (v : NegacyclicPoly A N) : (C a : ℤ[X]) • v = a • v := by
  rw [smul_def, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self]

theorem norm_X_pow_smul_le (k : ℕ) (v : NegacyclicPoly A N) : ‖(X ^ k : ℤ[X]) • v‖ ≤ ‖v‖ :=
  norm_le_of_forall (norm_nonneg _) fun i => by
    rw [X_pow_smul_coeff]; exact norm_aext_le _ _

/-- **Definition.** The integer `m` reduced to an exponent in `[0, 2N)`. -/
def monoExp (N : ℕ) (m : ℤ) : ℕ := (m % (2 * N)).toNat

/-- **Definition.** The monomial `X^m` for `m ∈ ℤ`: since `X^{2N}` acts as the identity on `A_N[X]`,
negative exponents are taken modulo `2N`. -/
noncomputable def mono (N : ℕ) (m : ℤ) : ℤ[X] := X ^ monoExp N m

theorem mono_smul_coeff (m : ℤ) (v : NegacyclicPoly A N) (i : Fin N) :
    (mono N m • v).coeff i = aext v ((i : ℤ) - m) := by
  rw [mono, X_pow_smul_coeff]
  have h2N : (0 : ℤ) < 2 * N := by have := (N_pos (N := N)); omega
  have h0 := Int.emod_nonneg m h2N.ne'
  have hm : ((monoExp N m : ℕ) : ℤ) = m % (2 * N) := Int.toNat_of_nonneg h0
  rw [hm]
  have : (i : ℤ) - m % (2 * N) = ((i : ℤ) - m) + 2 * N * (m / (2 * N)) := by
    have := Int.emod_add_mul_ediv m (2 * N); linarith
  rw [this, aext_add_two_mul]

theorem mono_smul_mono_smul (a b : ℤ) (v : NegacyclicPoly A N) :
    mono N a • mono N b • v = mono N (a + b) • v := by
  ext i
  rw [mono_smul_coeff, mono_smul_coeff, aext_of_forall (fun j => mono_smul_coeff b v j)]
  congr 1; ring

theorem mono_zero_smul (v : NegacyclicPoly A N) : mono N 0 • v = v := by
  ext i; rw [mono_smul_coeff, sub_zero, aext_of_mem]

theorem norm_mono_smul_le (m : ℤ) (v : NegacyclicPoly A N) : ‖mono N m • v‖ ≤ ‖v‖ :=
  norm_X_pow_smul_le _ v

/-! ### The `ℓ¹` bound `‖r • v‖ ≤ ‖r‖₁ ‖v‖` -/

/-- **Definition.** `‖r‖₁`, the `ℓ¹` norm of the coefficient vector of an integer polynomial. -/
noncomputable def l1 (r : ℤ[X]) : ℝ := r.sum fun _ a => (|a| : ℝ)

omit [NeZero N] in
theorem norm_zsmul_le' (a : ℤ) (x : NegacyclicPoly A N) : ‖a • x‖ ≤ |(a : ℝ)| * ‖x‖ := by
  have := norm_zsmul_le a x
  simpa [Int.norm_eq_abs] using this

/-- **Theorem.** [CGGI20, Fact 3.5] (the norm part, one term): `‖r • v‖∞ ≤ ‖r‖₁ ‖v‖∞`. -/
theorem norm_smul_le_l1 (r : ℤ[X]) (v : NegacyclicPoly A N) : ‖r • v‖ ≤ l1 r * ‖v‖ := by
  conv_lhs => rw [← r.sum_C_mul_X_pow_eq]
  rw [Polynomial.sum, Finset.sum_smul, l1, Polynomial.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [mul_smul, C_smul]
  exact (norm_zsmul_le' _ _).trans
    (mul_le_mul_of_nonneg_left (norm_X_pow_smul_le n v) (abs_nonneg _))

/-- **Definition.** The polynomial `∑_{j<N} c_j X^j` with integer coefficients `c`. -/
noncomputable def ofCoeffs (c : Fin N → ℤ) : ℤ[X] := ∑ j : Fin N, C (c j) * X ^ (j : ℕ)

theorem ofCoeffs_smul (c : Fin N → ℤ) (v : NegacyclicPoly A N) :
    ofCoeffs c • v = ∑ j : Fin N, c j • ((X ^ (j : ℕ) : ℤ[X]) • v) := by
  rw [ofCoeffs, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, C_smul]

theorem ofCoeffs_smul_coeff (c : Fin N → ℤ) (v : NegacyclicPoly A N) (i : Fin N) :
    (ofCoeffs c • v).coeff i = ∑ j : Fin N, c j • aext v ((i : ℤ) - j) := by
  rw [ofCoeffs_smul, sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_coeff, X_pow_smul_coeff]

theorem norm_ofCoeffs_smul_le (c : Fin N → ℤ) (v : NegacyclicPoly A N) :
    ‖ofCoeffs c • v‖ ≤ (∑ j : Fin N, |(c j : ℝ)|) * ‖v‖ := by
  rw [ofCoeffs_smul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_zsmul_le' _ _).trans
    (mul_le_mul_of_nonneg_left (norm_X_pow_smul_le _ v) (abs_nonneg _))

/-- **Theorem.** A polynomial with coefficients bounded by `β` in absolute value acts with operator norm
at most `N β`. -/
theorem norm_ofCoeffs_smul_le_of_bound (c : Fin N → ℤ) {β : ℝ} (hc : ∀ j, |(c j : ℝ)| ≤ β)
    (v : NegacyclicPoly A N) : ‖ofCoeffs c • v‖ ≤ N * β * ‖v‖ := by
  refine (norm_ofCoeffs_smul_le c v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc (∑ j : Fin N, |(c j : ℝ)|) ≤ ∑ _j : Fin N, β := Finset.sum_le_sum fun j _ => hc j
    _ = N * β := by simp

/-! ### Constant polynomials -/

/-- **Definition.** The constant polynomial `a ∈ A ⊆ A_N[X]`. -/
def const (a : A) : NegacyclicPoly A N := ofFun (Pi.single (0 : Fin N) a)

theorem const_coeff (a : A) (i : Fin N) :
    (const a : NegacyclicPoly A N).coeff i = if i = 0 then a else 0 := by
  unfold const; simp only [ofFun_coeff, Pi.single_apply]

theorem X_pow_smul_const_coeff (a : A) (i j : Fin N) :
    ((X ^ (j : ℕ) : ℤ[X]) • (const a : NegacyclicPoly A N)).coeff i = if i = j then a else 0 := by
  rw [X_pow_smul_coeff]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_neg hne]
    have hk : (i : ℤ) - j = ((i : ℤ) - j + N) - N := by ring
    rw [hk, aext_sub_N]
    have := aext_of_mem (const a : NegacyclicPoly A N) ⟨((i : ℤ) - j + N).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg (show (0 : ℤ) ≤ (i : ℤ) - j + N by omega)] at this
    rw [this, const_coeff, if_neg]; · simp
    intro h0; simp only [Fin.ext_iff, Fin.val_zero] at h0; omega
  · have : i = j := Fin.ext h
    subst this
    rw [if_pos rfl, sub_self]
    have := aext_of_mem (const a : NegacyclicPoly A N) 0
    simp only [Fin.val_zero, Nat.cast_zero] at this
    rw [this, const_coeff, if_pos rfl]
  · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_neg hne]
    have := aext_of_mem (const a : NegacyclicPoly A N) ⟨((i : ℤ) - j).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg (show (0 : ℤ) ≤ (i : ℤ) - j by omega)] at this
    rw [this, const_coeff, if_neg]
    intro h0; simp only [Fin.ext_iff, Fin.val_zero] at h0; omega

theorem ofCoeffs_smul_const (c : Fin N → ℤ) (a : A) (i : Fin N) :
    (ofCoeffs c • (const a : NegacyclicPoly A N)).coeff i = c i • a := by
  rw [ofCoeffs_smul, sum_coeff]
  simp_rw [zsmul_coeff, X_pow_smul_const_coeff]
  simp

theorem norm_const_le (a : A) : ‖(const a : NegacyclicPoly A N)‖ ≤ ‖a‖ :=
  norm_le_of_forall (norm_nonneg _) fun i => by
    rw [const_coeff]; split_ifs <;> simp

end Shift

end NegacyclicPoly

end FheSchemes
