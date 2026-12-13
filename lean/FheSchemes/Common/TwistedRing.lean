/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.RingTheory.AdjoinRoot

/-!
# The ring `S[X]/(X^n − c)`

For a commutative ring `S`, `c ∈ S` and `n > 0`, `TwistedRing S c n := S[X]/(X^n − c)`.
[GL25, §2.1] uses `R = ℤ[i][X, W]/⟨X^n − i, Φ_p(W)⟩` and
`R' = ℤ[i][X, Y, W]/⟨X^n − i, Y^n − i, Φ_p(W)⟩`; with `S = ℤ[i][W]/Φ_p(W)` these are
`R = TwistedRing S i n` and `R' = TwistedRing R i n` (`Y` adjoined over `R`).

* `coeff x u` : the `u`-th coefficient of the representative of degree `< n` (`S`-linear).
* `sum_coeff_mul_root_pow` : `x = Σ_{u<n} coeff x u · X^u`.
* `root_pow` : `X^n = c`.
* `lift` : evaluation `X ↦ ζ` along `φ : S →+* T` with `ζ^n = φ c`; `lift_eq_sum`.
-/

open Polynomial

namespace FheSchemes

/-- **Definition.** `X^n − c ∈ S[X]`. -/
noncomputable def twistPoly (S : Type*) [CommRing S] (c : S) (n : ℕ) : S[X] := X ^ n - C c

lemma twistPoly_monic (S : Type*) [CommRing S] (c : S) (n : ℕ) [NeZero n] :
    (twistPoly S c n).Monic :=
  monic_X_pow_sub_C c (NeZero.ne n)

/-- **Definition.** `S[X]/(X^n − c)`. -/
abbrev TwistedRing (S : Type*) [CommRing S] (c : S) (n : ℕ) := AdjoinRoot (twistPoly S c n)

namespace TwistedRing

variable {S : Type*} [CommRing S] {c : S} {n : ℕ} [NeZero n]

/-- **Definition** (coefficients). The `u`-th coefficient of the representative of degree
`< n`. -/
noncomputable def coeff : TwistedRing S c n →ₗ[S] (Fin n → S) where
  toFun x u := (AdjoinRoot.modByMonicHom (twistPoly_monic S c n) x).coeff u
  map_add' x y := by ext u; simp
  map_smul' a x := by ext u; simp

/-- The variable `X`. -/
noncomputable abbrev X' : TwistedRing S c n := AdjoinRoot.root (twistPoly S c n)

omit [NeZero n] in
/-- `X^n = c`. -/
lemma root_pow : (X' : TwistedRing S c n) ^ n = AdjoinRoot.of _ c := by
  have h : AdjoinRoot.mk (twistPoly S c n) (twistPoly S c n) = 0 := AdjoinRoot.mk_self
  rw [twistPoly, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.1 h

/-- **Theorem.** `x = Σ_{u<n} coeff x u · X^u`. -/
theorem sum_coeff_mul_root_pow [Nontrivial S] (x : TwistedRing S c n) :
    ∑ u : Fin n, AdjoinRoot.of _ (coeff x u) * X' ^ (u : ℕ) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
  set g := twistPoly S c n
  have hg := twistPoly_monic S c n
  have hdeg : g.natDegree = n := show (X ^ n - C c).natDegree = n from natDegree_X_pow_sub_C c
  have hg1 : g ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [hdeg, natDegree_one] at this
    exact NeZero.ne n this
  have hlt : (p %ₘ g).natDegree < n := by
    have := natDegree_modByMonic_lt p hg hg1
    rwa [hdeg] at this
  have key : (∑ u : Fin n, monomial (u : ℕ) ((p %ₘ g).coeff u)) = p %ₘ g := by
    rw [Fin.sum_univ_eq_sum_range (fun u => monomial u ((p %ₘ g).coeff u)) n]
    exact (as_sum_range' _ n hlt).symm
  have hmk : AdjoinRoot.mk g (p %ₘ g) = AdjoinRoot.mk g p :=
    AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p)
  conv_rhs => rw [← hmk, ← key, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, AdjoinRoot.modByMonicHom_mk]
  rw [← C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]


omit [NeZero n] in
lemma natDegree_twistPoly [Nontrivial S] : (twistPoly S c n).natDegree = n :=
  show (X ^ n - C c).natDegree = n from natDegree_X_pow_sub_C c

/-- `coeff (a) = (a, 0, …, 0)` for `a ∈ S`. -/
lemma coeff_of [Nontrivial S] (a : S) (u : Fin n) :
    coeff (AdjoinRoot.of (twistPoly S c n) a) u = if (u : ℕ) = 0 then a else 0 := by
  have hdeg : (C a).degree < (twistPoly S c n).degree := by
    rw [degree_eq_natDegree (twistPoly_monic S c n).ne_zero, natDegree_twistPoly]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, ← AdjoinRoot.mk_C,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (twistPoly_monic S c n)).2 hdeg,
    Polynomial.coeff_C]

/-- `coeff (X^u) = e_u` for `u < n`. -/
lemma coeff_root_pow [Nontrivial S] {u : ℕ} (hu : u < n) (v : Fin n) :
    coeff (X' ^ u : TwistedRing S c n) v = if (v : ℕ) = u then 1 else 0 := by
  have hdeg : ((X : S[X]) ^ u).degree < (twistPoly S c n).degree := by
    rw [degree_eq_natDegree (twistPoly_monic S c n).ne_zero, natDegree_twistPoly, degree_X_pow]
    exact_mod_cast hu
  simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (twistPoly_monic S c n)).2 hdeg,
    Polynomial.coeff_X_pow]

instance [Nontrivial S] : Nontrivial (TwistedRing S c n) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (fun x => coeff x ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
    simp only [map_zero, Pi.zero_apply] at this
    rw [← map_one (AdjoinRoot.of (twistPoly S c n)), coeff_of] at this
    simp at this⟩⟩

/-- `coeff` is injective. -/
theorem coeff_injective [Nontrivial S] :
    Function.Injective (coeff : TwistedRing S c n → (Fin n → S)) := fun x y h => by
  rw [← sum_coeff_mul_root_pow x, ← sum_coeff_mul_root_pow y, h]

omit [NeZero n] in
lemma of_mul_eq_smul (a : S) (x : TwistedRing S c n) : AdjoinRoot.of _ a * x = a • x := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- `coeff (a·x) = a·coeff x` for `a ∈ S`. -/
lemma coeff_of_mul (a : S) (x : TwistedRing S c n) :
    coeff (AdjoinRoot.of _ a * x) = a • coeff x := by
  rw [of_mul_eq_smul, map_smul]

/-! ### Evaluation -/

variable {T : Type*} [CommRing T]

omit [NeZero n] in
lemma eval₂_twistPoly_eq_zero (φ : S →+* T) {ζ : T} (hζ : ζ ^ n = φ c) :
    (twistPoly S c n).eval₂ φ ζ = 0 := by
  simp [twistPoly, hζ]

/-- **Definition** (evaluation `X ↦ ζ` along `φ`, for `ζ^n = φ(c)`). -/
noncomputable def lift (φ : S →+* T) (ζ : T) (hζ : ζ ^ n = φ c) : TwistedRing S c n →+* T :=
  AdjoinRoot.lift φ ζ (eval₂_twistPoly_eq_zero φ hζ)

omit [NeZero n] in
@[simp] lemma lift_of (φ : S →+* T) (ζ : T) (hζ : ζ ^ n = φ c) (a : S) :
    lift φ ζ hζ (AdjoinRoot.of _ a) = φ a :=
  AdjoinRoot.lift_of _

omit [NeZero n] in
@[simp] lemma lift_root (φ : S →+* T) (ζ : T) (hζ : ζ ^ n = φ c) :
    lift φ ζ hζ (X' : TwistedRing S c n) = ζ :=
  AdjoinRoot.lift_root _

/-- **Theorem.** `x(ζ) = Σ_u φ(x_u)·ζ^u`. -/
theorem lift_eq_sum [Nontrivial S] (φ : S →+* T) (ζ : T) (hζ : ζ ^ n = φ c)
    (x : TwistedRing S c n) : lift φ ζ hζ x = ∑ u : Fin n, φ (coeff x u) * ζ ^ (u : ℕ) := by
  conv_lhs => rw [← sum_coeff_mul_root_pow x]
  simp [map_sum]

omit [NeZero n] in
/-- Two ring homomorphisms out of `S[X]/(X^n − c)` agreeing on `S` and on `X` are equal. -/
lemma ringHom_ext' {f g : TwistedRing S c n →+* T}
    (h₁ : ∀ a, f (AdjoinRoot.of _ a) = g (AdjoinRoot.of _ a)) (h₂ : f X' = g X') : f = g :=
  AdjoinRoot.ringHom_ext (RingHom.ext h₁) h₂

end TwistedRing

end FheSchemes
