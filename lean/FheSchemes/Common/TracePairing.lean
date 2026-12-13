/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.TwistedRing
import FheSchemes.Common.FivePowerSum

/-!
# The trace pairing `a ⊛ b = Tr_Z(a(X, Z)·b(Y⁻¹, Z⁻¹))` ([GL25, §3.4])

Let `S` be a commutative ring with an element `i`, `i² = −1`, and a ring endomorphism `σ`
with `σ(i) = −i` ("complex conjugation": `I ↦ I⁻¹ = −I`, and `W ↦ W⁻¹` for
`S = ℤ[i][W]/Φ_p(W)`). [GL25, §2.1]:

* `R = S[X]/(X^n − i)` (`RX`), `R' = R[Y]/(Y^n − i)` (`RY`), `ι : R → R'` the inclusion;
* an element of `R'` is `a = Σ_{u<n} a_u(X)·Y^u` with `a_u ∈ R` (`TwistedRing.coeff`).

**The map `b ↦ b(−I, Y⁻¹)`.** In [GL25, §3.4], `b(Y⁻¹, Z⁻¹)` substitutes `X ↦ Y⁻¹` (and
`Y ↦ Z⁻¹`). On `R` this is a ring homomorphism only together with `I ↦ −I` (in `R`,
`X^n = i`, so `(Y⁻¹)^n = i⁻¹ = −i`); [GL25, §4.3] writes it as `v(−I, Y⁻¹, …)`, and the proof of
[GL25, Theorem 3.12] uses "the ring automorphism `X ↦ X⁻¹, Y ↦ Y⁻¹, W ↦ W⁻¹`". We define
`ψ : R → R'`, `ψ(b) = b(σ, X ↦ Y⁻¹)`, with `Y⁻¹ = −i·Y^{n−1}` (`yInv`).

*Remark* ([GL25, Observation 3.1]). "`a(X⁻¹, Y⁻¹)` is the encoding of `Ā`" holds only with
`I ↦ −I` on the Gaussian-integer coefficients: for `a = i` (constant),
`a(ζ_j⁻¹, ζ_k⁻¹) = i ≠ −i = Ā_{jk}`. With `ψ` this is `eval_psi`.

**Definition 3.4 / the product `⊛`.** With an auxiliary `Z`,
`a(X, Z)·b(Y⁻¹, Z⁻¹) = Σ_{u,v} a_u(X)·b_v(−I, Y⁻¹)·Z^{u−v}` and `Tr_Z` keeps `Z⁰`:
`a ⊛ b = Σ_{u,v} [u = v]·a_u·ψ(b_v)` (`tmul`, `tmul_eq`).

**Results.**

* `tmul_decrypt` ([GL25, Theorem 3.12], algebraic core): for `s ∈ R`,
  `(b_u + a_u s) ⊛ (b_v + a_v s) = b_u⊛b_v + (a_u⊛b_v)·s + (b_u⊛a_v)·ψ(s) + (a_u⊛a_v)·s·ψ(s)`,
  from `tmul_mul_left` ("`s` does not depend on `Z`") and `tmul_mul_right`.
* `coeff_tmul` ([GL25, Theorem 3.6, Corollary 3.9]): the coefficients of `a ⊛ b` are
  `A·B'ᵀ`, with `B'` from `b` by coefficient permutation, signs `−i` and `σ` (`primeCoeff`).
* `eval_tmul` ([GL25, Theorems 3.5, 3.8, 4.1], core): evaluating `X ↦ x`, `Y ↦ z` along
  `φ : S → K` and assuming `Σ_ν y_ν^d = n·[d = 0]` for `|d| < n` ([GL25, Lemma 3.3]),
  `n·(a ⊛ b)(x, z) = Σ_ν a(x, y_ν)·b^{φσ}(z⁻¹, y_ν⁻¹)`.
-/

namespace FheSchemes

open TwistedRing Finset

namespace TracePairing

variable {S : Type*} [CommRing S] (i : S) (n : ℕ) [NeZero n]

/-- **Definition** ([GL25, §2.1]). `R = S[X]/(X^n − i)`. -/
abbrev RX := TwistedRing S i n

/-- **Definition** ([GL25, §2.1]). `R' = R[Y]/(Y^n − i)`. -/
abbrev RY := TwistedRing (RX i n) (AdjoinRoot.of _ i) n

variable {i n}

/-- The inclusion `R → R'`. -/
noncomputable abbrev ι : RX i n →+* RY i n := AdjoinRoot.of _

/-- The inclusion `S → R'`. -/
noncomputable abbrev ιS (a : S) : RY i n := ι (AdjoinRoot.of _ a)

/-- `Y⁻¹ = −i·Y^{n−1}` in `R'`. -/
noncomputable def yInv : RY i n := ιS (-i) * X' ^ (n - 1)

lemma Y_mul_yInv (hi : i * i = -1) : (X' : RY i n) * yInv = 1 := by
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
  rw [yInv, mul_left_comm, ← pow_succ', ← hn, root_pow, ← map_mul, ← map_mul]
  rw [show -i * i = 1 by rw [neg_mul, hi, neg_neg], map_one, map_one]

lemma yInv_pow (hi : i * i = -1) : (yInv : RY i n) ^ n = ι (AdjoinRoot.of _ (-i)) := by
  have h1 : (X' : RY i n) ^ n * yInv ^ n = 1 := by rw [← mul_pow, Y_mul_yInv hi, one_pow]
  rw [root_pow] at h1
  have h2 : (ιS (-i) : RY i n) * ιS i = 1 := by
    rw [← map_mul, ← map_mul, show -i * i = 1 by rw [neg_mul, hi, neg_neg], map_one, map_one]
  calc (yInv : RY i n) ^ n = ((ιS (-i) : RY i n) * ιS i) * yInv ^ n := by rw [h2, one_mul]
    _ = (ιS (-i) : RY i n) * (ι (AdjoinRoot.of _ i) * yInv ^ n) := by ring
    _ = ιS (-i) := by rw [h1, mul_one]

variable (σ : S →+* S)

/-- **Definition** (`b ↦ b(−I, Y⁻¹)`, [GL25, §3.4, §4.3]). The ring homomorphism `R → R'`
applying `σ` to the coefficients and `X ↦ Y⁻¹`. -/
noncomputable def psi (hi : i * i = -1) (hσ : σ i = -i) : RX i n →+* RY i n :=
  TwistedRing.lift ((ι.comp (AdjoinRoot.of _)).comp σ) yInv (by
    rw [yInv_pow hi]; simp [hσ])

variable {σ}

/-- **Definition** ([GL25, Definition 3.4] and notation `a ⊛ b`, §3.4).
`a ⊛ b = Tr_Z(a(X, Z)·b(Y⁻¹, Z⁻¹)) = Σ_{u,v} [u = v]·a_u(X)·b_v(−I, Y⁻¹)`. -/
noncomputable def tmul (hi : i * i = -1) (hσ : σ i = -i) (a b : RY i n) : RY i n :=
  ∑ u : Fin n, ∑ v : Fin n, if u = v then ι (coeff a u) * psi σ hi hσ (coeff b v) else 0

variable (hi : i * i = -1) (hσ : σ i = -i)

lemma tmul_eq (a b : RY i n) :
    tmul hi hσ a b = ∑ u : Fin n, ι (coeff a u) * psi σ hi hσ (coeff b u) := by
  simp [tmul]

lemma tmul_add_left (a a' b : RY i n) :
    tmul hi hσ (a + a') b = tmul hi hσ a b + tmul hi hσ a' b := by
  simp only [tmul_eq, map_add, Pi.add_apply, add_mul, sum_add_distrib]

lemma tmul_add_right (a b b' : RY i n) :
    tmul hi hσ a (b + b') = tmul hi hσ a b + tmul hi hσ a b' := by
  simp only [tmul_eq, map_add, Pi.add_apply, mul_add, sum_add_distrib]

/-- **Lemma** ([GL25, Theorem 3.12, proof]: "`s(X, W)` … does not depend on the auxiliary
variable `Z`, and thus can be taken out of the trace"). -/
lemma tmul_mul_left (s : RX i n) (a b : RY i n) :
    tmul hi hσ (ι s * a) b = ι s * tmul hi hσ a b := by
  simp only [tmul_eq, coeff_of_mul, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]

/-- **Lemma** ([GL25, Theorem 3.12, proof]). `a ⊛ (s·b) = (a ⊛ b)·s(−I, Y⁻¹)`. -/
lemma tmul_mul_right (s : RX i n) (a b : RY i n) :
    tmul hi hσ a (ι s * b) = tmul hi hσ a b * psi σ hi hσ s := by
  simp only [tmul_eq, coeff_of_mul, Pi.smul_apply, smul_eq_mul, map_mul, sum_mul]
  exact sum_congr rfl fun u _ => by ring

/-- **Theorem** ([GL25, Theorem 3.12], algebraic identity). For `s ∈ R`,
`(b_u + a_u s) ⊛ (b_v + a_v s)
  = b_u⊛b_v + (a_u⊛b_v)·s(X) + (b_u⊛a_v)·s(−I, Y⁻¹) + (a_u⊛a_v)·s(X)·s(−I, Y⁻¹)`. -/
theorem tmul_decrypt (s : RX i n) (bu au bv av : RY i n) :
    tmul hi hσ (bu + ι s * au) (bv + ι s * av)
      = tmul hi hσ bu bv + tmul hi hσ au bv * ι s + tmul hi hσ bu av * psi σ hi hσ s
        + tmul hi hσ au av * ι s * psi σ hi hσ s := by
  rw [tmul_add_left, tmul_add_right, tmul_add_right, tmul_mul_left, tmul_mul_left,
    tmul_mul_right, tmul_mul_right]
  ring

/-! ### Coefficients ([GL25, Theorem 3.6, Corollary 3.9]) -/

include hi in
/-- `Y^{−j} = −i·Y^{n−j}` for `j ≤ n`. -/
lemma yInv_pow_of_pos {j : ℕ} (hj : j ≤ n) :
    (yInv : RY i n) ^ j = ιS (-i) * X' ^ (n - j) := by
  have h1 : (yInv : RY i n) ^ j * X' ^ j = 1 := by
    rw [← mul_pow, mul_comm, Y_mul_yInv hi, one_pow]
  have h2 : (X' : RY i n) ^ j * (ιS (-i) * X' ^ (n - j)) = 1 := by
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hj, root_pow, ← map_mul, ← map_mul,
      show -i * i = 1 by rw [neg_mul, hi, neg_neg], map_one, map_one]
  exact left_inv_eq_right_inv h1 h2

omit [NeZero n] in
lemma neg_idx_lt (k : Fin n) : (n - k) % n < n := Nat.mod_lt _ (k.pos)

/-- `−k mod n`. -/
def negIdx (k : Fin n) : Fin n := ⟨(n - k) % n, neg_idx_lt k⟩

variable (σ) in
/-- **Definition** ([GL25, Theorem 3.6]: "`b(X⁻¹, Y) = Σ b'_{jk} X^j Y^k`"; Corollary 3.9 with
`S = ℤ[i][W]/Φ_p`, where `W ↦ W⁻¹` is part of `σ`). For `r = Σ_j r_j X^j ∈ R`,
`r(−I, X⁻¹) = Σ_k r'_k X^k` with `r'_0 = σ(r_0)` and `r'_k = −i·σ(r_{n−k})` for `0 < k < n`
("coefficient permutation and sign changes"; the factor `−i` comes from `X^{−j} = −i·X^{n−j}`). -/
noncomputable def primeCoeff (r : RX i n) (k : Fin n) : S :=
  (if (k : ℕ) = 0 then 1 else -i) * σ (coeff r (negIdx k))

/-- The coefficients of `ψ(r) = r(−I, Y⁻¹)` are `r'_k`. -/
lemma coeff_psi [Nontrivial S] (r : RX i n) (k : Fin n) :
    coeff (psi σ hi hσ r) k = AdjoinRoot.of _ (primeCoeff σ r k) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hY : ∀ j : Fin n, coeff ((yInv : RY i n) ^ (j : ℕ)) k
      = if (j : ℕ) = 0 then (if (k : ℕ) = 0 then 1 else 0)
        else if (k : ℕ) = n - j then AdjoinRoot.of _ (-i) else 0 := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · rw [hj, pow_zero, ← map_one ι, coeff_of]
      simp
    · rw [yInv_pow_of_pos hi (j := j) j.2.le, coeff_of_mul, Pi.smul_apply,
        coeff_root_pow (by omega), smul_eq_mul]
      simp [hj]
  rw [psi, lift_eq_sum, map_sum]
  simp only [Finset.sum_apply, RingHom.comp_apply, coeff_of_mul, Pi.smul_apply, smul_eq_mul, hY]
  by_cases hk : (k : ℕ) = 0
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [primeCoeff, hk, negIdx]
    · intro j _ hj
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      have : 0 ≠ n - (j : ℕ) := by omega
      simp [*]
    · simp
  · have hlt : n - (k : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨n - k, hlt⟩]
    · have h1 : n - (k : ℕ) ≠ 0 := by omega
      have h2 : (k : ℕ) = n - (n - k) := by omega
      have h3 : negIdx k = ⟨n - k, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      simp only [h1, h2.symm, primeCoeff, hk, h3, ↓reduceIte]
      rw [← map_mul, mul_comm]
    · intro j _ hj
      have : (k : ℕ) ≠ n - j := fun h => hj (Fin.ext (by simp; omega))
      have hk' : k ≠ 0 := fun h => hk (by simp [h])
      simp [this, hk']
    · simp

/-- **Theorem** ([GL25, Theorem 3.6] for `S = ℤ[i]`; [GL25, Corollary 3.9] for
`S = ℤ[i][W]/Φ_p(W)`). With `[A]_{ju} = a_{ju}` (`a = Σ a_{ju} X^j Y^u`) and
`[B']_{ku} = b'_{ku}` (`primeCoeff` of the `Y^u`-part of `b`), `a ⊛ b = Σ_{j,k} [A·B'ᵀ]_{jk}
X^j Y^k`.

*Remark.* The paper's `b'` has no conjugation of the `ℤ[i]` coefficients, matching its `⊛`
without `I ↦ −I`; with `⊛` defined through the ring homomorphism `ψ` (see Observation 3.1 above),
`b'` carries `σ`. -/
theorem coeff_tmul [Nontrivial S] (a b : RY i n) (j k : Fin n) :
    coeff (coeff (tmul hi hσ a b) k) j
      = ∑ u, coeff (coeff a u) j * primeCoeff σ (coeff b u) k := by
  rw [tmul_eq, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_of_mul, Pi.smul_apply, coeff_psi hi hσ, smul_eq_mul, mul_comm, coeff_of_mul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### Evaluation ([GL25, Theorems 3.5, 3.8, 4.1]) -/

variable {K : Type*} [Field K]

/-- **Definition.** Evaluation of `R'` at `X ↦ x`, `Y ↦ z` along `φ : S → K`
(`x^n = z^n = φ(i)`). -/
noncomputable def eval (φ : S →+* K) (x z : K) (hx : x ^ n = φ i) (hz : z ^ n = φ i) :
    RY i n →+* K :=
  TwistedRing.lift (TwistedRing.lift φ x hx) z (by simp [hz])

include hi in
lemma phi_i_ne_zero (φ : S →+* K) : φ i ≠ 0 := fun h => by
  have := congrArg φ hi
  rw [map_mul, h, zero_mul, map_neg, map_one] at this
  exact zero_ne_one (neg_eq_zero.1 this.symm).symm |>.elim

omit [NeZero n] in
include hi hσ in
lemma inv_pow_eq (φ : S →+* K) {z : K} (hz : z ^ n = φ i) : z⁻¹ ^ n = (φ.comp σ) i := by
  have h1 : φ i * φ i = -1 := by rw [← map_mul, hi, map_neg, map_one]
  rw [inv_pow, hz, RingHom.comp_apply, hσ, map_neg]
  have hne := phi_i_ne_zero hi φ
  rw [eq_neg_iff_add_eq_zero]
  field_simp
  linear_combination h1

/-- `ψ(b)` evaluated at `Y ↦ z` is `b` evaluated at `X ↦ z⁻¹` along `φ ∘ σ` ([GL25,
Observation 3.1] with `I ↦ −I`). -/
lemma eval_psi (φ : S →+* K) {x z : K} (hx : x ^ n = φ i) (hz : z ^ n = φ i) (b : RX i n) :
    eval φ x z hx hz (psi σ hi hσ b)
      = TwistedRing.lift (φ.comp σ) z⁻¹ (inv_pow_eq hi hσ φ hz) b := by
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne n)] at hz; exact phi_i_ne_zero hi φ hz.symm
  have := congrArg (fun f => f b) (TwistedRing.ringHom_ext'
    (f := (eval φ x z hx hz).comp (psi σ hi hσ))
    (g := TwistedRing.lift (φ.comp σ) z⁻¹ (inv_pow_eq hi hσ φ hz))
    (fun a => by simp [eval, psi])
    (by
      simp only [RingHom.comp_apply, psi, lift_root, yInv, eval, map_mul, map_pow, lift_of,
        map_neg]
      have hzn : z ^ n * z⁻¹ = z ^ (n - 1) := by
        have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
        conv_lhs => rw [hn, pow_succ, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      have h1 : φ i * φ i = -1 := by rw [← map_mul, hi, map_neg, map_one]
      rw [← hzn, hz]
      linear_combination (-z⁻¹) * h1))
  simpa using this


omit [NeZero n] in
/-- `eval` depends only on `φ`, `x`, `z`. -/
lemma eval_congr {φ φ' : S →+* K} {x x' z z' : K} (hφ : φ = φ') (hx' : x = x') (hz' : z = z')
    (hx : x ^ n = φ i) (hz : z ^ n = φ i) (hx₂ : x' ^ n = φ' i) (hz₂ : z' ^ n = φ' i) :
    eval φ x z hx hz = eval φ' x' z' hx₂ hz₂ := by
  subst hφ hx' hz'; rfl

omit [NeZero n] in
/-- Post-composing an evaluation with a ring homomorphism `g : K → K'`. -/
lemma comp_eval {K' : Type*} [Field K'] (g : K →+* K') (φ : S →+* K) {x z : K}
    (hx : x ^ n = φ i) (hz : z ^ n = φ i) (m : RY i n) :
    g (eval φ x z hx hz m)
      = eval (g.comp φ) (g x) (g z) (by rw [← map_pow, hx]; rfl) (by rw [← map_pow, hz]; rfl) m := by
  have := congrArg (fun f => f m) (TwistedRing.ringHom_ext'
    (f := g.comp (eval φ x z hx hz))
    (g := eval (g.comp φ) (g x) (g z) (by rw [← map_pow, hx]; rfl) (by rw [← map_pow, hz]; rfl))
    (fun r => by
      have := congrArg (fun f => f r) (TwistedRing.ringHom_ext'
        (f := g.comp (TwistedRing.lift φ x hx))
        (g := TwistedRing.lift (g.comp φ) (g x) (by rw [← map_pow, hx]; rfl))
        (fun a => by simp) (by simp))
      simpa [eval] using this)
    (by simp [eval]))
  simpa using this

/-- **Theorem** ([GL25, Theorems 3.5, 3.8, 4.1], common core). Let `y : Fin n → K` be nonzero
with `y_ν^n = φ(i)` and `Σ_ν y_ν^d = n·[d = 0]` for `|d| < n` ([GL25, Lemma 3.3]). Then
`n·(a ⊛ b)(x, z) = Σ_ν a(x, y_ν) · b^{φσ}(z⁻¹, y_ν⁻¹)`. -/
theorem eval_tmul (φ : S →+* K) {x z : K} (hx : x ^ n = φ i) (hz : z ^ n = φ i)
    (y : Fin n → K) (hy : ∀ ν, y ν ^ n = φ i)
    (hsum : ∀ d : ℤ, |d| < n → ∑ ν, y ν ^ d = if d = 0 then (n : K) else 0)
    [Nontrivial S] (a b : RY i n) :
    (n : K) * eval φ x z hx hz (tmul hi hσ a b)
      = ∑ ν, eval φ x (y ν) hx (hy ν) a
          * eval (φ.comp σ) z⁻¹ (y ν)⁻¹ (inv_pow_eq hi hσ φ hz) (inv_pow_eq hi hσ φ (hy ν)) b := by
  set Lx := TwistedRing.lift φ x hx
  set Lb := TwistedRing.lift (φ.comp σ) z⁻¹ (inv_pow_eq hi hσ φ hz)
  have hy0 : ∀ ν, y ν ≠ 0 := fun ν h => by
    have := hy ν; rw [h, zero_pow (NeZero.ne n)] at this; exact phi_i_ne_zero hi φ this.symm
  -- left side
  have hL : eval φ x z hx hz (tmul hi hσ a b) = ∑ u : Fin n, Lx (coeff a u) * Lb (coeff b u) := by
    rw [tmul_eq, map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [map_mul, eval_psi hi hσ φ hx hz, eval, TwistedRing.lift_of]
  -- right side
  have hA : ∀ ν, eval φ x (y ν) hx (hy ν) a = ∑ u : Fin n, Lx (coeff a u) * y ν ^ (u : ℕ) :=
    fun ν => by rw [eval, lift_eq_sum]
  have hB : ∀ ν, eval (φ.comp σ) z⁻¹ (y ν)⁻¹ (inv_pow_eq hi hσ φ hz) (inv_pow_eq hi hσ φ (hy ν)) b
      = ∑ v : Fin n, Lb (coeff b v) * (y ν)⁻¹ ^ (v : ℕ) := fun ν => by rw [eval, lift_eq_sum]
  rw [hL, mul_sum]
  simp only [hA, hB, sum_mul_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have hterm : ∀ v : Fin n, ∑ ν, Lx (coeff a u) * y ν ^ (u : ℕ) * (Lb (coeff b v) * (y ν)⁻¹ ^ (v : ℕ))
      = Lx (coeff a u) * Lb (coeff b v) * ∑ ν, y ν ^ ((u : ℤ) - v) := fun v => by
    rw [mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [zpow_sub₀ (hy0 ν), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
    ring
  simp only [hterm]
  have hd : ∀ v : Fin n, |((u : ℤ) - v)| < n := fun v => by
    have := u.2; have := v.2; rw [abs_lt]; constructor <;> omega
  simp only [fun v => hsum _ (hd v), sub_eq_zero, Nat.cast_inj, Fin.val_inj, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ↓reduceIte]
  ring

/-- **Lemma** ([GL25, Lemma 3.3] as used in [GL25, Theorems 3.5, 4.1]). The roots
`ζ_ν = ζ^{5^ν}` satisfy the hypothesis of `eval_tmul` for `n = 2^m`. -/
lemma sum_zeta_zpow (m : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) (d : ℤ)
    (hd : |d| < ((2 ^ m : ℕ) : ℤ)) :
    ∑ ν : Fin (2 ^ m), (ζ ^ (5 ^ (ν : ℕ))) ^ d = if d = 0 then ((2 ^ m : ℕ) : K) else 0 :=
  sum_five_pow_zpow_of_lt m hζ (by exact_mod_cast hd)

end TracePairing

end FheSchemes
