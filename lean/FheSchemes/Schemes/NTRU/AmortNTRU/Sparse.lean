/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.NegacyclicIntPoly
import FheSchemes.Common.NegacyclicMul
import FheSchemes.Schemes.NTRU.NTRUnu.Basic

/-!
# Lin–Wu amortized NTRU bootstrapping: sparse-key multiplication ([LW26, §4.1])

For a sparse ternary key `f = Σ_{t<h} f_{j_t} X^{j_t}` with `n > j_0 > j_1 > ⋯ > j_{h−1} ≥ 0`,
[LW26, §4.1] uses the difference vector `d[t] = j_t − j_{t+1}` (`t < h−1`), `d[h−1] = j_{h−1}`,
and the recurrence `S_0 = a f_{j_0}`, `S_{t+1} = S_t ⊙ X^{d[t]} + a f_{j_{t+1}}`, ending with
`S_{h−1} ⊙ X^{d[h−1]} = a·f`. In [LW26, Algorithm 2] the shift of step `t` comes after its
sign-selected addition, i.e. `U_0 = 0`, `U_{t+1} = X^{d[t]}·(U_t + f_{j_t} a)`; this file proves
the plaintext identity `U_h = a·f` that Algorithm 2 evaluates homomorphically on exponents.

* `sparsePos d h t = Σ_{t ≤ i < h} d[i]` recovers `j_t` from the differences.
* `expVec`, `ofCoeffs_expVec` : the recurrence on coefficient vectors (lists of exponents in
  `ℤ_{2N}`), and `U_h = a·Σ_t f_{j_t} X^{j_t}`.
* `red_sparseKey` : the integer key `Σ_t (±1) X^{j_t}` reduces to the same polynomial mod `2N`.
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- **Definition** ([LW26, §4.1]). `j_t = Σ_{t ≤ i < h} d[i]`. -/
def sparsePos (d : ℕ → ℕ) (h t : ℕ) : ℕ := ∑ i ∈ Finset.Ico t h, d i

/-- **Definition** ([LW26, Algorithm 2], exponents). `U_0 = 0`,
`U_{t+1} = Y^{d[t]}·(U_t + σ_t a)` on coefficient vectors, `σ_t = f_{j_t} ∈ {±1}`. -/
def expVec (a : Fin n → R) (d : ℕ → ℕ) (σ : ℕ → R) : ℕ → Fin n → R
  | 0 => 0
  | t + 1 => negShift^[d t] (expVec a d σ t + σ t • a)

lemma ofCoeffs_expVec_aux (a : Fin n → R) (d : ℕ → ℕ) (σ : ℕ → R) (t : ℕ) :
    ofCoeffs (expVec a d σ t) = ∑ s ∈ Finset.range t, AdjoinRoot.of _ (σ s) *
      AdjoinRoot.root (negacyclicPoly R n) ^ (∑ i ∈ Finset.Ico s t, d i) * ofCoeffs a := by
  induction t with
  | zero =>
    simp only [expVec, Finset.range_zero, Finset.sum_empty]
    simp [ofCoeffs]
  | succ t ih =>
    rw [expVec, ← root_pow_mul_ofCoeffs, ofCoeffs_add, ofCoeffs_smul, ih, Finset.sum_range_succ,
      mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_Ico_succ_top (Finset.mem_range.mp hs).le, pow_add]; ring
    · rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]; ring

/-- **Theorem** ([LW26, §4.1], "By induction … reconstructs the full product").
`U_h = a·Σ_{t<h} f_{j_t} X^{j_t}` with `j_t = Σ_{t ≤ i < h} d[i]`. -/
theorem ofCoeffs_expVec (a : Fin n → R) (d : ℕ → ℕ) (σ : ℕ → R) (h : ℕ) :
    ofCoeffs (expVec a d σ h) = ofCoeffs a * ∑ s ∈ Finset.range h,
      AdjoinRoot.of _ (σ s) * AdjoinRoot.root (negacyclicPoly R n) ^ sparsePos d h s := by
  rw [ofCoeffs_expVec_aux, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [sparsePos]; ring

/-- **Definition** ([LW26, §4.1]). The sign `f_{j_t} = 1 − 2 s_t` of the sparse key from the sign
bit `s_t` ([LW26, Eq. (4)]: `s_t = 1` iff `f_{j_t} = −1`). -/
def signVal (b : Bool) : ℤ := if b then -1 else 1

/-- **Definition** ([LW26, §4.1]). The sparse ternary key `f = Σ_{t<h} f_{j_t} X^{j_t}` given by
its sign bits and difference vector. -/
noncomputable def sparseKey (n : ℕ) (d : ℕ → ℕ) (sg : ℕ → Bool) (h : ℕ) : Rz n :=
  ∑ s ∈ Finset.range h, ((signVal (sg s) : ℤ) : Rz n) * mono n (sparsePos d h s)

omit [NeZero n] in
lemma red_sparseKey (q : ℕ) (d : ℕ → ℕ) (sg : ℕ → Bool) (h : ℕ) :
    red q (sparseKey n d sg h) = ∑ s ∈ Finset.range h,
      AdjoinRoot.of _ ((signVal (sg s) : ℤ) : ZMod q) *
        AdjoinRoot.root (negacyclicPoly (ZMod q) n) ^ sparsePos d h s := by
  rw [sparseKey, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_intCast, red_mono, map_intCast]

/-- **Theorem** ([LW26, §4.1] and [LW26, Algorithm 2], plaintext level). The exponent recurrence
of Algorithm 2 computes `ā·f mod 2N`. -/
theorem ofCoeffs_expVec_eq_mul (q : ℕ) (a : Fin n → ZMod q) (d : ℕ → ℕ) (sg : ℕ → Bool)
    (h : ℕ) :
    ofCoeffs (expVec a d (fun s => ((signVal (sg s) : ℤ) : ZMod q)) h)
      = ofCoeffs a * red q (sparseKey n d sg h) := by
  rw [ofCoeffs_expVec, red_sparseKey]

end FheSchemes.NTRU.AmortNTRU
