/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.Encryption
import FheSchemes.Lattice.Decomp.Correctness

/-!
# Key switching for GLWE ciphertexts ([BGV12, §3.2, Lemma 3])

[BGV12, §3.2] works with vectors `c ∈ R_q^{n+1}` decrypted by `⟨c, s⟩`, `s = (1, s')`:

* `SwitchKeyGen(s₁ ∈ R_q^{n₁}, s₂ ∈ R_q^{n₂+1})`: run `A ← E.PublicKeyGen(s₂, N)` for
  `N = n₁·⌈log q⌉` and set `B ← A + Powersof2(s₁)` (added to `A`'s first column)
  (`switchKeyGen`; row `(i, j)` of `A` is `(b_{ij}, −A'_{ij})` with `b_{ij} = ⟨A'_{ij}, s'₂⟩ + t·e_{ij}`).
* `SwitchKey(τ, c₁)`: `c₂ = BitDecomp(c₁)ᵀ·B ∈ R_q^{n₂+1}` (`switchKey`).

We use base `B` digits (`Decomp.digitsVec`, `Decomp.powersVec`; [BGV12, §3.2]: "this
obviously generalizes to decompositions wrt bases other than the powers of 2") and plaintext
modulus `t` (`t = 2` in the paper).

* `switchKey_spec` ([BGV12, Lemma 3]): `⟨c₂, s₂⟩ = t·⟨BitDecomp(c₁), e₂⟩ + ⟨c₁, s₁⟩ (mod q)`.

The RLWE form with `n₁ = 2`, `n₂ = 1` is `Lattice/KeySwitch` ([KPZ21, App. B.1.1]).
-/

namespace FheSchemes.GLWE

open NegacyclicRing Rq Finset RLWE Decomp Matrix

variable {q N : ℕ} [NeZero N] {n₁ n₂ : ℕ}

/-- **Algorithm** (`SwitchKeyGen(s₁, s₂)`, [BGV12, §3.2]). Row `(i, j)`, `j < ℓ`, is
`(⟨A'_{ij}, s'₂⟩ + t·e_{ij} + B^j·s₁[i], −A'_{ij}) ∈ R_q^{n₂+1}`. -/
noncomputable def switchKeyGen (t B ℓ : ℕ) (s₁ : Fin n₁ → Rq q N) (s₂ : Secret n₂ q N)
    (a : Fin n₁ → Fin ℓ → Fin n₂ → Rq q N) (e : Fin n₁ → Fin ℓ → Fin N → ℤ) :
    Fin n₁ → Fin ℓ → Fin (n₂ + 1) → Rq q N :=
  fun i j => vecCons (a i j ⬝ᵥ s₂ + (t : Rq q N) * ofIntCoeffs (e i j) + powersVec B ℓ s₁ i j)
    (-a i j)

/-- **Algorithm** (`SwitchKey(τ, c₁)`, [BGV12, §3.2]). `c₂ = BitDecomp(c₁)ᵀ·τ`. -/
noncomputable def switchKey {B ℓ : ℕ} (τ : Fin n₁ → Fin ℓ → Fin (n₂ + 1) → Rq q N)
    (c₁ : Fin n₁ → Rq q N) : Fin (n₂ + 1) → Rq q N :=
  ∑ i, ∑ j, digitsVec B ℓ c₁ i j • τ i j

/-- **Theorem** ([BGV12, Lemma 3], base `B`, plaintext modulus `t`). With `s₂ = (1, s'₂)` and
`q ≤ B^ℓ`, `⟨c₂, s₂⟩ = t·⟨BitDecomp(c₁), e₂⟩ + ⟨c₁, s₁⟩` in `R_q`. -/
theorem switchKey_spec [Fact (1 < q)] (t : ℕ) {B ℓ : ℕ} (hB : q ≤ B ^ ℓ)
    (s₁ : Fin n₁ → Rq q N) (s₂ : Secret n₂ q N) (a : Fin n₁ → Fin ℓ → Fin n₂ → Rq q N)
    (e : Fin n₁ → Fin ℓ → Fin N → ℤ) (c₁ : Fin n₁ → Rq q N) :
    switchKey (B := B) (switchKeyGen t B ℓ s₁ s₂ a e) c₁ ⬝ᵥ vecCons 1 s₂
      = (t : Rq q N) * ∑ i, ∑ j, digitsVec B ℓ c₁ i j * ofIntCoeffs (e i j) + c₁ ⬝ᵥ s₁ := by
  have hrow : ∀ i j, switchKeyGen t B ℓ s₁ s₂ a e i j ⬝ᵥ vecCons 1 s₂
      = (t : Rq q N) * ofIntCoeffs (e i j) + powersVec B ℓ s₁ i j := by
    intro i j
    rw [switchKeyGen, cons_dotProduct_cons, mul_one, neg_dotProduct]
    ring
  have hlem := sum_sum_digitsVec_mul_powersVec hB c₁ s₁
  simp only [switchKey, sum_dotProduct, smul_dotProduct, smul_eq_mul, hrow, mul_add,
    sum_add_distrib, mul_sum]
  rw [hlem, dotProduct]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end FheSchemes.GLWE
