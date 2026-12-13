/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.TracePairing
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Matrix encodings and `⊛` as matrix multiplication ([GL25, §3.1, §3.4, §4.1, §4.3])

Setting of `Common/TracePairing`: `S` with `i² = −1` and `σ(i) = −i`, `R = S[X]/(X^n − i)`,
`R' = R[Y]/(Y^n − i)`, `n = 2^m`. A field `K` with a primitive `4n`-th root of unity `ζ`,
`ζ_j = ζ^{5^j}` ([GL25, §3.1]: "`ζ_j` are 4n-th primitive roots of unity in `C` satisfying
`ζ_j^n = i` (i.e., `ζ^{5^j}`, ignoring the other half)"), and `φ : S → K` with `φ(i) = ζ^n`.
For `S = ℤ[i][W]/Φ_p(W)`, `φ` also fixes `W ↦ η_ℓ`, i.e. picks the matrix index `ℓ`.

**Complex matrices ([GL25, §3.1]).** `K = ℂ`, `φ ∘ σ = conj ∘ φ`.
`σ(m)_{jk} = m(ζ_j, ζ_k, η_ℓ)` (`dec`).

* `dec_tmul` ([GL25, Theorem 3.5]; Theorem 3.8 for each `ℓ` via `φ`):
  `n·σ(a ⊛ b) = σ(a)·σ(b)*`, i.e. `σ(a ⊛ b) = (1/n)·A·B*`.

**Integer matrices ([GL25, §4.1, Eq. (5)]).** `K = ℤ_t` (any field), `σ ∘ σ = id`:
`M^{(ℓ,+)}_{jk} = m(I, ζ_j, ζ_k, η_ℓ)` (`decPlus`) and
`M^{(ℓ,−)}_{jk} = m(−I, ζ_j⁻¹, ζ_k⁻¹, η_ℓ⁻¹)` (`decMinus`, evaluation along `φ ∘ σ`).

* `decPlus_tmul`, `decMinus_tmul` ([GL25, Theorem 4.1]):
  `n·P^{(ℓ,+)} = U^{(ℓ,+)}·(V^{(ℓ,−)})ᵀ` and `n·P^{(ℓ,−)} = U^{(ℓ,−)}·(V^{(ℓ,+)})ᵀ`.
-/

namespace FheSchemes.GL

open TracePairing TwistedRing Finset

variable {S : Type*} [CommRing S] [Nontrivial S] {i : S} {σ : S →+* S}
  (hi : i * i = -1) (hσ : σ i = -i) {m : ℕ}

/-- `ζ_j^n = ζ^n`: `5^j ≡ 1 (mod 4)` and `ζ^{4n} = 1`. -/
lemma zeta_pow {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) (j : ℕ) :
    (ζ ^ (5 ^ j)) ^ (2 ^ m) = ζ ^ (2 ^ m) := by
  have h1 : ζ ^ (4 * ((5 ^ j - 1) / 4) * 2 ^ m) = 1 := by
    rw [show 4 * ((5 ^ j - 1) / 4) * 2 ^ m = 4 * 2 ^ m * ((5 ^ j - 1) / 4) by ring, pow_mul,
      hζ.pow_eq_one, one_pow]
  rw [← pow_mul, five_pow_eq j, add_mul, one_mul, pow_add, h1, mul_one]

/-! ### Complex matrices -/

section Complex

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {φ : S →+* ℂ} (hφi : φ i = ζ ^ (2 ^ m))

/-- `ζ_j = ζ^{5^j}`. -/
noncomputable def zeta (ζ : ℂ) (j : Fin (2 ^ m)) : ℂ := ζ ^ (5 ^ (j : ℕ))

omit [Nontrivial S] in
include hζ hφi in
lemma zeta_pow_n (j : Fin (2 ^ m)) : zeta ζ j ^ (2 ^ m) = φ i := by
  rw [zeta, zeta_pow hζ, hφi]

/-- **Definition** (decoding `σ`, [GL25, §3.1]). `σ(m)_{jk} = m(ζ_j, ζ_k)` along `φ`. -/
noncomputable def dec (m' : RY i (2 ^ m)) (j k : Fin (2 ^ m)) : ℂ :=
  eval φ (zeta ζ j) (zeta ζ k) (zeta_pow_n hζ hφi j) (zeta_pow_n hζ hφi k) m'

include hζ in
lemma conj_zeta (j : Fin (2 ^ m)) : (starRingEnd ℂ) (zeta ζ j) = (zeta ζ j)⁻¹ := by
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by positivity)
  rw [Complex.inv_eq_conj]
  rw [zeta, norm_pow, h1, one_pow]

/-- **Theorem** ([GL25, Theorem 3.5]; [GL25, Theorem 3.8] for the matrix picked by `φ`). If
`φ ∘ σ = conj ∘ φ`, then `n·σ(a ⊛ b)_{jk} = Σ_ν σ(a)_{jν}·conj(σ(b)_{kν})`, i.e.
`σ(a ⊛ b) = (1/n)·A·B*`. -/
theorem dec_tmul (hconj : φ.comp σ = (starRingEnd ℂ).comp φ) (a b : RY i (2 ^ m))
    (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : ℂ) * dec hζ hφi (tmul hi hσ a b) j k
      = ∑ ν, dec hζ hφi a j ν * (starRingEnd ℂ) (dec hζ hφi b k ν) := by
  rw [dec, eval_tmul hi hσ φ _ _ (zeta ζ) (zeta_pow_n hζ hφi)
    (fun d hd => sum_zeta_zpow m hζ d (by exact_mod_cast hd))]
  refine sum_congr rfl fun ν _ => ?_
  rw [dec, dec, comp_eval]
  congr 1
  exact DFunLike.congr_fun (eval_congr hconj (conj_zeta hζ k).symm (conj_zeta hζ ν).symm _ _ _ _) b

end Complex

/-! ### Integer matrices -/

section Integer

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {φ : S →+* K}
  (hφi : φ i = ζ ^ (2 ^ m))

omit [Nontrivial S] in
include hζ hφi in
lemma zetaK_pow_n (j : Fin (2 ^ m)) : (ζ ^ (5 ^ (j : ℕ))) ^ (2 ^ m) = φ i := by
  rw [zeta_pow hζ, hφi]

/-- **Definition** ([GL25, Eq. (5)]). `M^{(ℓ,+)}_{jk} = m(I, ζ_j, ζ_k, η_ℓ)`. -/
noncomputable def decPlus (m' : RY i (2 ^ m)) (j k : Fin (2 ^ m)) : K :=
  eval φ (ζ ^ (5 ^ (j : ℕ))) (ζ ^ (5 ^ (k : ℕ))) (zetaK_pow_n hζ hφi j) (zetaK_pow_n hζ hφi k) m'

/-- **Definition** ([GL25, Eq. (5)]). `M^{(ℓ,−)}_{jk} = m(−I, ζ_j⁻¹, ζ_k⁻¹, η_ℓ⁻¹)`. -/
noncomputable def decMinus (m' : RY i (2 ^ m)) (j k : Fin (2 ^ m)) : K :=
  eval (φ.comp σ) (ζ ^ (5 ^ (j : ℕ)))⁻¹ (ζ ^ (5 ^ (k : ℕ)))⁻¹
    (inv_pow_eq hi hσ φ (zetaK_pow_n hζ hφi j)) (inv_pow_eq hi hσ φ (zetaK_pow_n hζ hφi k)) m'

/-- **Theorem** ([GL25, Theorem 4.1], `+` part). `n·P^{(ℓ,+)} = U^{(ℓ,+)}·(V^{(ℓ,−)})ᵀ`. -/
theorem decPlus_tmul (u v : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : K) * decPlus hζ hφi (tmul hi hσ u v) j k
      = ∑ ν, decPlus hζ hφi u j ν * decMinus hi hσ hζ hφi v k ν := by
  rw [decPlus, eval_tmul hi hσ φ _ _ (fun ν : Fin (2 ^ m) => ζ ^ (5 ^ (ν : ℕ)))
    (zetaK_pow_n hζ hφi) (fun d hd => sum_zeta_zpow m hζ d (by exact_mod_cast hd))]
  rfl

/-- **Theorem** ([GL25, Theorem 4.1], `−` part). If `σ ∘ σ = id`,
`n·P^{(ℓ,−)} = U^{(ℓ,−)}·(V^{(ℓ,+)})ᵀ`. -/
theorem decMinus_tmul (hσσ : σ.comp σ = RingHom.id S) (u v : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    ((2 ^ m : ℕ) : K) * decMinus hi hσ hζ hφi (tmul hi hσ u v) j k
      = ∑ ν, decMinus hi hσ hζ hφi u j ν * decPlus hζ hφi v k ν := by
  have hζ' : IsPrimitiveRoot ζ⁻¹ (4 * 2 ^ m) := hζ.inv
  have hsum : ∀ d : ℤ, |d| < ((2 ^ m : ℕ) : ℤ) →
      ∑ ν : Fin (2 ^ m), ((ζ ^ (5 ^ (ν : ℕ)))⁻¹) ^ d = if d = 0 then ((2 ^ m : ℕ) : K) else 0 :=
    fun d hd => by
      have := sum_zeta_zpow m hζ' d hd
      simpa [inv_pow] using this
  rw [decMinus, eval_tmul hi hσ (φ.comp σ) _ _ (fun ν : Fin (2 ^ m) => (ζ ^ (5 ^ (ν : ℕ)))⁻¹)
    (fun ν => inv_pow_eq hi hσ φ (zetaK_pow_n hζ hφi ν)) (fun d hd => hsum d (by exact_mod_cast hd))]
  refine sum_congr rfl fun ν _ => ?_
  rw [decMinus, decPlus]
  congr 1
  refine DFunLike.congr_fun (eval_congr ?_ (inv_inv (ζ ^ (5 ^ (k : ℕ))))
    (inv_inv (ζ ^ (5 ^ (ν : ℕ)))) _ _ _ _) v
  rw [RingHom.comp_assoc, hσσ, RingHom.comp_id]

end Integer

end FheSchemes.GL
