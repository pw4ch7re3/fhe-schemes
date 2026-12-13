/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.BlindRotate
import FheSchemes.Common.NegacyclicAutNeg

/-!
# Lin–Wu amortized NTRU bootstrapping: accumulator operations ([LW26, §3.3, §4.1–4.2])

The accumulator scheme of [LW26, §3.3] works over `R̂_Q = ℤ_Q[X]/(X^N+1)` with key `f_Q`.
We use the NTRU-ν-um noise predicate `IsNtru f_Q c W E` (`f_Q·c = W + e`, `‖e‖_∞ ≤ E`):

* `ACC.EncS(u) = h f_Q⁻¹ + Δu` is `IsNtru f_Q c (f_Q·Δu) E`, and the base-scheme form
  `Enc(u) = (g + Δu) f_Q⁻¹` is `IsNtru f_Q c (Δu) E`.
* `ACC.EncV(v) = h f_Q⁻¹ + g·v` is `IsGadget L f_Q C (f_Q·v) E` (`f_Q·C_k = h_k + f_Q v L^k`).
* The external product `c ⊡ C = ⟨g⁻¹(c), C⟩` is `NTRUnu.gmul`; [LW26, Appendix C] is
  `IsGadget.gmul_isNtru` (it multiplies `W` by `v`, for either form).

This file adds the two operations of [LW26, §4.1–4.2] that the base framework lacks:

* `select`, `isNtru_select` : the CMux `(c₁ − c₀) ⊡ C + c₀` of [LW26, Algorithm 1, lines 4, 7]
  and [LW26, Algorithm 2, line 7]: for `C = ACC.EncV(b)` it keeps `c_b` and adds only the
  external-product noise.
* `autKS`, `isNtru_autKS` : automorphism key switching ([LW26, §4.2 and Appendix D]),
  `⟨g⁻¹(σ(c)), ksk^aut⟩` with `σ : X ↦ X⁻¹` and `f_Q·ksk^aut_i = h_i + σ(f_Q)·B^i`
  ([LW26, Appendix D] `ksk^aut_i = (h_i + s̃ B^i) f_Q⁻¹`, `s̃ = f_Q(X⁻¹)`). It maps `W` to `σ(W)`:
  on the base-scheme form `f_Q c = Δ X^u + e` it gives `f_Q c' = Δ X^{−u} + e'`. On the
  `EncS` form it does not (see `AmortNTRU.Bootstrap`, `encS_autKS_counterexample`).
* `accMsg`, `autNeg_accMsg` : the accumulator message `Δ·X^u` with `u ∈ ℤ_{2N}` and
  `σ(Δ X^u) = Δ X^{−u}`.
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu

variable {Q N : ℕ} [NeZero N]

/-! ### Monomials with exponents in `ℤ_{2N}` -/

lemma natCast_two_mul_sub_one : ((2 * N - 1 : ℕ) : ZMod (2 * N)) = -1 := by
  have h := NeZero.pos N
  rw [eq_neg_iff_add_eq_zero]
  have : ((2 * N - 1 : ℕ) : ZMod (2 * N)) + 1 = ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N)) := by
    push_cast; ring
  rw [this, show 2 * N - 1 + 1 = 2 * N by omega, ZMod.natCast_self]

/-- `X^{u+v} = X^u X^v` for exponents in `ℤ_{2N}`. -/
lemma mono_val_add (u v : ZMod (2 * N)) :
    mono N (u + v).val = mono N u.val * mono N v.val := by
  rw [ZMod.val_add, ← mono_mod, mono_add]

/-- `σ(X^u) = X^{−u}`. -/
lemma autNeg_mono (u : ZMod (2 * N)) : autNeg (mono N u.val) = mono N (-u).val := by
  rw [mono, map_pow, autNeg_root, ← pow_mul, ← mono, mono_mod]
  congr 1
  have : (-u : ZMod (2 * N)) = (((2 * N - 1) * u.val : ℕ) : ZMod (2 * N)) := by
    push_cast [natCast_two_mul_sub_one]
    rw [ZMod.natCast_zmod_val]; ring
  rw [this, ZMod.val_natCast]

/-- **Definition.** The accumulator message `Δ·X^u ∈ R̂_Q`, `u ∈ ℤ_{2N}`. -/
noncomputable def accMsg (Q : ℕ) (Δ : ℤ) (u : ZMod (2 * N)) : Rq Q N :=
  red Q (((Δ : ℤ) : Rz N) * mono N u.val)

lemma red_autNeg (x : Rz N) : red Q (autNeg x) = autNeg (red Q x) :=
  map_autNeg _ x

/-- **Theorem.** `σ(Δ X^u) = Δ X^{−u}`. -/
theorem autNeg_accMsg (Δ : ℤ) (u : ZMod (2 * N)) :
    autNeg (accMsg Q Δ u) = accMsg Q Δ (-u) := by
  rw [accMsg, accMsg, ← red_autNeg, map_mul, map_intCast, autNeg_mono]

/-- `X^v·(Δ X^u) = Δ X^{u+v}`. -/
lemma red_mono_mul_accMsg (Δ : ℤ) (u v : ZMod (2 * N)) :
    red Q (mono N v.val) * accMsg Q Δ u = accMsg Q Δ (u + v) := by
  rw [accMsg, accMsg, mono_val_add, ← map_mul]; congr 1; ring

/-! ### Selection by an `ACC.EncV` bit -/

/-- **Algorithm** ([LW26, Algorithm 1, lines 3–4 and 6–7; Algorithm 2, line 7]).
`(c₁ − c₀) ⊡ C + c₀`. -/
noncomputable def select (L : ℕ) {ℓ : ℕ} (C : Fin ℓ → Rq Q N) (c₀ c₁ : Rq Q N) : Rq Q N :=
  NTRUnu.gmul L C (c₁ - c₀) + c₀

/-- **Theorem** ([LW26, Algorithm 1, lines 4, 7 and Algorithm 2, line 7], with
[LW26, Appendix C]). If `C = ACC.EncV(b)` with gadget noise `E_C`, `select C c₀ c₁` encrypts
the message of `c_b` with the noise of `c_b` plus at most `ℓ N (L−1) E_C`. -/
theorem isNtru_select [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz N}
    {C : Fin ℓ → Rq Q N} {b : Bool} {EC : ℤ}
    (hC : IsGadget L f C (red Q f * red Q (bit b)) EC) {c₀ c₁ W₀ W₁ : Rq Q N} {E₀ E₁ : ℤ}
    (h₀ : IsNtru f c₀ W₀ E₀) (h₁ : IsNtru f c₁ W₁ E₁) :
    IsNtru f (select L C c₀ c₁) (if b then W₁ else W₀)
      ((if b then E₁ else E₀) + ℓ * (N * (L - 1) * EC)) := by
  obtain ⟨g, hg, hgb⟩ := hC.gmul hL hQ (c₁ - c₀)
  obtain ⟨e₀, he₀, hb₀⟩ := h₀
  obtain ⟨e₁, he₁, hb₁⟩ := h₁
  cases b
  · refine ⟨e₀ + g, ?_, fun i => ?_⟩
    · simp only [select, mul_add, hg, he₀, bit, map_add]
      simp; ring
    · rw [map_add, Pi.add_apply]
      exact le_trans (abs_add_le _ _) (add_le_add (hb₀ i) (hgb i))
  · refine ⟨e₁ + g, ?_, fun i => ?_⟩
    · have : red Q f * select L C c₀ c₁ = red Q f * c₁ + red Q g := by
        simp only [select, mul_add, hg, bit]; simp; ring
      rw [this, he₁]; simp only [↓reduceIte]; rw [map_add]; ring
    · rw [map_add, Pi.add_apply]
      exact le_trans (abs_add_le _ _) (add_le_add (hb₁ i) (hgb i))

/-! ### Automorphism key switching -/

/-- **Algorithm** ([LW26, §4.2] "Automorphism Key Switching", `Automorphism(c, −1, ksk^aut)` of
[LW26, Algorithm 1, line 3]). `b = Σ_i ksk^aut_i · g⁻¹(σ(c))_i`. -/
noncomputable def autKS (L : ℕ) {ℓ : ℕ} (K : Fin ℓ → Rq Q N) (c : Rq Q N) : Rq Q N :=
  NTRUnu.gmul L K (autNeg c)

lemma abs_coeff_autNeg_le {e : Rz N} {E : ℤ} (he : ∀ i, |coeff e i| ≤ E) (k : Fin N) :
    |coeff (autNeg e) k| ≤ E := by
  rw [coeff_autNeg]
  split_ifs
  · exact he 0
  · rw [abs_neg]; exact he _

/-- **Theorem** ([LW26, Appendix D], worst case). If `f_Q·ksk^aut_i = h_i + σ(f_Q)·L^i` with
`‖h_i‖_∞ ≤ E_K` and `f_Q·c = W + e`, then `f_Q·autKS(c) = σ(W) + e'` with
`‖e'‖_∞ ≤ ‖e‖_∞ + ℓ N (L−1) E_K`. ([LW26, Appendix D] writes `c̃ = σ(c)`, `s̃ = σ(f_Q)`,
`c̃ s̃ = g̃ + Δũ`.) -/
theorem isNtru_autKS [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz N}
    {K : Fin ℓ → Rq Q N} {EK : ℤ} (hK : IsGadget L f K (red Q (autNeg f)) EK)
    {c W : Rq Q N} {E : ℤ} (h : IsNtru f c W E) :
    IsNtru f (autKS L K c) (autNeg W) (E + ℓ * (N * (L - 1) * EK)) := by
  obtain ⟨g, hg, hgb⟩ := hK.gmul hL hQ (autNeg c)
  obtain ⟨e, he, hb⟩ := h
  refine ⟨autNeg e + g, ?_, fun i => ?_⟩
  · rw [autKS, hg, red_autNeg, ← map_mul, he, map_add, map_add, red_autNeg]; ring
  · rw [map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_coeff_autNeg_le hb i) (hgb i))

/-- **Theorem.** Automorphism key switching negates the exponent of a base-form accumulator:
`f_Q c = Δ X^u + e` ↦ `f_Q c' = Δ X^{−u} + e'`. -/
theorem isNtru_autKS_accMsg [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz N}
    {K : Fin ℓ → Rq Q N} {EK : ℤ} (hK : IsGadget L f K (red Q (autNeg f)) EK)
    {c : Rq Q N} {Δ : ℤ} {u : ZMod (2 * N)} {E : ℤ} (h : IsNtru f c (accMsg Q Δ u) E) :
    IsNtru f (autKS L K c) (accMsg Q Δ (-u)) (E + ℓ * (N * (L - 1) * EK)) := by
  have := isNtru_autKS hL hQ hK h
  rwa [autNeg_accMsg] at this

end FheSchemes.NTRU.AmortNTRU
