/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.Defs
import FheSchemes.Common.NegacyclicMulCoeff
import FheSchemes.Schemes.NTRU.FNTRU.Correctness

/-!
# NTRU-ν-um: correctness of the basic operations ([Klu22, §3])

Worst-case (`ℓ∞`) versions of the variance statements of [Klu22]:

* `isNtru_enc`, `dec_eq` : [Klu22, Lemma 2] (`f·c = Δm + e₁g + f e₂`; decryption is correct
  while `2(t‖e‖_∞ + r_t(Q)⌊t/2⌋) < Q`).
* `IsNtru.add`, `IsNtru.add_plain`, `IsNtru.mul` : [Klu22, Lemma 3]; for scalar multiplication
  we use the `ℓ₁` norm `‖a‖₁ = Σ|a_i|`, which is at most the paper's `Ha(a)·‖a‖_∞`.
* `IsNtru.mono` : multiplying by `X^k` keeps the noise bound ([Klu22, proof of Theorem 1]:
  "the scalar `X^{c_in[i]}` has infinity norm equal one").
* `IsGadget.gmul`, `IsGadget.gmul_isNtru` : [Klu22, Lemma 5] (general `m_G`, as in the
  appendix version): `GMul(c_G, c)` encrypts `m_G·M` with noise `m_G e + Σ_k G⁻¹(c)_k e_k`, at
  most `‖m_G‖₁ E + ℓ N (L-1) E_G`.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE

variable {Q N : ℕ} [NeZero N]

/-- **Definition.** `‖a‖₁ = Σ_i |a_i|`. -/
noncomputable def l1 (a : Rz N) : ℤ := ∑ i, |coeff a i|

lemma l1_nonneg (a : Rz N) : 0 ≤ l1 a := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Theorem.** `‖a·e‖_∞ ≤ ‖a‖₁ ‖e‖_∞`. -/
theorem abs_coeff_mul_le_l1 (a : Rz N) {e : Rz N} {E : ℤ} (he : ∀ j, |coeff e j| ≤ E)
    (k : Fin N) : |coeff (a * e) k| ≤ l1 a * E := by
  rw [coeff_mul, negConv_apply_eq_sum, l1, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, ← Int.cast_abs, abs_negSign, Int.cast_one, one_mul]
  exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)

lemma coeff_mono_mul (k : ℕ) (x : Rz N) : coeff (mono N k * x) = negShift^[k] (coeff x) := by
  conv_lhs => rw [← ofCoeffs_coeff x]
  rw [mono, root_pow_mul_ofCoeffs, coeff_ofCoeffs]

lemma abs_coeff_mono_mul_le (k : ℕ) {x : Rz N} {E : ℤ} (hx : ∀ j, |coeff x j| ≤ E)
    (i : Fin N) : |coeff (mono N k * x) i| ≤ E := by
  rw [coeff_mono_mul]; exact abs_negShift_iterate_le hx k i

omit [NeZero N] in
/-- `X^k` reduces to `X^k`. -/
lemma red_mono (k : ℕ) : red Q (mono N k) = AdjoinRoot.root (negacyclicPoly (ZMod Q) N) ^ k := by
  rw [mono, map_pow, red, NegacyclicRing.map, AdjoinRoot.lift_root]

/-- **Theorem** ([Klu22, Lemma 2], fresh ciphertexts). If `f` is invertible in `R_Q`, then
`f·Enc(m) = Δm + e₁g + f e₂`, with noise at most `N·B₁·B_g + N·B_f·B₂`. -/
theorem isNtru_enc (t : ℕ) {f g e₁ e₂ : Rz N} {m : Fin N → ZMod t} {B₁ B₂ Bf Bg : ℤ}
    (hf : IsUnit (red Q f)) (he₁ : ∀ i, |coeff e₁ i| ≤ B₁) (he₂ : ∀ i, |coeff e₂ i| ≤ B₂)
    (hfB : ∀ i, |coeff f i| ≤ Bf) (hg : ∀ i, |coeff g i| ≤ Bg) :
    IsNtru f (enc (Q := Q) t f g e₁ e₂ m) (encodeMSBPoly t m) (N * B₁ * Bg + N * Bf * B₂) := by
  refine ⟨e₁ * g + f * e₂, ?_, fun i => ?_⟩
  · rw [enc, mul_add, ← mul_assoc, mul_comm (red Q f), mul_assoc, Ring.mul_inverse_cancel _ hf,
      mul_one, map_add, map_mul (red Q) f e₂]
    ring
  · rw [map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _)
      (add_le_add (abs_coeff_mul_le he₁ hg i) (abs_coeff_mul_le hfB he₂ i))

/-- **Theorem** ([Klu22, Lemma 2], decryption). -/
theorem dec_eq {t : ℕ} [NeZero Q] [NeZero t] [Fact (1 < Q)] {f : Rz N} {c : Rq Q N}
    {m : Fin N → ZMod t} {E : ℤ} (h : IsNtru f c (encodeMSBPoly t m) E)
    (hE : 2 * ((t : ℤ) * E + scaleRem Q t * (t / 2 : ℕ)) < Q) : dec t f c = m := by
  obtain ⟨e, hc, hb⟩ := h
  exact YASHE.dec_eq ⟨e, hc, hb⟩ hE

/-- **Theorem** ([Klu22, Lemma 3], addition). -/
theorem IsNtru.add {f : Rz N} {c c' W W' : Rq Q N} {E E' : ℤ} (h : IsNtru f c W E)
    (h' : IsNtru f c' W' E') : IsNtru f (c + c') (W + W') (E + E') := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  refine ⟨e + e', ?_, fun i => ?_⟩
  · rw [mul_add, he, he', map_add]; ring
  · rw [map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _) (add_le_add (hb i) (hb' i))

/-- **Theorem** ([Klu22, Lemma 3], subtraction). -/
theorem IsNtru.sub {f : Rz N} {c c' W W' : Rq Q N} {E E' : ℤ} (h : IsNtru f c W E)
    (h' : IsNtru f c' W' E') : IsNtru f (c - c') (W - W') (E + E') := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  refine ⟨e - e', ?_, fun i => ?_⟩
  · rw [mul_sub, he, he', map_sub]; ring
  · rw [map_sub, Pi.sub_apply]
    exact le_trans (abs_sub _ _) (add_le_add (hb i) (hb' i))

/-- **Theorem** ([Klu22, Lemma 3], adding a plaintext `a`). -/
theorem IsNtru.add_plain {f : Rz N} {c W : Rq Q N} {E : ℤ} (h : IsNtru f c W E) (a : Rq Q N) :
    IsNtru f (c + a) (W + red Q f * a) E := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, by rw [mul_add, he]; ring, hb⟩

/-- **Theorem** ([Klu22, Lemma 3], scalar multiplication). Noise at most `‖a‖₁ E`. -/
theorem IsNtru.mul {f : Rz N} {c W : Rq Q N} {E : ℤ} (h : IsNtru f c W E) (a : Rz N) :
    IsNtru f (red Q a * c) (red Q a * W) (l1 a * E) := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨a * e, ?_, fun i => abs_coeff_mul_le_l1 a hb i⟩
  rw [mul_left_comm, he, map_mul]; ring

/-- **Theorem** (multiplication by `X^k`, [Klu22, proof of Theorem 1]). The noise bound is
unchanged. -/
theorem IsNtru.mul_mono {f : Rz N} {c W : Rq Q N} {E : ℤ} (h : IsNtru f c W E) (k : ℕ) :
    IsNtru f (red Q (mono N k) * c) (red Q (mono N k) * W) E := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨mono N k * e, ?_, fun i => abs_coeff_mono_mul_le k hb i⟩
  rw [mul_left_comm, he, map_mul]; ring

lemma IsNtru.mono_le {f : Rz N} {c W : Rq Q N} {E E' : ℤ} (h : IsNtru f c W E) (hE : E ≤ E') :
    IsNtru f c W E' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun i => le_trans (hb i) hE⟩

/-- The digits of `G⁻¹(c, L)` recompose to `c` when `Q ≤ L^ℓ`. -/
lemma sum_digits_mul_pow [Fact (1 < Q)] {L ℓ : ℕ} (hQ : Q ≤ L ^ ℓ) (c : Rq Q N) :
    ∑ k : Fin ℓ, Decomp.digits L ℓ c k * (L : Rq Q N) ^ (k : ℕ) = c := by
  have := Decomp.sum_digits_mul_powers (B := L) hQ c 1
  rw [mul_one] at this
  conv_rhs => rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Decomp.powers]

/-- **Theorem** ([Klu22, Lemma 5], first part). If `c_G` encrypts `V·L^k` with noise at most
`E_G`, then `GMul(c_G, c)` encrypts `V·c` with noise `Σ_k G⁻¹(c)_k e_k`, at most
`ℓ·N·(L-1)·E_G`. -/
theorem IsGadget.gmul [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz N}
    {cG : Fin ℓ → Rq Q N} {V : Rq Q N} {EG : ℤ} (h : IsGadget L f cG V EG) (c : Rq Q N) :
    IsNtru f (NTRUnu.gmul L cG c) (V * c) (ℓ * (N * (L - 1) * EG)) := by
  choose e he hb using h
  refine ⟨∑ k, Decomp.digitsZ L ℓ c k * e k, ?_, fun i => ?_⟩
  · rw [NTRUnu.gmul, Finset.mul_sum, map_sum]
    conv_lhs => arg 2; ext k; rw [mul_left_comm, he k]
    have hV : V * c = ∑ k, Decomp.digits L ℓ c k * (V * (L : Rq Q N) ^ (k : ℕ)) := by
      conv_lhs => rw [← sum_digits_mul_pow hQ c]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Decomp.red_digitsZ]; ring
  · have hD : ∀ k j, |coeff (Decomp.digitsZ L ℓ c k) j| ≤ (L : ℤ) - 1 :=
      fun k j => Decomp.abs_coeff_digitsZ_le hL ℓ c k j
    have := FNTRU.abs_coeff_sum_le Finset.univ (fun k => Decomp.digitsZ L ℓ c k * e k)
      (N * ((L : ℤ) - 1) * EG) (fun k _ j => abs_coeff_mul_le (hD k) (hb k) j) i
    simpa [Finset.card_univ, Fintype.card_fin] using this

/-- **Theorem** ([Klu22, Lemma 5], second part). If `c_G = G-NTRU(f, m_G)` (noise `E_G`) and
`c = NTRU(f, M)` with `f·M = W` (noise `E`), then `GMul(c_G, c)` encrypts `m_G·M`: its `W` is
`m_G·W`, with noise at most `‖m_G‖₁ E + ℓ N (L-1) E_G`. -/
theorem IsGadget.gmul_isNtru [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f mG : Rz N}
    {cG : Fin ℓ → Rq Q N} {EG : ℤ} (h : IsGadget L f cG (red Q f * red Q mG) EG)
    {c W : Rq Q N} {E : ℤ} (hc : IsNtru f c W E) :
    IsNtru f (NTRUnu.gmul L cG c) (red Q mG * W) (l1 mG * E + ℓ * (N * (L - 1) * EG)) := by
  obtain ⟨e₁, he₁, hb₁⟩ := h.gmul hL hQ c
  obtain ⟨e, he, hb⟩ := hc
  refine ⟨mG * e + e₁, ?_, fun i => ?_⟩
  · rw [he₁, mul_comm (red Q f), mul_assoc, he, map_add, map_mul]; ring
  · rw [map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_coeff_mul_le_l1 mG hb i) (hb₁ i))

end FheSchemes.NTRU.NTRUnu
