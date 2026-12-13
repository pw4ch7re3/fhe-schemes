/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.Compute

/-!
# Packing into one NTRU ciphertext ([Klu22, §4.2]; [LW26, §4.2, App. E]; [WWHZH26, Alg. 2, Thm. 1])

[Klu22, §4.2] asks for "an additional packing key that works as the NTRU to LWE key
switching procedure but has NTRU ciphertexts instead of LWE ciphertexts", and gives no
algorithm. Two follow-up papers give one each.

* **NTRU → NTRU** ([LW26, §4.2 "External Key Switching", Appendix E]). Ciphertexts
  `b_0, …, b_{M−1}` of the source ring (dimension `N`, key `f_s`) carry their messages in the
  constant coefficient of `b_k·f_s`. With `b̃_k = (b_{k,0}, −b_{k,N−1}, …, −b_{k,1})` the
  constant coefficient is `ct(b_k f_s) = Σ_i b̃_{k,i} s_i`, so
  `Φ(X) = Σ_k ct(b_k f_s) X^k = Σ_i s_i P_i(X)` with `P_i = Σ_k b̃_{k,i} X^k` (Eq. (5),
  `sum_scalar_mul_packPoly`). The key `ksk_i` gadget-encrypts `s_i` under the target key `f`
  (target dimension `M`), and `c = Σ_i ⟨g⁻¹(P_i), ksk_i⟩` (`packNtru`). `isNtru_packNtru`:
  `f·c = Φ + e` with `‖e‖_∞ ≤ E_b + N ℓ M (L−1) E_K`, i.e. coefficient `k` of the packed
  ciphertext carries the message of `b_k`. This is exactly the packing key Klu22 describes:
  the NTRU→LWE key `Ksk[i, k] = LWE_s(f_i L^k)` of [Klu22, Definition 4] with NTRU
  ciphertexts in place of LWE ones (`kswitch` uses the same `ksScalar`).
* **LWE → NTRU** ([WWHZH26, §4.2, Algorithm 2 `PACKING`, Theorem 1]). LWE ciphertexts
  `(a_k, b_k)` under `z` are arranged as `A_j = Σ_k a_{k,j} X^k`, `b = Σ_k b_k X^k`, and
  `c_d = Σ_{j,i} A_{j,i} Pak.a_{j,i} + Σ_i b_i Pak.b_i` with `Pak.a_{j,i} = NTRU(−B^i z_j)`,
  `Pak.b_i = NTRU(B^i)` (`packLwe`). `isNtru_packLwe`: `c_d s_d = Δm(X) + e(X) + E_pack`
  with `‖E_pack‖_∞ ≤ (n+1) ℓ M (L−1) E`, the worst case of Theorem 1's
  `Var(E_pack) = (n+1) N m₂ σ²`. This serves Klu22's "Encrypting Data" path (LWE inputs).

`dec_packNtru` combines the first with `dec_of_isNtru`: packing the outputs of NTRU-ν-um
bootstraps (message `Δ_Q(t)·w_k`, read at coefficient 0) gives one ciphertext whose
coefficient `k` decrypts to `w_{k,0} mod t`.

Finding ([LW26, §4.2 vs Appendix E]). §4.2 defines `ksk_i = h_i·f⁻¹ + g·s_i`, which gives
`c·f = Σ h_i g⁻¹(P_i) + f·Φ`, not the `c·f = g_h + Φ` that Appendix E uses. Appendix E's
identity holds for `ksk_i = (h_i + g·s_i)·f⁻¹`, i.e. `f·ksk_i = g·s_i + h_i`, which is
the NTRU form used by Klu22 and by [WWHZH26] (`NTRU_s(x)·s = x + e`). We formalize that key
(`IsGadget L f (ksk i) s_i`); the literal §4.2 key is `IsGadget L f (ksk i) (f·s_i)`, for
which `isNtru_packNtru_gen` gives message `f·Φ` instead.

Digits are unsigned (`Decomp.digits`, as in `NTRUnu.Defs`); [WWHZH26] uses the same gadget
`g_pack` with base `B_pack`.
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE YASHE

variable {Q N M : ℕ} [NeZero N] [NeZero M]

/-! ### Sums of NTRU ciphertexts -/

omit [NeZero N] in
/-- **Theorem** ([Klu22, Lemma 3], iterated addition). -/
theorem IsNtru.finsum {ι : Type*} (s : Finset ι) {f : Rz M} {c W : ι → Rq Q M} {E : ℤ}
    (h : ∀ i ∈ s, IsNtru f (c i) (W i) E) :
    IsNtru f (∑ i ∈ s, c i) (∑ i ∈ s, W i) (s.card * E) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun i => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine this.mono_le (le_of_eq ?_)
    push_cast; ring

omit [NeZero N] in
lemma coeff_intCast_mul_rq [Fact (1 < Q)] (z : ℤ) (p : Rq Q M) (k : Fin M) :
    coeff ((z : Rq Q M) * p) k = (z : ZMod Q) * coeff p k := by
  rw [← zsmul_eq_mul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]

/-! ### NTRU → NTRU packing ([LW26, §4.2 External Key Switching]) -/

/-- **Definition** ([LW26, Eq. (5)]). `P_i = Σ_k b̃_{k,i} X^k`, with
`b̃_{k,i} = ±b_{k,−i}` the scalar that multiplies `s_i` in `ct(b_k f_s)` (`ksScalar` of
[Klu22, Definition 4]). -/
noncomputable def packPoly (b : Fin M → Rq Q N) (i : Fin N) : Rq Q M :=
  ofCoeffs fun k => ksScalar (b k) 0 i

/-- **Algorithm** ([LW26, §4.2], `c(X) = Σ_i ⟨g⁻¹(P_i), ksk_i^ext⟩`). -/
noncomputable def packNtru (L : ℕ) {ℓ : ℕ} (ksk : Fin N → Fin ℓ → Rq Q M) (b : Fin M → Rq Q N) :
    Rq Q M :=
  ∑ i, NTRUnu.gmul L (ksk i) (packPoly b i)

/-- **Theorem** ([LW26, Eq. (5)], regrouping identity).
`Σ_i s_i P_i(X) = Σ_k ct(b_k f_s) X^k`. -/
theorem sum_scalar_mul_packPoly [Fact (1 < Q)] (fs : Rz N) (b : Fin M → Rq Q N) :
    ∑ i, ((coeff fs i : ℤ) : Rq Q M) * packPoly b i
      = ofCoeffs fun k => coeff (red Q fs * b k) 0 := by
  apply coeff_injective
  funext k
  rw [coeff_ofCoeffs, map_sum, Finset.sum_apply]
  simp only [coeff_intCast_mul_rq, packPoly, coeff_ofCoeffs]
  rw [coeff_mul_rq, negConv_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_red, ksScalar]; ring

/-- **Theorem** ([LW26, Appendix E], any gadget message). If `ksk_i` is a gadget encryption of
`V_i` under the target key `f` (noise `E_K`), the packed ciphertext encrypts `Σ_i V_i P_i`
with noise at most `N ℓ M (L−1) E_K`. -/
theorem isNtru_packNtru_gen [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {f : Rz M}
    {ksk : Fin N → Fin ℓ → Rq Q M} {V : Fin N → Rq Q M} {EK : ℤ}
    (hk : ∀ i, IsGadget L f (ksk i) (V i) EK) (b : Fin M → Rq Q N) :
    IsNtru f (packNtru L ksk b) (∑ i, V i * packPoly b i) (N * (ℓ * (M * (L - 1) * EK))) := by
  have := IsNtru.finsum Finset.univ (fun i _ => (hk i).gmul hL hQ (packPoly b i))
  simpa [packNtru, Finset.card_univ, Fintype.card_fin] using this

/-- **Theorem** ([LW26, §4.2 and Appendix E], worst case; key as in the note above). If each
source ciphertext satisfies `f_s·b_k = W_k + e_k` with `‖e_k‖_∞ ≤ E_b`, and `ksk_i` gadget-
encrypts `s_i = (f_s)_i` under `f` with noise `E_K`, then
`f·packNtru(b) = Σ_k (W_k)_0 X^k + e` with `‖e‖_∞ ≤ E_b + N ℓ M (L−1) E_K`. -/
theorem isNtru_packNtru [Fact (1 < Q)] {L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {fs : Rz N}
    {f : Rz M} {ksk : Fin N → Fin ℓ → Rq Q M} {EK : ℤ}
    (hk : ∀ i, IsGadget L f (ksk i) ((coeff fs i : ℤ) : Rq Q M) EK)
    {b W : Fin M → Rq Q N} {Eb : ℤ} (hb : ∀ k, IsNtru fs (b k) (W k) Eb) :
    IsNtru f (packNtru L ksk b) (ofCoeffs fun k => coeff (W k) 0)
      (Eb + N * (ℓ * (M * (L - 1) * EK))) := by
  obtain ⟨e, he, heb⟩ := isNtru_packNtru_gen hL hQ hk b
  rw [sum_scalar_mul_packPoly] at he
  choose eb heb' hbb using hb
  refine ⟨(ofCoeffs fun k => coeff (eb k) 0) + e, ?_, fun j => ?_⟩
  · rw [he, map_add, red_ofCoeffs]
    have : (ofCoeffs fun k => coeff (red Q fs * b k) 0)
        = (ofCoeffs fun k => coeff (W k) 0) + ofCoeffs fun k => ((coeff (eb k) 0 : ℤ) : ZMod Q) := by
      rw [← ofCoeffs_add]
      congr 1; funext k
      rw [heb' k, map_add, Pi.add_apply, coeff_red, Pi.add_apply]
    rw [this]; ring
  · rw [map_add, Pi.add_apply, coeff_ofCoeffs]
    exact le_trans (abs_add_le _ _) (add_le_add (hbb j 0) (heb j))

/-- **Theorem** ([Klu22, §4.2] with [LW26, §4.2]). Packing `M` NTRU-ν-um ciphertexts whose
lifts satisfy `f_s·b_k = Δ_Q(t)·w_k + e_k` gives one ciphertext under `f` whose coefficient
`k` decrypts to `(w_k)_0 mod t`, when `2(t E + r_t(Q) A) < Q` for the total noise
`E = E_b + N ℓ M (L−1) E_K` and `|(w_k)_0| ≤ A`. For bootstrap outputs `(w_k)_0` is the table
value `F(m_k)` (`isNtru_fbootstrap`, `lutPoly_window`). -/
theorem dec_packNtru [NeZero Q] [Fact (1 < Q)] {t : ℕ} [NeZero t] {L ℓ : ℕ} (hL : 0 < L)
    (hQ : Q ≤ L ^ ℓ) {fs : Rz N} {f : Rz M} {ksk : Fin N → Fin ℓ → Rq Q M} {EK : ℤ}
    (hk : ∀ i, IsGadget L f (ksk i) ((coeff fs i : ℤ) : Rq Q M) EK)
    {b : Fin M → Rq Q N} {w : Fin M → Rz N} {Eb A : ℤ}
    (hb : ∀ k, IsNtru fs (b k) (red Q (((scale Q t : ℤ) : Rz N) * w k)) Eb)
    (hw : ∀ k, |coeff (w k) 0| ≤ A)
    (hdec : 2 * ((t : ℤ) * (Eb + N * (ℓ * (M * (L - 1) * EK))) + scaleRem Q t * A) < Q)
    (k : Fin M) :
    dec t f (packNtru L ksk b) k = ((coeff (w k) 0 : ℤ) : ZMod t) := by
  have h := isNtru_packNtru hL hQ hk hb
  have hW : (ofCoeffs fun k => coeff (red Q (((scale Q t : ℤ) : Rz N) * w k)) 0 : Rq Q M)
      = red Q (((scale Q t : ℤ) : Rz M) * ofCoeffs fun k => coeff (w k) 0) := by
    rw [map_mul, red_ofCoeffs]
    apply coeff_injective; funext j
    rw [coeff_ofCoeffs, coeff_red, LTV.coeff_intCast_mul, map_intCast, coeff_intCast_mul_rq,
      coeff_ofCoeffs]
    push_cast; ring
  rw [hW] at h
  exact dec_of_isNtru h k (by rw [coeff_ofCoeffs]; exact hw k) (by rw [coeff_ofCoeffs]) hdec

/-! ### LWE → NTRU packing ([WWHZH26, Algorithm 2]) -/

/-- **Definition** ([WWHZH26, §4.2]). `A_j(X) = Σ_k a_{k,j} X^k`. -/
noncomputable def lweMaskPoly {n : ℕ} (c : Fin M → LWE.Ciphertext n Q) (j : Fin n) : Rq Q M :=
  ofCoeffs fun k => (c k).a j

/-- **Definition** ([WWHZH26, §4.2]). `b(X) = Σ_k b_k X^k`. -/
noncomputable def lweBodyPoly {n : ℕ} (c : Fin M → LWE.Ciphertext n Q) : Rq Q M :=
  ofCoeffs fun k => (c k).b

/-- **Algorithm** ([WWHZH26, Algorithm 2 `PACKING`]).
`c_d = Σ_{j,i} A_{j,i}·Pak.a_{j,i} + Σ_i b_i·Pak.b_i`. -/
noncomputable def packLwe {n : ℕ} (L : ℕ) {ℓ : ℕ} (pakA : Fin n → Fin ℓ → Rq Q M)
    (pakB : Fin ℓ → Rq Q M) (c : Fin M → LWE.Ciphertext n Q) : Rq Q M :=
  ∑ j, NTRUnu.gmul L (pakA j) (lweMaskPoly c j) + NTRUnu.gmul L pakB (lweBodyPoly c)

omit [NeZero N] in
/-- **Theorem** ([WWHZH26, Eq. (2)]). `b(X) − Σ_j z_j A_j(X) = Σ_k φ_z(c_k) X^k`. -/
theorem phase_packed [Fact (1 < Q)] {n : ℕ} (z : LWE.Secret n Q)
    (c : Fin M → LWE.Ciphertext n Q) :
    ∑ j, (-(algebraMap (ZMod Q) (Rq Q M) (z j))) * lweMaskPoly c j + lweBodyPoly c
      = ofCoeffs fun k => LWE.phase z (c k) := by
  apply coeff_injective; funext k
  rw [coeff_ofCoeffs, map_add, Pi.add_apply, map_sum, Finset.sum_apply]
  simp only [neg_mul, ← Algebra.smul_def, map_neg, map_smul, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, lweMaskPoly, lweBodyPoly, coeff_ofCoeffs, LWE.phase, dotProduct]
  rw [Finset.sum_neg_distrib]
  simp only [mul_comm (z _)]
  ring

omit [NeZero N] in
/-- **Theorem** ([WWHZH26, Theorem 1], worst case). If `Pak.a_j` gadget-encrypts `−z_j` and
`Pak.b` gadget-encrypts `1` under `s_d` (noise `E`), and `c_k` are LWE encryptions of `μ_k`
under `z` with noise `≤ B`, then `c_d·s_d = Σ_k μ_k X^k + e(X) + E_pack` with
`‖e + E_pack‖_∞ ≤ B + (n+1) ℓ M (L−1) E`. -/
theorem isNtru_packLwe [Fact (1 < Q)] {n L ℓ : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ) {sd : Rz M}
    {z : LWE.Secret n Q} {pakA : Fin n → Fin ℓ → Rq Q M} {pakB : Fin ℓ → Rq Q M} {E : ℤ}
    (hA : ∀ j, IsGadget L sd (pakA j) (-(algebraMap (ZMod Q) (Rq Q M) (z j))) E)
    (hB : IsGadget L sd pakB 1 E) {c : Fin M → LWE.Ciphertext n Q} {μ : Fin M → ZMod Q} {B : ℤ}
    (hc : ∀ k, IsLwe z (c k) (μ k) B) :
    IsNtru sd (packLwe L pakA pakB c) (ofCoeffs μ) (B + (n + 1) * (ℓ * (M * (L - 1) * E))) := by
  have h1 := IsNtru.finsum Finset.univ (fun j _ => (hA j).gmul hL hQ (lweMaskPoly c j))
  have h2 := hB.gmul hL hQ (lweBodyPoly c)
  have h3 := h1.add h2
  rw [one_mul, phase_packed, Finset.card_univ, Fintype.card_fin] at h3
  choose η hη hηb using hc
  obtain ⟨e, he, heb⟩ := h3
  refine ⟨(ofCoeffs η) + e, ?_, fun k => ?_⟩
  · rw [packLwe, he, map_add, red_ofCoeffs]
    have : (ofCoeffs fun k => LWE.phase z (c k)) = ofCoeffs μ + ofCoeffs fun k => ((η k : ℤ) : ZMod Q) := by
      rw [← ofCoeffs_add]; congr 1; funext k; rw [hη k]; rfl
    rw [this]; ring
  · rw [map_add, Pi.add_apply, coeff_ofCoeffs]
    refine le_trans (abs_add_le _ _) ?_
    have := heb k
    have := hηb k
    linarith

end FheSchemes.NTRU.NTRUnu
