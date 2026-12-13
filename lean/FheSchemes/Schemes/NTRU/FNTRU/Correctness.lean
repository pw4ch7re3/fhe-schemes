/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.FNTRU.Defs
import FheSchemes.Lattice.Decomp.IntLift

/-!
# Correctness of F-NTRU ([DS16, §3.1, §6])

* `bitDecompInv_bitDecompM` : `BitDecomp⁻¹(BitDecomp(v)) = v` when `q ≤ 2^ℓ`, hence
  `BitDecomp⁻¹ ∘ Flatten = BitDecomp⁻¹` ([DS16, §3]: "`Flatten` … does not change
  `BitDecomp⁻¹`").
* `isCt_enc` : a fresh ciphertext of `μ` has `e_i = g s_i + f e_i`, at most
  `N·B·B + N·(2B+1)·B` ([DS16, §6], "fresh noise" `B_0`).
* `dec_eq` : decryption is correct while `2(2E + |μ|(2B+1)) < q` ([DS16, §3.1]).
* `IsCt.add` : XOR, noise `E + E'` ([DS16, §6]).
* `IsCt.mult` : AND, noise `ℓ·N·E' + |μ'|·E` when the left ciphertext is flattened
  ([DS16, §6]: the right-hand noise is multiplied by a binary matrix, the left-hand noise only
  by the message, so the noise grows linearly along a left-to-right product chain).
  The recursion of [DS16, §6] writes `c'_j = Σ_k c_{(j,k)} c̃_k + c_j μ̃ + c̃_j μ + 2^j μ μ̃`;
  the term `c̃_j μ` does not occur (`BitDecomp⁻¹(C C̃) = C·(c̃ + μ̃ g)`), so the paper's bound is
  valid but not tight.
-/

namespace FheSchemes.NTRU.FNTRU

open NegacyclicRing NTRU Matrix Decomp

variable {q N : ℕ} [NeZero N] {ℓ : ℕ}

omit [NeZero N] in
lemma bitDecompInv_apply (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) (i : Fin ℓ) :
    bitDecompInv C i = ∑ j, C i j * (2 : Rq q N) ^ (j : ℕ) := rfl

/-- **Theorem** ([DS16, §3]). `BitDecomp⁻¹(BitDecomp(v)) = v` when `q ≤ 2^ℓ`. -/
theorem bitDecompInv_bitDecompM [Fact (1 < q)] (hq : q ≤ 2 ^ ℓ) (v : Fin ℓ → Rq q N) :
    bitDecompInv (bitDecompM v) = v := by
  funext i
  have := sum_digits_mul_powers (B := 2) hq (v i) 1
  rw [mul_one] at this
  rw [bitDecompInv_apply, ← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [bitDecompM, powers]

/-- **Theorem** ([DS16, §3]). `BitDecomp⁻¹(Flatten(C)) = BitDecomp⁻¹(C)`. -/
theorem bitDecompInv_flatten [Fact (1 < q)] (hq : q ≤ 2 ^ ℓ) (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) :
    bitDecompInv (flatten C) = bitDecompInv C :=
  bitDecompInv_bitDecompM hq _

omit [NeZero N] in
lemma bitDecompInv_add (C C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) :
    bitDecompInv (C + C') = bitDecompInv C + bitDecompInv C' :=
  add_mulVec _ _ _

omit [NeZero N] in
lemma bitDecompInv_mul (C C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) :
    bitDecompInv (C * C') = C *ᵥ bitDecompInv C' :=
  (mulVec_mulVec _ _ _).symm

/-- The digit matrix `BitDecomp(v)` reduces entrywise from `digitsZ`. -/
lemma bitDecompM_eq_red [Fact (1 < q)] (v : Fin ℓ → Rq q N) (i j : Fin ℓ) :
    bitDecompM v i j = red q (digitsZ 2 ℓ (v i) j) :=
  (red_digitsZ 2 ℓ (v i) j).symm

/-- **Theorem** (fresh ciphertexts, [DS16, §3.1, §6]). With `f = 2f' + 1` invertible,
`h = [2g f⁻¹]_q` and `f', g, s_i, e_i` of coefficients at most `B`, `Encrypt(μ)` satisfies
`IsCt` with `e_i = g s_i + f e_i`, of size at most `N·B·B + N·(2B+1)·B`. -/
theorem isCt_enc [NeZero q] [Fact (1 < q)] (hq : q ≤ 2 ^ ℓ) {f' g : Rz N} {s e : Fin ℓ → Rz N}
    {μ B : ℤ} (hf : IsUnit (red q (oddKey f'))) (hg : ∀ k, |coeff g k| ≤ B)
    (hf' : ∀ k, |coeff f' k| ≤ B) (hs : ∀ i k, |coeff (s i) k| ≤ B)
    (he : ∀ i k, |coeff (e i) k| ≤ B) :
    IsCt (oddKey f') (enc (dsprKey q f' g) μ s e) μ (N * B * B + N * (2 * B + 1) * B) := by
  refine ⟨fun i => g * s i + oddKey f' * e i, fun i => ?_, fun i k => ?_⟩
  · rw [enc, bitDecompInv_flatten hq, bitDecompInv_add, Pi.add_apply,
      bitDecompInv_bitDecompM hq, bitDecompInv, smul_mulVec, one_mulVec, Pi.smul_apply,
      LTV.enc, mul_add, mul_add, mul_add, ← mul_assoc _ (dsprKey q f' g),
      red_oddKey_mul_dsprKey hf]
    simp only [gadget, map_add, map_mul, map_intCast, map_ofNat, map_pow, Int.cast_zero, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [map_add, Pi.add_apply]
    have t1 := abs_coeff_mul_le hg (hs i) k
    have t2 := abs_coeff_mul_le (fun k => LTV.abs_coeff_oddKey_le hf' k) (he i) k
    exact le_trans (abs_add_le _ _) (by linarith)

/-- **Theorem** (decryption, [DS16, §3.1]). If `IsCt (2f'+1) C μ E` with `‖f'‖_∞ ≤ B` and
`2(2E + |μ|(2B+1)) < q`, then `Decrypt(C) = μ mod 2`. -/
theorem dec_eq [NeZero q] [Fact (1 < q)] [NeZero ℓ] {f' : Rz N}
    {C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)} {μ E B : ℤ} (h : IsCt (oddKey f') C μ E)
    (hf' : ∀ k, |coeff f' k| ≤ B) (hq : 2 * (2 * E + |μ| * (2 * B + 1)) < q) :
    dec (oddKey f') C = (μ : ZMod 2) := by
  obtain ⟨e, he, hb⟩ := h
  have h0 : ((0 : Fin ℓ) : ℕ) = 0 := rfl
  have hid : 2 * e 0 + ((2 ^ ((0 : Fin ℓ) : ℕ) * μ : ℤ) : Rz N) * oddKey f'
      = 2 * (e 0 + (μ : Rz N) * f') + (μ : Rz N) := by
    rw [h0, oddKey]; push_cast; ring
  refine LTV.dec_eq (E := 2 * E + |μ| * (2 * B + 1)) ⟨e 0 + (μ : Rz N) * f', ?_, fun k => ?_⟩ hq
  · rw [he, hid]
  · rw [← hid, h0, pow_zero, one_mul, map_add, Pi.add_apply, LTV.coeff_two_mul,
      LTV.coeff_intCast_mul]
    have t1 := hb 0 k
    have t2 := LTV.abs_coeff_oddKey_le hf' k
    have t3 : |μ| * |coeff (oddKey f') k| ≤ |μ| * (2 * B + 1) :=
      mul_le_mul_of_nonneg_left t2 (abs_nonneg _)
    calc _ ≤ |2 * coeff (e 0) k| + |μ * coeff (oddKey f') k| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith

/-- **Theorem** (XOR, [DS16, §6]). `Flatten(C + C')` encrypts `μ + μ'` with noise `E + E'`. -/
theorem IsCt.add [Fact (1 < q)] (hq : q ≤ 2 ^ ℓ) {f : Rz N} {C C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)}
    {μ μ' E E' : ℤ} (h : IsCt f C μ E) (h' : IsCt f C' μ' E') :
    IsCt f (FNTRU.add C C') (μ + μ') (E + E') := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  refine ⟨e + e', fun i => ?_, fun i k => ?_⟩
  · rw [FNTRU.add, bitDecompInv_flatten hq, bitDecompInv_add, Pi.add_apply, mul_add, he i,
      he' i, ← map_add]
    congr 1
    simp only [Pi.add_apply]; push_cast; ring
  · rw [Pi.add_apply, map_add, Pi.add_apply]
    exact le_trans (abs_add_le _ _) (add_le_add (hb i k) (hb' i k))

lemma abs_coeff_sum_le {ι : Type*} (s : Finset ι) (x : ι → Rz N) (A : ℤ)
    (hx : ∀ j ∈ s, ∀ k, |coeff (x j) k| ≤ A) (k : Fin N) :
    |coeff (∑ j ∈ s, x j) k| ≤ s.card * A := by
  rw [map_sum, Finset.sum_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc _ ≤ ∑ _j ∈ s, A := Finset.sum_le_sum fun j hj => hx j hj k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Theorem** (AND, [DS16, §6]). If `C = BitDecomp(v)` (e.g. `C` is a flattened
ciphertext), `Flatten(C·C')` encrypts `μ·μ'` with noise
`e''_i = Σ_j BitDecomp(v_i)_j e'_j + μ' e_i`, at most `ℓ·N·E' + |μ'|·E`. -/
theorem IsCt.mult [Fact (1 < q)] (hq : q ≤ 2 ^ ℓ) {f : Rz N} {v : Fin ℓ → Rq q N}
    {C' : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)} {μ μ' E E' : ℤ}
    (h : IsCt f (bitDecompM v) μ E) (h' : IsCt f C' μ' E') :
    IsCt f (FNTRU.mult (bitDecompM v) C') (μ * μ') (ℓ * N * E' + |μ'| * E) := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  set D : Fin ℓ → Fin ℓ → Rz N := fun i j => digitsZ 2 ℓ (v i) j
  have hrec : ∀ i, red q (∑ j, D i j * ((2 : Rz N) ^ (j : ℕ))) = v i := by
    intro i
    conv_rhs => rw [← bitDecompInv_bitDecompM hq v]
    rw [bitDecompInv_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_ofNat, bitDecompM_eq_red]
  refine ⟨fun i => ∑ j, D i j * e' j + (μ' : Rz N) * e i, fun i => ?_, fun i k => ?_⟩
  · have hv : v i = bitDecompInv (bitDecompM v) i := by rw [bitDecompInv_bitDecompM hq]
    have hl : red q f * bitDecompInv (FNTRU.mult (bitDecompM v) C') i
        = red q (∑ j, D i j * (2 * e' j + ((2 ^ (j : ℕ) * μ' : ℤ) : Rz N) * f)) := by
      rw [FNTRU.mult, bitDecompInv_flatten hq, bitDecompInv_mul, mulVec, dotProduct,
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← he' j, bitDecompM_eq_red]; ring
    have hsplit : ∑ j, D i j * (2 * e' j + ((2 ^ (j : ℕ) * μ' : ℤ) : Rz N) * f)
        = 2 * ∑ j, D i j * e' j + (μ' : Rz N) * f * ∑ j, D i j * (2 : Rz N) ^ (j : ℕ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have hμ : red q ((μ' : Rz N) * f) * v i
        = red q ((μ' : Rz N) * (2 * e i + ((2 ^ (i : ℕ) * μ : ℤ) : Rz N) * f)) := by
      rw [hv, map_mul, map_mul (red q) (μ' : Rz N), ← he i]; ring
    rw [hl, hsplit, map_add, map_mul (red q) ((μ' : Rz N) * f), hrec, hμ, ← map_add]
    congr 1
    push_cast; ring
  · have hD : ∀ j, ∀ k, |coeff (D i j) k| ≤ 1 := fun j k => by
      have := abs_coeff_digitsZ_le (by norm_num : 0 < 2) ℓ (v i) j k
      simpa using this
    have t1 := abs_coeff_sum_le Finset.univ (fun j => D i j * e' j) (N * 1 * E')
      (fun j _ k => abs_coeff_mul_le (hD j) (hb' j) k) k
    have t2 : |coeff ((μ' : Rz N) * e i) k| ≤ |μ'| * E := by
      rw [LTV.coeff_intCast_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i k) (abs_nonneg _)
    rw [map_add, Pi.add_apply]
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at t1
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (ℓ : ℤ) * (N * E') + |μ'| * E := add_le_add t1 t2
      _ = _ := by ring

/-- **Theorem.** Every F-NTRU ciphertext produced by `Encrypt`, XOR or AND is a digit
matrix, so `IsCt.mult` applies to any left factor. -/
theorem flatten_eq_bitDecompM (C : Matrix (Fin ℓ) (Fin ℓ) (Rq q N)) :
    flatten C = bitDecompM (bitDecompInv C) := rfl

end FheSchemes.NTRU.FNTRU
