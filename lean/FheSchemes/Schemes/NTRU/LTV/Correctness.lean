/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.LTV.Defs

/-!
# Correctness of LTV12 ([LTV12, §2.7, Claim 3.2.1])

* `dec_eq` : a ciphertext with multikey error `< q/2` decrypts to `m mod 2` ([LTV12, §2.7]:
  "this scheme is correct as long as there is no reduction modulo `q`").
* `isCt_enc` : a fresh encryption has error at most `2NB² + 2N(2B+1)B + (2B+1)` when `f'`, `g`,
  `s`, `e` have coefficients at most `B` ([LTV12, §2.7]). The paper states the larger bound
  `2nB²(2nB+1)(2B+1)`; ours implies it.
* `IsCt.add` : [LTV12, Claim 3.2.1] for addition. The paper multiplies `[f_K c]_q` by
  `f_{K∖K'}`; we allow any odd `G = 2G₀ + 1` with `G·F = G'·F'` (the joint key) and get
  error `N·A·E + N·A'·E'` when `‖G‖_∞ ≤ A`, `‖G'‖_∞ ≤ A'` (the paper: `2(nB)^N E`).
* `IsCt.mult` : [LTV12, Claim 3.2.1] before relinearization: `[F F' · c c']_q =
  (2e + m)(2e' + m')`, error at most `N·E·E'` ("`< nE²`").
* `IsCt.relin` : one relinearization step of [LTV12, proof of Claim 3.2.1]: if the joint key
  is `F_{j-1} = F_j·f` with `F_j = P·f`, then `c_j = ⟨Bit(c_{j-1}), ek⟩` decrypts under `F_j`
  with error `E + 2LN(N·A·B + N·A'·B)` where `‖P g‖_∞ ≤ A`, `‖F_j‖_∞ ≤ A'` and the evaluation
  key noise is bounded by `B` (the paper: `2⌈log q⌉ n²B²(nB)^{2N-j-1} + 2⌈log q⌉ nB(nB)^{2N-j}`
  for `P` a product of `2N - j - 1` keys).
-/

namespace FheSchemes.NTRU.LTV

open NegacyclicRing NTRU

variable {q N : ℕ} [NeZero N]

lemma coeff_two_mul (x : Rz N) (i : Fin N) : coeff (2 * x) i = 2 * coeff x i := by
  rw [two_mul, map_add, Pi.add_apply]; ring

lemma coeff_intCast_mul (m : ℤ) (x : Rz N) (i : Fin N) :
    coeff ((m : Rz N) * x) i = m * coeff x i := by
  rw [← zsmul_eq_mul, coeff_zsmul]

lemma coeff_oddKey (f' : Rz N) (i : Fin N) :
    coeff (oddKey f') i = 2 * coeff f' i + if (i : ℕ) = 0 then 1 else 0 := by
  rw [oddKey, map_add, Pi.add_apply, coeff_two_mul, ← Int.cast_one, coeff_intCast]

lemma abs_coeff_oddKey_le {f' : Rz N} {B : ℤ} (hf : ∀ i, |coeff f' i| ≤ B) (i : Fin N) :
    |coeff (oddKey f') i| ≤ 2 * B + 1 := by
  rw [coeff_oddKey]
  obtain ⟨h1, h2⟩ := abs_le.mp (hf i)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **Theorem** (decryption, [LTV12, §2.7]). If the multikey error is below `q/2`,
decryption with the joint key returns `m mod 2`. -/
theorem dec_eq [NeZero q] [Fact (1 < q)] {F : Rz N} {c : Rq q N} {m E : ℤ}
    (h : IsCt F c m E) (hE : 2 * E < q) : dec F c = (m : ZMod 2) := by
  obtain ⟨e, hc, hb⟩ := h
  have hsmall : 2 * |coeff (2 * e + (m : Rz N)) 0| < (q : ℤ) := by linarith [hb 0]
  unfold dec
  rw [hc, coeff_red, centered_intCast_of_small hsmall, map_add, Pi.add_apply, coeff_two_mul,
    coeff_intCast]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  push_cast
  rw [show ((2 : ZMod 2)) = 0 from h2]
  simp

/-- **Theorem** (fresh ciphertexts, [LTV12, §2.7]). With `f = 2f' + 1` invertible in `R_q`,
`h = [2g f⁻¹]_q` and `f', g, s, e` of coefficients at most `B`, `Enc(h, m)` (`|m| ≤ 1`) has
error `2gs + 2fe + fm`, of size at most `2NB² + 2N(2B+1)B + (2B+1)`. -/
theorem isCt_enc [NeZero q] [Fact (1 < q)] {f' g s e : Rz N} {m B : ℤ}
    (hf : IsUnit (red q (oddKey f'))) (hf' : ∀ i, |coeff f' i| ≤ B) (hg : ∀ i, |coeff g i| ≤ B)
    (hs : ∀ i, |coeff s i| ≤ B) (he : ∀ i, |coeff e i| ≤ B) (hm : |m| ≤ 1) :
    IsCt (oddKey f') (enc (dsprKey q f' g) m s e) m
      (N * (2 * B) * B + N * (2 * (2 * B + 1)) * B + (2 * B + 1)) := by
  have hid : 2 * (g * s + oddKey f' * e + (m : Rz N) * f') + (m : Rz N)
      = 2 * g * s + 2 * oddKey f' * e + (m : Rz N) * oddKey f' := by
    unfold oddKey; ring
  refine ⟨g * s + oddKey f' * e + (m : Rz N) * f', ?_, ?_⟩
  · rw [enc, mul_add, mul_add, ← mul_assoc, red_oddKey_mul_dsprKey hf, hid]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    ring
  · intro i
    rw [hid, map_add, map_add, Pi.add_apply, Pi.add_apply, coeff_intCast_mul]
    have h2g : ∀ j, |coeff (2 * g) j| ≤ 2 * B := fun j => by
      rw [coeff_two_mul, abs_mul]; norm_num; exact hg j
    have h2f : ∀ j, |coeff (2 * oddKey f') j| ≤ 2 * (2 * B + 1) := fun j => by
      rw [coeff_two_mul, abs_mul]; norm_num; exact abs_coeff_oddKey_le hf' j
    have t1 := abs_coeff_mul_le h2g hs i
    have t2 := abs_coeff_mul_le h2f he i
    have t3 : |m * coeff (oddKey f') i| ≤ 2 * B + 1 := by
      rw [abs_mul]
      have := abs_coeff_oddKey_le hf' i
      calc |m| * |coeff (oddKey f') i| ≤ 1 * (2 * B + 1) :=
            mul_le_mul hm this (abs_nonneg _) zero_le_one
        _ = 2 * B + 1 := one_mul _
    calc _ ≤ |coeff (2 * g * s) i + coeff (2 * oddKey f' * e) i| + |m * coeff (oddKey f') i| :=
          abs_add_le _ _
      _ ≤ |coeff (2 * g * s) i| + |coeff (2 * oddKey f' * e) i| + |m * coeff (oddKey f') i| := by
          linarith [abs_add_le (coeff (2 * g * s) i) (coeff (2 * oddKey f' * e) i)]
      _ ≤ _ := by linarith

/-- **Theorem** (homomorphic addition, [LTV12, Claim 3.2.1]). If `G = 2G₀ + 1` and
`G' = 2G₀' + 1` complete the keys of `c` and `c'` to the same joint key `G·F = G'·F'`, then
`c + c'` encrypts `m + m'` under `G·F` with error at most `N·A·E + N·A'·E'`. -/
theorem IsCt.add {F F' G₀ G₀' : Rz N} {c c' : Rq q N} {m m' E E' A A' : ℤ}
    (h : IsCt F c m E) (h' : IsCt F' c' m' E') (hK : oddKey G₀ * F = oddKey G₀' * F')
    (hG : ∀ i, |coeff (oddKey G₀) i| ≤ A) (hG' : ∀ i, |coeff (oddKey G₀') i| ≤ A') :
    IsCt (oddKey G₀ * F) (LTV.add c c') (m + m') (N * A * E + N * A' * E') := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  have hid : 2 * (oddKey G₀ * e + G₀ * m + oddKey G₀' * e' + G₀' * m') + ((m + m' : ℤ) : Rz N)
      = oddKey G₀ * (2 * e + m) + oddKey G₀' * (2 * e' + m') := by
    unfold oddKey; push_cast; ring
  refine ⟨oddKey G₀ * e + G₀ * m + oddKey G₀' * e' + G₀' * m', ?_, ?_⟩
  · have e1 : red q (oddKey G₀ * F) * c = red q (oddKey G₀ * (2 * e + (m : Rz N))) := by
      rw [map_mul, map_mul, mul_assoc, he]
    have e2 : red q (oddKey G₀ * F) * c' = red q (oddKey G₀' * (2 * e' + (m' : Rz N))) := by
      rw [hK, map_mul, map_mul, mul_assoc, he']
    show red q (oddKey G₀ * F) * (c + c') = _
    rw [mul_add, e1, e2, ← map_add, hid]
  · intro i
    rw [hid, map_add, Pi.add_apply]
    have t1 := abs_coeff_mul_le hG hb i
    have t2 := abs_coeff_mul_le hG' hb' i
    exact le_trans (abs_add_le _ _) (by linarith)

/-- **Theorem** (homomorphic multiplication, [LTV12, Claim 3.2.1], before relinearization).
`c·c'` encrypts `m·m'` under `F·F'` with error `(2e + m)(2e' + m')`, at most `N·E·E'`. -/
theorem IsCt.mult {F F' : Rz N} {c c' : Rq q N} {m m' E E' : ℤ}
    (h : IsCt F c m E) (h' : IsCt F' c' m' E') :
    IsCt (F * F') (LTV.mult c c') (m * m') (N * E * E') := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨e', he', hb'⟩ := h'
  have hid : 2 * (2 * e * e' + e * m' + (m : Rz N) * e') + ((m * m' : ℤ) : Rz N)
      = (2 * e + m) * (2 * e' + m') := by
    push_cast; ring
  refine ⟨2 * e * e' + e * m' + (m : Rz N) * e', ?_, ?_⟩
  · show red q (F * F') * (c * c') = _
    rw [hid, map_mul (red q) (2 * e + _), ← he, ← he', map_mul]; ring
  · intro i
    rw [hid]
    exact abs_coeff_mul_le hb hb' i

/-- **Theorem** (one relinearization step, [LTV12, proof of Claim 3.2.1]). Let `f = 2f' + 1`
be invertible in `R_q`, `h = [2g f⁻¹]_q`, `ek = [h s̃ + 2ẽ + Pow(f)]_q` with `q ≤ 2^L`, and let
`c` encrypt `m` under `F_{j-1} = F_j·f` where `F_j = P·f`. Then `⟨Bit(c), ek⟩` encrypts `m`
under `F_j` with error at most `E + 2LN(N·A·B + N·A'·B)`, where `‖P g‖_∞ ≤ A`,
`‖F_j‖_∞ ≤ A'` and `s̃, ẽ` have coefficients at most `B`. -/
theorem IsCt.relin [NeZero q] [Fact (1 < q)] {L : ℕ} {f' g P : Rz N} {s e : Fin L → Rz N}
    {c : Rq q N} {m E A A' B : ℤ} (hL : q ≤ 2 ^ L) (hf : IsUnit (red q (oddKey f')))
    (h : IsCt (P * oddKey f' * oddKey f') c m E)
    (hPg : ∀ i, |coeff (P * g) i| ≤ A) (hFj : ∀ i, |coeff (P * oddKey f') i| ≤ A')
    (hs : ∀ τ i, |coeff (s τ) i| ≤ B) (he : ∀ τ i, |coeff (e τ) i| ≤ B) :
    IsCt (P * oddKey f') (LTV.relin (evalKey L (dsprKey q f' g) (oddKey f') s e) c) m
      (E + 2 * L * N * (N * A * B + N * A' * B)) := by
  obtain ⟨μe, hμ, hb⟩ := h
  set f := oddKey f'
  set X : Fin L → Rz N := fun τ => P * g * s τ + P * f * e τ
  have hid : 2 * (μe + ∑ τ, Decomp.digitsZ 2 L c τ * X τ) + (m : Rz N)
      = (2 * μe + m) + ∑ τ, Decomp.digitsZ 2 L c τ * (2 * X τ) := by
    rw [mul_add, Finset.mul_sum]
    have : ∀ τ ∈ Finset.univ, 2 * (Decomp.digitsZ 2 L c τ * X τ) = Decomp.digitsZ 2 L c τ * (2 * X τ) :=
      fun τ _ => by ring
    rw [Finset.sum_congr rfl this]; ring
  refine ⟨μe + ∑ τ, Decomp.digitsZ 2 L c τ * X τ, ?_, ?_⟩
  · have hek : ∀ τ, red q (P * f) * evalKey L (dsprKey q f' g) f s e τ
        = red q (2 * X τ) + Decomp.powers 2 L (red q (P * f * f)) τ := by
      intro τ
      have hfh := red_oddKey_mul_dsprKey (g := g) hf
      simp only [evalKey, Decomp.powers, X]
      calc red q (P * f) * (dsprKey q f' g * red q (s τ) + red q (2 * e τ)
              + (2 : Rq q N) ^ (τ : ℕ) * red q f)
          = red q P * (red q f * dsprKey q f' g) * red q (s τ) + red q (P * f) * red q (2 * e τ)
              + (2 : Rq q N) ^ (τ : ℕ) * (red q (P * f) * red q f) := by
            rw [map_mul]; ring
        _ = _ := by
            rw [hfh]; simp only [map_mul, map_add, map_ofNat]; ring
    have hsum : red q (P * f) * LTV.relin (evalKey L (dsprKey q f' g) f s e) c
        = red q (∑ τ, Decomp.digitsZ 2 L c τ * (2 * X τ)) + c * red q (P * f * f) := by
      rw [LTV.relin, Finset.mul_sum]
      have : ∀ τ ∈ Finset.univ, red q (P * f)
            * (Decomp.digits 2 L c τ * evalKey L (dsprKey q f' g) f s e τ)
          = red q (Decomp.digitsZ 2 L c τ * (2 * X τ))
            + Decomp.digits 2 L c τ * Decomp.powers 2 L (red q (P * f * f)) τ := by
        intro τ _
        have hc : red q (P * f) * (Decomp.digits 2 L c τ * evalKey L (dsprKey q f' g) f s e τ)
            = Decomp.digits 2 L c τ * (red q (P * f) * evalKey L (dsprKey q f' g) f s e τ) := by
          ring
        rw [hc, hek, mul_add, map_mul (red q) (Decomp.digitsZ 2 L c τ), Decomp.red_digitsZ]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, map_sum,
        Decomp.sum_digits_mul_powers (by exact_mod_cast hL)]
    rw [hsum, mul_comm c, hμ, ← map_add, hid, add_comm]
  · intro i
    rw [hid, map_add, Pi.add_apply, map_sum, Finset.sum_apply]
    have hX : ∀ τ j, |coeff (2 * X τ) j| ≤ 2 * (N * A * B + N * A' * B) := by
      intro τ j
      rw [coeff_two_mul, abs_mul, map_add, Pi.add_apply]
      have t1 := abs_coeff_mul_le hPg (hs τ) j
      have t2 := abs_coeff_mul_le hFj (he τ) j
      norm_num
      exact le_trans (abs_add_le _ _) (by linarith)
    have hterm : ∀ τ, |coeff (Decomp.digitsZ 2 L c τ * (2 * X τ)) i|
        ≤ N * ((2 : ℕ) - 1) * (2 * (N * A * B + N * A' * B)) :=
      fun τ => abs_coeff_mul_le (Decomp.abs_coeff_digitsZ_le (B := 2) (by norm_num) L c τ) (hX τ) i
    have hS : |∑ τ, coeff (Decomp.digitsZ 2 L c τ * (2 * X τ)) i|
        ≤ ∑ _τ : Fin L, N * ((2 : ℕ) - 1) * (2 * (N * A * B + N * A' * B)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ _ => hterm τ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS
    have := hb i
    calc _ ≤ |coeff (2 * μe + (m : Rz N)) i| + |∑ τ, coeff (Decomp.digitsZ 2 L c τ * (2 * X τ)) i| :=
          abs_add_le _ _
      _ ≤ _ := by norm_num at hS; nlinarith

end FheSchemes.NTRU.LTV
