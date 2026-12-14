/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Correctness

/-!
# DGHV with compressed public key ([CNT12, §3])

[CNT12] = Coron, Naccache, Tibouchi, *Public Key Compression and Modulus Switching for Fully
Homomorphic Encryption over the Integers* (ePrint 2011/440), §3.1. It improves the
quadratic-form compression of [CMNT11] (ePrint 2011/441): the public key stores only the
small corrections `δ_i`, and the `x_i` are recomputed from a pseudo-random seed.

* **KeyGen**: "Pick a random odd integer `q_0 ∈ [0, 2^γ/p)` and let `x_0 = q_0·p`. ... Use
  `f(se)` to generate a set of integers `χ_i ∈ [0, 2^γ)` for `1 ≤ i ≤ τ`. ... compute
  `δ_i = ⟨χ_i⟩_p + ξ_i·p − r_i` where `r_i ← ℤ ∩ (−2^ρ, 2^ρ)` and `ξ_i ← ℤ ∩ [0, 2^{λ+η}/p)`.
  ... `x_i = χ_i − δ_i`. Let `pk = (se, x_0, δ_1, …, δ_τ)`." The PRNG output `χ = f(se)` is
  kept abstract: the public key stores the function `χ` (in place of `se`).
* **Encrypt**: "Choose a random integer vector `b = (b_i) ∈ [0, 2^α)^τ` and a random integer
  `r` in `(−2^{ρ'}, 2^{ρ'})`. Output `c = m + 2r + 2Σ b_i·x_i mod x_0`."
* **Evaluate** and **Decrypt** are those of DGHV.

`x_def` shows `x_i = (⌊χ_i/p⌋ − ξ_i)·p + r_i`, so the `x_i` are again near-multiples of `p`.
`enc_noise` is the correctness counterpart of [DGHV10, Lemma A.1]; since `x_0 = q_0·p` is
exact, the reduction mod `x_0` adds no noise.

**Note on the parameter list.** [CNT12, §3.1] lists "`η ≥ ρ + α + 2 + log₂ τ` for correct
decryption"; this bounds `2Σ b_i r_i` but not `2r`, which has `ρ' + 1 > ρ + α + 1` bits. The
noise is `|m + 2r| + 2τ·2^{α+ρ}` (`enc_noise`).

The statistical part of [CNT12, Lemma 1] (the `(χ, δ, x)` distributions are `O(2^{−λ})`
close) is in `Variants/CompressedKeySecurity`.
-/

namespace FheSchemes.DGHV.CNT12

open MvPolynomial

variable {τ : ℕ}

/-- **Algorithm** (KeyGen correction, [CNT12, §3.1]): `δ_i = ⟨χ_i⟩_p + ξ_i·p − r_i`. -/
def delta (p : ℕ) (χ ξ r : ℤ) : ℤ := χ % p + ξ * p - r

/-- **Lemma.** `x_i = χ_i − δ_i = (⌊χ_i/p⌋ − ξ_i)·p + r_i`. -/
theorem x_def (p : ℕ) (χ ξ r : ℤ) : χ - delta p χ ξ r = (χ / p - ξ) * p + r := by
  rw [delta]
  have := Int.emod_add_mul_ediv χ p
  linarith

/-- **Definition** (compressed public key, [CNT12, §3.1]): `χ = f(se)`, `x_0 = q_0·p` and
the corrections `δ_i`. -/
structure PublicKey (τ : ℕ) where
  /-- The pseudo-random integers `χ_i = f(se)_i`. -/
  χ : Fin τ → ℤ
  /-- `x_0`. -/
  x0 : ℤ
  /-- The corrections `δ_i`. -/
  δ : Fin τ → ℤ

/-- The recomputed `x_i = χ_i − δ_i` ([CNT12, §3.1, Encrypt]). -/
def PublicKey.x (pk : PublicKey τ) (i : Fin τ) : ℤ := pk.χ i - pk.δ i

/-- **Algorithm** (KeyGen, [CNT12, §3.1]) from coins: `p`, odd `q_0`, `χ = f(se)`, `ξ`, `r`. -/
def keyGen (p : ℕ) (q0 : ℤ) (χ ξ r : Fin τ → ℤ) : PublicKey τ :=
  ⟨χ, q0 * p, fun i => delta p (χ i) (ξ i) (r i)⟩

/-- **Algorithm** (Encrypt, [CNT12, §3.1]) with coins `b ∈ [0, 2^α)^τ` and `r`. -/
noncomputable def enc (pk : PublicKey τ) (m : ZMod 2) (b : Fin τ → ℤ) (r : ℤ) : ℤ :=
  centered ((((m.val : ℤ) + 2 * r + 2 * ∑ i, b i * pk.x i : ℤ)) : ZMod pk.x0.toNat)

/-- **Correctness of Encrypt** ([CNT12, §3.1], counterpart of [DGHV10, Lemma A.1]): a fresh
ciphertext is `c = a·p + n` with `n ≡ m (mod 2)` and `|n| ≤ |m + 2r| + 2τ·2^α·2^ρ`. -/
theorem enc_noise {p α ρ : ℕ} (q0 : ℤ) (hq0 : 0 < q0) (hp : 0 < p) (χ ξ rr : Fin τ → ℤ)
    (hrr : ∀ i, |rr i| < 2 ^ ρ) (m : ZMod 2) {b : Fin τ → ℤ}
    (hb : ∀ i, 0 ≤ b i ∧ b i < 2 ^ α) (r : ℤ) :
    ∃ a n : ℤ, enc (keyGen p q0 χ ξ rr) m b r = a * p + n ∧ (n : ZMod 2) = m ∧
      |n| ≤ |(m.val : ℤ) + 2 * r| + 2 * τ * 2 ^ α * 2 ^ ρ := by
  set pk := keyGen p q0 χ ξ rr
  have hx0 : 0 < pk.x0 := by simp only [pk, keyGen]; positivity
  have hcast : ((pk.x0.toNat : ℕ) : ℤ) = pk.x0 := Int.toNat_of_nonneg hx0.le
  set T : ℤ := (m.val : ℤ) + 2 * r + 2 * ∑ i, b i * pk.x i with hT
  obtain ⟨k, hkc⟩ := centered_eq_add_mul (q := pk.x0.toNat) T
  rw [hcast] at hkc
  have hxi : ∀ i, pk.x i = (χ i / p - ξ i) * p + rr i := fun i => x_def p _ _ _
  refine ⟨2 * ∑ i, b i * (χ i / p - ξ i) + k * q0, (m.val : ℤ) + 2 * r + 2 * ∑ i, b i * rr i,
    ?_, ?_, ?_⟩
  · show centered (T : ZMod pk.x0.toNat) = _
    rw [hkc, hT]
    simp_rw [hxi]
    simp only [pk, keyGen]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  · push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul, add_zero, add_zero]
    exact ZMod.natCast_zmod_val m
  · have hs : |∑ i, b i * rr i| ≤ τ * 2 ^ α * 2 ^ ρ := by
      calc |∑ i, b i * rr i| ≤ ∑ i, |b i * rr i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin τ, (2 : ℤ) ^ α * 2 ^ ρ := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hb i).1]
            exact mul_le_mul (hb i).2.le (hrr i).le (abs_nonneg _) (by positivity)
        _ = τ * 2 ^ α * 2 ^ ρ := by simp [Finset.sum_const]; ring
    have := abs_add_le ((m.val : ℤ) + 2 * r) (2 * ∑ i, b i * rr i)
    rw [abs_mul, abs_two] at this
    linarith

/-- **Correctness for permitted circuits** ([CNT12, §3.1] "Evaluate and Decrypt: same as in
the original DGHV scheme"): if fresh noise stays below `2^{ρ'+2}`, i.e.
`2τ·2^{α+ρ} ≤ 2^{ρ'+1}` and `|r_i| < 2^{ρ'}`, [DGHV10, Lemma 3.3] carries over. -/
theorem dec_eval_enc {p α ρ ρ' η t : ℕ} [NeZero p] (q0 : ℤ) (hq0 : 0 < q0) (χ ξ rr : Fin τ → ℤ)
    (hrr : ∀ i, |rr i| < 2 ^ ρ) (hτ : 2 * τ * 2 ^ α * 2 ^ ρ ≤ 2 ^ (ρ' + 1))
    (hpη : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    (m : Fin t → ZMod 2) {b : Fin t → Fin τ → ℤ} (hb : ∀ j i, 0 ≤ b j i ∧ b j i < 2 ^ α)
    {r : Fin t → ℤ} (hr : ∀ j, |r j| < 2 ^ ρ') :
    dec p (eval f fun j => enc (keyGen p q0 χ ξ rr) (m j) (b j) (r j)) = evalPlain f m := by
  choose a n h1 h2 h3 using fun j =>
    enc_noise q0 hq0 (NeZero.pos p) χ ξ rr hrr (m j) (hb j) (r j)
  refine dec_eval hf h1 (fun j => ?_) h2 hpη
  have hm : (m j).val ≤ 1 := by have := ZMod.val_lt (m j); omega
  have hmr : |((m j).val : ℤ) + 2 * r j| < 2 ^ (ρ' + 1) := by
    have h1 : |r j| ≤ 2 ^ ρ' - 1 := by have := hr j; omega
    have := abs_add_le ((m j).val : ℤ) (2 * r j)
    rw [abs_mul, abs_two, abs_of_nonneg (show (0 : ℤ) ≤ ((m j).val : ℤ) by positivity)] at this
    have : ((m j).val : ℤ) ≤ 1 := by exact_mod_cast hm
    rw [pow_succ]; linarith
  have hτ' : ((2 * τ * 2 ^ α * 2 ^ ρ : ℕ) : ℤ) ≤ 2 ^ (ρ' + 1) := by exact_mod_cast hτ
  push_cast at hτ'
  have := h3 j
  rw [pow_succ _ (ρ' + 1)]; linarith

end FheSchemes.DGHV.CNT12
