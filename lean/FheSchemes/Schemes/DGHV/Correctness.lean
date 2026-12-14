/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Algorithms

/-!
# DGHV correctness ([DGHV10, §3.2 and Appendix A])

* `keyGen_keyInv`: KeyGen's output satisfies `KeyInv` (used in the proof of Lemma A.1:
  "Since `|x_0| ≥ |x_i|`", "`x_i = q_i·p + r_i`").
* `enc_noise` — **Lemma A.1**: a fresh ciphertext is `c = a·p + (2b + m)`.
* `permitted_of_l1` — **Lemma 3.5**: `|f⃗|·(2^{ρ'+2})^d ≤ 2^{η−4}` makes `f` permitted.
* `eval_noise` — **Lemma A.2**: after Evaluate, `c = a·p + (2b + m)` with `|2b + m| ≤ p/8`.
* `dec_eval_enc` — **Lemma 3.3**: the scheme is correct for permitted circuits.

**Differences from the paper (Lemma A.1).** The paper states `|2b + m| ≤ τ·2^{ρ+3}`, with
proof "`c = m + 2r + Σ_{i∈S} x_i + k·x_0` for some `|k| ≤ τ`" and "`x_i = q_i·p + 2r_i`".
Encryption adds `2Σ x_i`, so `|k| ≤ 2τ + 1`; only `r_p(x_0)` is known to be even; and the
term `2r` has size `2^{ρ'+1}`, which the bound `τ·2^{ρ+3}` omits. We prove
`|2b + m| ≤ |m + 2r| + (4τ+1)·2^ρ`, hence `|2b + m| < 2^{ρ'+2}` when
`(4τ+1)·2^ρ ≤ 2^{ρ'+1}`, which is the bound of [DGHV10, Remark 3.4] ("fresh ciphertexts
output by Encrypt have noise at most `2^{ρ'+2}`") and what Lemma A.2 actually needs
(permitted circuits are defined for inputs below `2^{α(ρ'+2)}`).
-/

namespace FheSchemes.DGHV

open MvPolynomial

variable {τ t : ℕ}

/-! ### KeyGen -/

/-- `r_p(q·p + r) = r` for small `r`. -/
lemma rp_mul_add {p : ℕ} [NeZero p] (q r : ℤ) (hr : 2 * |r| < p) : rp p (q * p + r) = r := by
  rw [rp, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add]
  exact centered_intCast_of_small hr

/-- **Lemma** (KeyGen's output satisfies `KeyInv`). Coins: `x_i = q_i·p + r_i` with
`q_i ≥ 0` and `|r_i| < 2^ρ` (as for samples of `D_{γ,ρ}(p)`, see
`ApproxGCD.mem_support_dist`), and `p ≥ 2^{ρ+1}` (true as `η > ρ + 1`). Since `x_0` is odd
while `r_p(x_0)` is even, `q_0 ≥ 1`, so `x_0 > 2^ρ > |x_i|` whenever `x_i < 0`. -/
theorem keyGen_keyInv {ρ p : ℕ} (hp : 2 ^ (ρ + 1) ≤ p) {xs : Fin (τ + 1) → ℤ}
    (hxs : ∀ i, ∃ q r : ℤ, xs i = q * p + r ∧ 0 ≤ q ∧ |r| < 2 ^ ρ) {pk : PublicKey τ}
    (hpk : keyGen p xs = some pk) : KeyInv ρ p pk := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have : NeZero p := ⟨hp0.ne'⟩
  have hpZ : (2 : ℤ) ^ (ρ + 1) ≤ p := by exact_mod_cast hp
  unfold keyGen at hpk
  split_ifs at hpk with hcond
  cases hpk
  obtain ⟨hodd, heven⟩ := hcond
  have hys : ∀ i, ∃ q r : ℤ, relabel xs i = q * p + r ∧ 0 ≤ q ∧ |r| < 2 ^ ρ := fun i => hxs _
  have hmax : ∀ i, relabel xs i ≤ relabel xs 0 := by
    intro i
    simp only [relabel, Function.comp, Equiv.swap_apply_left]
    exact le_argmax xs _
  obtain ⟨q0, r0, h0, hq0, hr0⟩ := hys 0
  have hr0' : 2 * |r0| < p := by
    have : (2 : ℤ) * 2 ^ ρ = 2 ^ (ρ + 1) := by ring
    linarith
  have hrp : rp p (relabel xs 0) = r0 := by rw [h0]; exact rp_mul_add q0 r0 hr0'
  rw [hrp] at heven
  -- `q_0 ≠ 0`, otherwise `x_0 = r_0` would be both odd and even
  have hq0' : 1 ≤ q0 := by
    rcases (show q0 = 0 ∨ 1 ≤ q0 by omega) with h | h
    · rw [h0, h, zero_mul, zero_add] at hodd
      exact absurd heven (Int.not_even_iff_odd.mpr hodd)
    · exact h
  have hx0 : (2 : ℤ) ^ ρ < relabel xs 0 := by
    rw [h0]
    have : (p : ℤ) ≤ q0 * p := le_mul_of_one_le_left (by positivity) hq0'
    have h2 : (2 : ℤ) ^ (ρ + 1) = 2 * 2 ^ ρ := by ring
    cases abs_lt.mp hr0; linarith
  refine ⟨by simp only; linarith [pow_pos (two_pos (α := ℤ)) ρ], ⟨q0, r0, h0, hr0, heven⟩,
    fun i => ?_, fun i => ?_⟩
  · obtain ⟨q, r, h, -, hr⟩ := hys i.succ
    exact ⟨q, r, h, hr⟩
  · obtain ⟨q, r, h, hq, hr⟩ := hys i.succ
    have hle := hmax i.succ
    simp only
    rw [abs_le]
    refine ⟨?_, hle⟩
    have : 0 ≤ q * p := mul_nonneg hq (by positivity)
    cases abs_lt.mp hr; linarith

/-! ### Lemma A.1 (fresh ciphertexts) -/

/-- **Lemma A.1** ([DGHV10, App. A], corrected bound, see the module docstring). A fresh
ciphertext is `c = a·p + n` with `n ≡ m (mod 2)` and `|n| ≤ |m + 2r| + (4τ+1)·2^ρ`.
The hypothesis `2|m + 2r| ≤ x_0` keeps the reduction mod `x_0` to `|k| ≤ 2τ + 1`. -/
theorem enc_noise {ρ p : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk) (m : ZMod 2)
    (S : Finset (Fin τ)) (r : ℤ) (hsmall : 2 * |(m.val : ℤ) + 2 * r| ≤ pk.x0) :
    ∃ a n : ℤ, enc pk m S r = a * p + n ∧ (n : ZMod 2) = m ∧
      |n| ≤ |(m.val : ℤ) + 2 * r| + (4 * τ + 1) * 2 ^ ρ := by
  have hx0 := hk.x0_pos
  have hcast : ((pk.x0.toNat : ℕ) : ℤ) = pk.x0 := Int.toNat_of_nonneg hx0.le
  have : NeZero pk.x0.toNat := ⟨by omega⟩
  set T : ℤ := (m.val : ℤ) + 2 * r + 2 * ∑ i ∈ S, pk.x i with hT
  -- `c = T + k·x_0` with `|c| ≤ x_0/2`
  obtain ⟨k, hkc⟩ := centered_eq_add_mul (q := pk.x0.toNat) T
  have hc2 := centered_mul_two_mem_Ioc (T : ZMod pk.x0.toNat)
  rw [hcast] at hkc hc2
  have hcdef : enc pk m S r = centered (T : ZMod pk.x0.toNat) := rfl
  -- `|k| ≤ 2τ + 1`
  have hsum : |∑ i ∈ S, pk.x i| ≤ τ * pk.x0 := by
    calc |∑ i ∈ S, pk.x i| ≤ ∑ i ∈ S, |pk.x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, pk.x0 := Finset.sum_le_sum fun i _ => hk.le_x0 i
      _ = S.card * pk.x0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ τ * pk.x0 := by
        have : (S.card : ℤ) ≤ τ := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
        exact mul_le_mul_of_nonneg_right this hx0.le
  have hTb : 2 * |T| ≤ (4 * τ + 1) * pk.x0 := by
    have := abs_add_le ((m.val : ℤ) + 2 * r) (2 * ∑ i ∈ S, pk.x i)
    rw [abs_mul, abs_two] at this
    rw [hT]; linarith
  have hk_le : |k| ≤ 2 * τ + 1 := by
    have h1 : 2 * |k * pk.x0| ≤ (4 * τ + 2) * pk.x0 := by
      have : k * pk.x0 = centered (T : ZMod pk.x0.toNat) - T := by linarith
      rw [this]
      have := abs_sub (centered (T : ZMod pk.x0.toNat)) T
      have hca : 2 * |centered (T : ZMod pk.x0.toNat)| ≤ pk.x0 := by
        obtain ⟨h1, h2⟩ := hc2
        rcases abs_cases (centered (T : ZMod pk.x0.toNat)) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
      linarith
    rw [abs_mul, abs_of_pos hx0] at h1
    by_contra hcon
    push Not at hcon
    nlinarith
  -- substitute `x_i = q_i·p + r_i` and `x_0 = q_0·p + r_0`
  choose q rr hq using hk.near
  obtain ⟨q0, r0, h0, hr0, s0, hs0⟩ := hk.near0
  refine ⟨2 * ∑ i ∈ S, q i + k * q0,
    (m.val : ℤ) + 2 * (r + ∑ i ∈ S, rr i + k * s0), ?_, ?_, ?_⟩
  · rw [hcdef, hkc, hT, h0, hs0]
    simp_rw [fun i => (hq i).1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  · push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
    exact ZMod.natCast_zmod_val m
  · have hrs : |∑ i ∈ S, rr i| ≤ τ * 2 ^ ρ := by
      calc |∑ i ∈ S, rr i| ≤ ∑ i ∈ S, |rr i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, (2 : ℤ) ^ ρ := Finset.sum_le_sum fun i _ => (hq i).2.le
        _ = S.card * 2 ^ ρ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ τ * 2 ^ ρ := by
          have : (S.card : ℤ) ≤ τ := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    have hkr : |k * r0| ≤ (2 * τ + 1) * 2 ^ ρ := by
      rw [abs_mul]
      exact mul_le_mul hk_le hr0.le (abs_nonneg _) (by positivity)
    have e : (m.val : ℤ) + 2 * (r + ∑ i ∈ S, rr i + k * s0) =
        ((m.val : ℤ) + 2 * r) + 2 * ∑ i ∈ S, rr i + k * r0 := by rw [hs0]; ring
    rw [e]
    have := abs_add_le ((m.val : ℤ) + 2 * r + 2 * ∑ i ∈ S, rr i) (k * r0)
    have := abs_add_le ((m.val : ℤ) + 2 * r) (2 * ∑ i ∈ S, rr i)
    rw [abs_mul, abs_two] at this
    nlinarith

/-- **Remark 3.4** form of Lemma A.1: with `|r| < 2^{ρ'}` and `(4τ+1)·2^ρ ≤ 2^{ρ'+1}`, fresh
noise is below `2^{ρ'+2}`. -/
theorem enc_noise_lt {ρ ρ' p : ℕ} {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hτ : (4 * τ + 1) * 2 ^ ρ ≤ 2 ^ (ρ' + 1)) (hx0 : 2 ^ (ρ' + 2) ≤ pk.x0) (m : ZMod 2)
    (S : Finset (Fin τ)) {r : ℤ} (hr : |r| < 2 ^ ρ') :
    ∃ a n : ℤ, enc pk m S r = a * p + n ∧ (n : ZMod 2) = m ∧ |n| < 2 ^ (ρ' + 2) := by
  have hm : (m.val : ℤ) ≤ 1 := by
    have := ZMod.val_lt m; omega
  have hm0 : (0 : ℤ) ≤ m.val := by positivity
  have hmr : |(m.val : ℤ) + 2 * r| < 2 ^ (ρ' + 1) := by
    have : |(m.val : ℤ) + 2 * r| ≤ 1 + 2 * (2 ^ ρ' - 1) := by
      have h1 : |r| ≤ 2 ^ ρ' - 1 := by omega
      have := abs_add_le (m.val : ℤ) (2 * r)
      rw [abs_mul, abs_two, abs_of_nonneg hm0] at this
      linarith
    rw [pow_succ]; linarith
  have hsmall : 2 * |(m.val : ℤ) + 2 * r| ≤ pk.x0 := by
    have : (2 : ℤ) ^ (ρ' + 2) = 2 ^ ρ' * 2 * 2 := by ring
    rw [pow_succ] at hmr; linarith
  obtain ⟨a, n, h1, h2, h3⟩ := enc_noise hk m S r hsmall
  have hτ' : ((4 * τ + 1 : ℕ) : ℤ) * 2 ^ ρ ≤ 2 ^ (ρ' + 1) := by exact_mod_cast hτ
  push_cast at hτ'
  exact ⟨a, n, h1, h2, by rw [pow_succ _ (ρ' + 1)]; linarith⟩

/-! ### Lemma 3.5 (permitted polynomials) -/

/-- **Lemma 3.5** ([DGHV10, §3.2]). If `|f⃗|·(2^{ρ'+2})^d ≤ 2^{η−4}`, where `d` is the
degree of `f`, then `f` is permitted. For `α ≥ 1`, inputs below `B = 2^{α(ρ'+2)}` give
`|f(x)| ≤ |f⃗|·B^d = |f⃗|·((2^{ρ'+2})^d)^α ≤ (|f⃗|·(2^{ρ'+2})^d)^α ≤ 2^{α(η−4)}`
(using `|f⃗| ≤ |f⃗|^α`, as `|f⃗|` is `0` or at least `1`). -/
theorem permitted_of_l1 {ρ' η : ℕ} (f : MvPolynomial (Fin t) ℤ)
    (hf : (MvPoly.l1 f : ℝ) * ((2 : ℝ) ^ (ρ' + 2)) ^ f.totalDegree ≤ (2 : ℝ) ^ ((η : ℝ) - 4)) :
    Permitted ρ' η f := by
  intro α hα x hx
  have hα0 : 0 ≤ α := by linarith
  set X : ℝ := ((2 : ℝ) ^ (ρ' + 2)) ^ f.totalDegree with hXdef
  have hX0 : 0 ≤ X := by positivity
  set B : ℝ := (2 : ℝ) ^ (α * ((ρ' : ℝ) + 2)) with hBdef
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  have hBd : B ^ f.totalDegree = X ^ α := by
    rw [hBdef, hXdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  have h1 := MvPoly.abs_eval_le f x hB1 fun i => (hx i).le
  rw [hBd] at h1
  refine h1.trans ?_
  set L : ℝ := (MvPoly.l1 f : ℝ)
  have hL : L ≤ L ^ α := by
    rcases Nat.eq_zero_or_pos (MvPoly.l1 f) with h | h
    · simp [L, h, Real.zero_rpow (by linarith : α ≠ 0)]
    · exact Real.self_le_rpow_of_one_le (by simp only [L]; exact_mod_cast h) hα
  calc L * X ^ α ≤ L ^ α * X ^ α :=
        mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hX0 _)
    _ = (L * X) ^ α := (Real.mul_rpow (by positivity) hX0).symm
    _ ≤ ((2 : ℝ) ^ ((η : ℝ) - 4)) ^ α := Real.rpow_le_rpow (by positivity) hf hα0
    _ = (2 : ℝ) ^ (α * ((η : ℝ) - 4)) := by rw [← Real.rpow_mul (by norm_num), mul_comm]

/-! ### Lemma A.2 and Lemma 3.3 -/

/-- Evaluation commutes with reduction mod `n`: `f(c) ≡ f(c') (mod n)` if `c_i ≡ c'_i`. -/
lemma eval_cast_eq {n : ℕ} (f : MvPolynomial (Fin t) ℤ) {c c' : Fin t → ℤ}
    (h : ∀ i, (c i : ZMod n) = (c' i : ZMod n)) :
    ((MvPolynomial.eval c f : ℤ) : ZMod n) = ((MvPolynomial.eval c' f : ℤ) : ZMod n) := by
  have e : ∀ d : Fin t → ℤ, ((MvPolynomial.eval d f : ℤ) : ZMod n) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod n)) (fun i => (d i : ZMod n)) f := fun d =>
    MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) d f
  rw [e, e]; congr 1; funext i; exact h i

/-- **Lemma A.2** ([DGHV10, App. A]). If `c_i = a_i·p + n_i` with `|n_i| < 2^{ρ'+2}` and `f`
is permitted, then `f(c) = A·p + f(n)` with `|f(n)| ≤ 2^{η−4}`; if moreover `p ≥ 2^{η−1}`,
then `8·|f(n)| ≤ p`, i.e. `|2b + m| ≤ p/8`. -/
theorem eval_noise {ρ' η p : ℕ} {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    {c a n : Fin t → ℤ} (hc : ∀ i, c i = a i * p + n i) (hn : ∀ i, |n i| < 2 ^ (ρ' + 2))
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) :
    ∃ A : ℤ, eval f c = A * p + MvPolynomial.eval n f ∧
      8 * |MvPolynomial.eval n f| ≤ p := by
  -- the multiple of `p`
  have hcong : ((eval f c : ℤ) : ZMod p) = ((MvPolynomial.eval n f : ℤ) : ZMod p) :=
    eval_cast_eq f fun i => by rw [hc i]; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
  have hdvd : (p : ℤ) ∣ eval f c - MvPolynomial.eval n f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcong, sub_self]
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨A, by linarith, ?_⟩
  -- the size bound, from the definition of permitted with `α = 1`
  have hb := hf 1 le_rfl n fun i => by
    rw [one_mul, show (ρ' : ℝ) + 2 = ((ρ' + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hn i
  rw [one_mul] at hb
  have h8 : (2 : ℝ) ^ ((η : ℝ) - 4) * 8 = 2 ^ ((η : ℝ) - 1) := by
    rw [show (η : ℝ) - 1 = ((η : ℝ) - 4) + 3 by ring, Real.rpow_add (by norm_num)]
    norm_num
  have : (8 * |MvPolynomial.eval n f| : ℝ) ≤ p := by
    rw [← Int.cast_abs] at hb; linarith
  exact_mod_cast this

/-- **Lemma 3.3** in the form "Evaluate, then Decrypt": if the inputs have noise
`c_i = a_i·p + n_i` with `n_i ≡ m_i (mod 2)` and `|n_i| < 2^{ρ'+2}`, `f` is permitted and
`p ≥ 2^{η−1}`, then decryption returns `f(m) mod 2`. -/
theorem dec_eval {ρ' η p : ℕ} [NeZero p] {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    {c a n : Fin t → ℤ} {m : Fin t → ZMod 2} (hc : ∀ i, c i = a i * p + n i)
    (hn : ∀ i, |n i| < 2 ^ (ρ' + 2)) (hm : ∀ i, (n i : ZMod 2) = m i)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) :
    dec p (eval f c) = evalPlain f m := by
  obtain ⟨A, hA, h8⟩ := eval_noise hf hc hn hp
  have hsmall : 2 * |MvPolynomial.eval n f| < p := by
    have : 0 < (p : ℤ) := by have := NeZero.pos p; omega
    linarith [abs_nonneg (MvPolynomial.eval n f)]
  rw [dec, hA, rp_mul_add A _ hsmall, evalPlain, MvPolynomial.eval_map]
  rw [show ((MvPolynomial.eval n f : ℤ) : ZMod 2) = Int.castRingHom (ZMod 2)
    (MvPolynomial.eval n f) from rfl, MvPolynomial.eval₂_comp (Int.castRingHom (ZMod 2)) n f]
  congr 1; funext i; exact hm i

/-- **Lemma 3.3** ([DGHV10, §3.2]): DGHV is correct for permitted circuits. Encrypt `m_i`
with any coins `(S_i, r_i)`, `|r_i| < 2^{ρ'}`, evaluate a permitted `f`, decrypt: the result
is `f(m_1, …, m_t) mod 2`. Parameter conditions: `(4τ+1)·2^ρ ≤ 2^{ρ'+1}` (fresh noise
`< 2^{ρ'+2}`, Remark 3.4), `x_0 ≥ 2^{ρ'+2}` and `p ≥ 2^{η−1}` (`p` has `η` bits). -/
theorem dec_eval_enc {ρ ρ' η p : ℕ} [NeZero p] {pk : PublicKey τ} (hk : KeyInv ρ p pk)
    (hτ : (4 * τ + 1) * 2 ^ ρ ≤ 2 ^ (ρ' + 1)) (hx0 : 2 ^ (ρ' + 2) ≤ pk.x0)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) {f : MvPolynomial (Fin t) ℤ} (hf : Permitted ρ' η f)
    (m : Fin t → ZMod 2) (S : Fin t → Finset (Fin τ)) {r : Fin t → ℤ}
    (hr : ∀ i, |r i| < 2 ^ ρ') :
    dec p (eval f fun i => enc pk (m i) (S i) (r i)) = evalPlain f m := by
  choose a n h1 h2 h3 using fun i => enc_noise_lt hk hτ hx0 (m i) (S i) (hr i)
  exact dec_eval hf h1 h3 h2 hp

end FheSchemes.DGHV