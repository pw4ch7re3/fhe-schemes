/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Correctness
import FheSchemes.Common.ArithCircuit
import FheSchemes.Common.EvalBound

/-!
# DGHV with a quadratic public key ([CMNT11, §3])

[CMNT11] = Coron, Mandal, Naccache, Tibouchi, *Fully Homomorphic Encryption over the Integers
with Shorter Public Keys* (CRYPTO 2011, ePrint 2011/441), §3.

"Our technique consists in working with integers `x'_{i,j}` of the form
`x'_{i,j} = x_{i,0}·x_{j,1} mod x_0` for `1 ≤ i, j ≤ β` ... Then only `2β` integers `x_{i,b}`
need to be stored in the public key in order to generate the `τ = β²` integers `x'_{i,j}`."

* **KeyGen** (§3.1): "Generate a random prime `p ∈ [2^{η−1}, 2^η)`. Let `x_0 = q_0·p` where
  `q_0` is a random square free `2^λ`-rough integer in `[0, 2^γ/p)`. Generate integers
  `x_{i,b} = p·q_{i,b} + r_{i,b}` where `q_{i,b}` are random integers in `[0, q_0)` and
  `r_{i,b}` are integers in `(−2^ρ, 2^ρ)`." `keyGen` takes these coins as arguments; the
  distributions are in `Variants/QuadraticKeySecurity`.
* **Encrypt** (§3.1, (2)): "Generate a random vector `b = (b_{i,j})` of size `τ = β²` and with
  components in `[0, 2^α)`. Generate a random integer `r` in `(−2^{ρ'}, 2^{ρ'})`. Output
  `c = m + 2r + 2·Σ_{1≤i,j≤β} b_{i,j}·x_{i,0}·x_{j,1} mod x_0`."
* **Evaluate and Decrypt**: "same as in the original scheme, except that ciphertexts are
  reduced modulo `x_0` after addition and multiplication" (`evalC`, gate by gate on an
  `ACirc`; `dec` is DGHV's `(c mod p) mod 2`).
* **Permitted circuits** (§3.3): "for any `i ≥ 1` and any set of integer inputs all less
  than `τ^i·2^{i(ρ'+2)}` in absolute value, the generalized circuit's output has absolute
  value at most `2^{i(η−3−n)}` with `n = ⌈log₂(λ+1)⌉`" (`PermittedQ`).

Results:
* `enc_noise` — the first step of **Appendix B**: `c = a·p + n` with
  `n = m + 2r + 2Σ b_{i,j}·r_{i,0}·r_{j,1}`;
* `enc_noise_lt` — **(8)**: `|n| < τ·2^{ρ'+2}` when `ρ' ≥ 2ρ + α`;
* `permittedQ_of_l1` — **Remark 3.3**: `‖f‖₁·(τ·2^{ρ'+2})^d ≤ 2^{η−3−n}` (equivalently
  `d ≤ (η − 3 − n − log‖f‖₁)/(ρ' + 2 + 2 log β)`) makes `f` permitted;
* `dec_evalC_enc` — **Lemma 3.1**: the scheme is correct for permitted circuits.

**Note on (8).** Appendix B writes `|c mod p| ≤ 2^{ρ'+1} + 2τ·2^{2ρ+α}`; the plaintext bit `m`
is dropped, but the bound `|m + 2r| ≤ 2^{ρ'+1} − 1` absorbs it, so `|n| < τ·2^{ρ'+2}` holds
for `τ ≥ 1` exactly as the paper concludes.
-/

namespace FheSchemes.DGHV.CMNT11

open MvPolynomial Finset

variable {β : ℕ}

/-- **Definition** (public key `pk = (x_0, x_{1,0}, x_{1,1}, …, x_{β,0}, x_{β,1})`,
[CMNT11, §3.1]). -/
structure PublicKey (β : ℕ) where
  /-- The error-free `x_0 = q_0·p`. -/
  x0 : ℤ
  /-- `x_{i,b}` for `1 ≤ i ≤ β`, `b ∈ {0, 1}`. -/
  x : Fin β → Fin 2 → ℤ

/-- **Algorithm** (KeyGen, [CMNT11, §3.1]) from its coins `p`, `q_0`, `q_{i,b}`, `r_{i,b}`. -/
def keyGen (p : ℕ) (q0 : ℤ) (q r : Fin β → Fin 2 → ℤ) : PublicKey β :=
  ⟨q0 * p, fun i b => p * q i b + r i b⟩

/-- **Algorithm** (Encrypt, [CMNT11, §3.1, (2)]) with coins `b ∈ [0, 2^α)^{β×β}` and `r`. -/
noncomputable def enc (pk : PublicKey β) (m : ZMod 2) (b : Fin β → Fin β → ℤ) (r : ℤ) : ℤ :=
  centered (((m.val : ℤ) + 2 * r + 2 * ∑ i, ∑ j, b i j * pk.x i 0 * pk.x j 1 : ℤ) :
    ZMod pk.x0.toNat)

/-- **Algorithm** (Evaluate, [CMNT11, §3.1]): the circuit over the integers, reducing modulo
`x_0` after every addition and multiplication. -/
noncomputable def evalC {t : ℕ} (pk : PublicKey β) (C : ACirc t) (c : Fin t → ℤ) : ℤ :=
  C.evalRed (fun z => centered (z : ZMod pk.x0.toNat)) c

/-- The parameter `n = ⌈log₂(λ + 1)⌉` of [CMNT11, §3.3]. -/
def nLam (lam : ℕ) : ℕ := Nat.clog 2 (lam + 1)

/-- **Definition** (permitted polynomial, [CMNT11, §3.3]): for every `i ≥ 1`, inputs below
`τ^i·2^{i(ρ'+2)}` give outputs at most `2^{i(η−3−n)}`, `n = ⌈log₂(λ+1)⌉`. -/
def PermittedQ {σ : Type*} (ρ' η τ lam : ℕ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ x : σ → ℤ,
    (∀ k, |(x k : ℝ)| < (τ : ℝ) ^ i * 2 ^ (i * (ρ' + 2))) →
    |((MvPolynomial.eval x f : ℤ) : ℝ)| ≤ (2 : ℝ) ^ ((i : ℝ) * ((η : ℝ) - 3 - nLam lam))

/-- **Remark 3.3** ([CMNT11, §3.3]): if `‖f‖₁·(τ·2^{ρ'+2})^d ≤ 2^{η−3−n}` then `f` is
permitted. -/
theorem permittedQ_of_l1 {σ : Type*} {ρ' η τ lam : ℕ} (hτ : 1 ≤ τ) (f : MvPolynomial σ ℤ)
    (hf : (MvPoly.l1 f : ℝ) * ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ f.totalDegree ≤
      (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam)) :
    PermittedQ ρ' η τ lam f := by
  intro i hi x hx
  set X : ℝ := (τ : ℝ) * 2 ^ (ρ' + 2) with hX
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
    have : (1 : ℝ) ≤ 2 ^ (ρ' + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hB : (τ : ℝ) ^ i * 2 ^ (i * (ρ' + 2)) = X ^ i := by rw [hX, mul_pow, pow_mul']
  rw [hB] at hx
  have h1 := MvPoly.abs_eval_le f x (one_le_pow₀ hX1) fun k => (hx k).le
  refine h1.trans ?_
  set L : ℝ := (MvPoly.l1 f : ℝ)
  have hL : L ≤ L ^ i := by
    rcases Nat.eq_zero_or_pos (MvPoly.l1 f) with h | h
    · simp [L, h, zero_pow (by omega : i ≠ 0)]
    · exact le_self_pow₀ (by simp only [L]; exact_mod_cast h) (by omega)
  have hXd : 0 ≤ X ^ f.totalDegree := by positivity
  calc L * (X ^ i) ^ f.totalDegree = L * (X ^ f.totalDegree) ^ i := by rw [← pow_mul, ← pow_mul,
        mul_comm i]
    _ ≤ L ^ i * (X ^ f.totalDegree) ^ i := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = (L * X ^ f.totalDegree) ^ i := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam)) ^ i := pow_le_pow_left₀ (by positivity) hf i
    _ = (2 : ℝ) ^ ((i : ℝ) * ((η : ℝ) - 3 - nLam lam)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

/-- **Remark 3.3**, for a bound carried through a circuit: if `|f(x)| ≤ L·B^d` for inputs of
size `≤ B` (`MvPoly.EvalBound f L d`, `L ≥ 1`) and `L·(τ·2^{ρ'+2})^d ≤ 2^{η−3−n}`, then `f`
is permitted. -/
theorem permittedQ_of_evalBound {σ : Type*} {ρ' η τ lam : ℕ} (hτ : 1 ≤ τ)
    {f : MvPolynomial σ ℤ} {L : ℝ} {d : ℕ} (hf : MvPoly.EvalBound f L d) (hL : 1 ≤ L)
    (hc : L * ((τ : ℝ) * 2 ^ (ρ' + 2)) ^ d ≤ (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam)) :
    PermittedQ ρ' η τ lam f := by
  intro i hi x hx
  set X : ℝ := (τ : ℝ) * 2 ^ (ρ' + 2) with hX
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
    have : (1 : ℝ) ≤ 2 ^ (ρ' + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hB : (τ : ℝ) ^ i * 2 ^ (i * (ρ' + 2)) = X ^ i := by rw [hX, mul_pow, pow_mul']
  rw [hB] at hx
  refine (hf _ (one_le_pow₀ hX1) x fun k => (hx k).le).trans ?_
  have hLi : L ≤ L ^ i := le_self_pow₀ hL (by omega)
  calc L * (X ^ i) ^ d = L * (X ^ d) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm i]
    _ ≤ L ^ i * (X ^ d) ^ i := mul_le_mul_of_nonneg_right hLi (by positivity)
    _ = (L * X ^ d) ^ i := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam)) ^ i := pow_le_pow_left₀ (by positivity) hc i
    _ = (2 : ℝ) ^ ((i : ℝ) * ((η : ℝ) - 3 - nLam lam)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

/-- **Appendix B, first step** ([CMNT11]): a fresh ciphertext is `c = a·p + n` with
`n = m + 2r + 2Σ b_{i,j}·r_{i,0}·r_{j,1}` ("`c = m + 2r + 2Σ b_{i,j}·r_{i,0}·r_{j,1} mod p`"). -/
theorem enc_noise (p : ℕ) {q0 : ℤ} (hq0 : 0 < q0) (hp : 0 < p) (q rr : Fin β → Fin 2 → ℤ)
    (m : ZMod 2) (b : Fin β → Fin β → ℤ) (r : ℤ) :
    ∃ a : ℤ, enc (keyGen p q0 q rr) m b r =
      a * p + ((m.val : ℤ) + 2 * r + 2 * ∑ i, ∑ j, b i j * rr i 0 * rr j 1) := by
  set pk := keyGen p q0 q rr
  have hx0 : 0 < pk.x0 := by simp only [pk, keyGen]; positivity
  have hcast : ((pk.x0.toNat : ℕ) : ℤ) = pk.x0 := Int.toNat_of_nonneg hx0.le
  obtain ⟨k, hkc⟩ := centered_eq_add_mul (q := pk.x0.toNat)
    ((m.val : ℤ) + 2 * r + 2 * ∑ i, ∑ j, b i j * pk.x i 0 * pk.x j 1)
  rw [hcast] at hkc
  have hterm : ∀ i j, b i j * pk.x i 0 * pk.x j 1 = b i j * rr i 0 * rr j 1 +
      (b i j * (p * q i 0 * q j 1 + q i 0 * rr j 1 + rr i 0 * q j 1)) * p := by
    intro i j; simp only [pk, keyGen]; ring
  refine ⟨2 * ∑ i, ∑ j, b i j * (p * q i 0 * q j 1 + q i 0 * rr j 1 + rr i 0 * q j 1) + k * q0,
    ?_⟩
  rw [enc, hkc]
  simp only [hterm, sum_add_distrib, ← sum_mul]
  simp only [pk, keyGen]
  ring

/-- **(8)** ([CMNT11, App. B]): with `ρ' ≥ 2ρ + α`, the noise of a fresh ciphertext is odd
iff `m = 1`, and below `τ·2^{ρ'+2}` (`τ = β² ≥ 1`). -/
theorem enc_noise_lt {p α ρ ρ' : ℕ} {q0 : ℤ} (hq0 : 0 < q0) (hp : 0 < p) (hβ : 1 ≤ β)
    (hρ' : 2 * ρ + α ≤ ρ') (q rr : Fin β → Fin 2 → ℤ) (hrr : ∀ i b, |rr i b| < 2 ^ ρ)
    (m : ZMod 2) {b : Fin β → Fin β → ℤ} (hb : ∀ i j, 0 ≤ b i j ∧ b i j < 2 ^ α) {r : ℤ}
    (hr : |r| < 2 ^ ρ') :
    ∃ a n : ℤ, enc (keyGen p q0 q rr) m b r = a * p + n ∧ (n : ZMod 2) = m ∧
      |n| < (β ^ 2 : ℕ) * 2 ^ (ρ' + 2) := by
  obtain ⟨a, ha⟩ := enc_noise p hq0 hp q rr m b r
  refine ⟨a, _, ha, ?_, ?_⟩
  · push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul, add_zero, add_zero]
    exact ZMod.natCast_zmod_val m
  · have hterm : ∀ i j, |b i j * rr i 0 * rr j 1| ≤ 2 ^ ρ' := by
      intro i j
      rw [abs_mul, abs_mul, abs_of_nonneg (hb i j).1]
      calc b i j * |rr i 0| * |rr j 1| ≤ 2 ^ α * 2 ^ ρ * 2 ^ ρ := by
            exact mul_le_mul (mul_le_mul (hb i j).2.le (hrr i 0).le (abs_nonneg _)
              (by positivity)) (hrr j 1).le (abs_nonneg _) (by positivity)
        _ = 2 ^ (2 * ρ + α) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ ρ' := pow_le_pow_right₀ (by norm_num) hρ'
    have hs : |∑ i, ∑ j, b i j * rr i 0 * rr j 1| ≤ (β ^ 2 : ℕ) * 2 ^ ρ' := by
      calc |∑ i, ∑ j, b i j * rr i 0 * rr j 1| ≤ ∑ i, ∑ j, |b i j * rr i 0 * rr j 1| :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin β, ∑ _j : Fin β, (2 : ℤ) ^ ρ' :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
        _ = (β ^ 2 : ℕ) * 2 ^ ρ' := by simp [sum_const]; ring
    have hm : (m.val : ℤ) ≤ 1 := by have := ZMod.val_lt m; omega
    have hmr : |(m.val : ℤ) + 2 * r| ≤ 2 ^ (ρ' + 1) - 1 := by
      have h1 : |r| ≤ 2 ^ ρ' - 1 := by omega
      have := abs_add_le (m.val : ℤ) (2 * r)
      rw [abs_mul, abs_two, abs_of_nonneg (show (0 : ℤ) ≤ (m.val : ℤ) by positivity)] at this
      rw [pow_succ]; linarith
    have := abs_add_le ((m.val : ℤ) + 2 * r) (2 * ∑ i, ∑ j, b i j * rr i 0 * rr j 1)
    rw [abs_mul, abs_two] at this
    have hβ2 : (1 : ℤ) ≤ (β ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ hβ
    have hpos : (0 : ℤ) < 2 ^ ρ' := by positivity
    have e1 : (2 : ℤ) ^ (ρ' + 2) = 4 * 2 ^ ρ' := by ring
    have e2 : (2 : ℤ) ^ (ρ' + 1) = 2 * 2 ^ ρ' := by ring
    rw [e1]; rw [e2] at hmr
    nlinarith [mul_le_mul_of_nonneg_right hβ2 hpos.le]

/-- Decryption depends only on `c mod p`. -/
lemma dec_congr {p : ℕ} {c c' : ℤ} (h : (c : ZMod p) = c') : dec p c = dec p c' := by
  simp only [dec, rp, h]

/-- Evaluate (with reduction mod `x_0 = q_0·p`) agrees modulo `p` with the integer
polynomial. -/
lemma evalC_cast {t p : ℕ} {q0 : ℤ} (hq0 : 0 < q0) (q rr : Fin β → Fin 2 → ℤ) (C : ACirc t)
    (c : Fin t → ℤ) :
    (evalC (keyGen p q0 q rr) C c : ZMod p) = ((MvPolynomial.eval c C.toPoly : ℤ) : ZMod p) := by
  refine ACirc.evalRed_cast _ (fun z => ?_) c C
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := (keyGen p q0 q rr).x0.toNat) z
  rw [hk]
  have : (((keyGen p q0 q rr).x0.toNat : ℕ) : ℤ) = q0 * p := by
    simp only [keyGen]; exact Int.toNat_of_nonneg (by positivity)
  rw [this]; push_cast; simp

/-- **Lemma 3.1** ([CMNT11, §3.3, App. B]): the scheme is correct for permitted circuits.
Encrypt `m_k` with coins `b_k ∈ [0, 2^α)^{β×β}`, `|r_k| < 2^{ρ'}`, evaluate a circuit `C`
whose polynomial is permitted, decrypt: the result is `C(m_1, …, m_t) mod 2`. Parameter
conditions: `ρ' ≥ 2ρ + α` (§3.2), `|r_{i,b}| < 2^ρ`, `p ≥ 2^{η−1}`. -/
theorem dec_evalC_enc {t p α ρ ρ' η lam : ℕ} [NeZero p] {q0 : ℤ} (hq0 : 0 < q0) (hβ : 1 ≤ β)
    (hρ' : 2 * ρ + α ≤ ρ') (q rr : Fin β → Fin 2 → ℤ) (hrr : ∀ i b, |rr i b| < 2 ^ ρ)
    (hp : (2 : ℝ) ^ ((η : ℝ) - 1) ≤ p) (C : ACirc t) (hC : PermittedQ ρ' η (β ^ 2) lam C.toPoly)
    (m : Fin t → ZMod 2) {b : Fin t → Fin β → Fin β → ℤ} (hb : ∀ k i j, 0 ≤ b k i j ∧ b k i j < 2 ^ α)
    {r : Fin t → ℤ} (hr : ∀ k, |r k| < 2 ^ ρ') :
    dec p (evalC (keyGen p q0 q rr) C fun k => enc (keyGen p q0 q rr) (m k) (b k) (r k)) =
      evalPlain C.toPoly m := by
  have hp0 : 0 < p := NeZero.pos p
  choose a n h1 h2 h3 using fun k =>
    enc_noise_lt hq0 hp0 hβ hρ' q rr hrr (m k) (hb k) (hr k)
  set f := C.toPoly
  rw [dec_congr (evalC_cast hq0 q rr C _)]
  -- the multiple of `p`
  have hcong : ((MvPolynomial.eval (fun k => enc (keyGen p q0 q rr) (m k) (b k) (r k)) f : ℤ) :
      ZMod p) = ((MvPolynomial.eval n f : ℤ) : ZMod p) :=
    eval_cast_eq f fun k => by rw [h1 k]; push_cast; rw [ZMod.natCast_self, mul_zero, zero_add]
  rw [dec_congr hcong]
  -- the size bound, `i = 1`
  have hb1 := hC 1 le_rfl n fun k => by
    rw [pow_one, one_mul]; exact_mod_cast h3 k
  rw [Nat.cast_one, one_mul] at hb1
  have hlt : (2 : ℝ) ^ ((η : ℝ) - 3 - nLam lam) ≤ 2 ^ ((η : ℝ) - 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(nLam lam).cast_nonneg (α := ℝ)])
  have h4 : (2 : ℝ) ^ ((η : ℝ) - 3) * 4 = 2 ^ ((η : ℝ) - 1) := by
    rw [show (η : ℝ) - 1 = ((η : ℝ) - 3) + 2 by ring, Real.rpow_add (by norm_num)]
    norm_num
  have hsmall : 2 * |MvPolynomial.eval n f| < p := by
    have : (2 * |MvPolynomial.eval n f| : ℝ) < p := by
      rw [← Int.cast_abs] at hb1
      have : (0 : ℝ) < 2 ^ ((η : ℝ) - 3) := by positivity
      linarith
    exact_mod_cast this
  have e : MvPolynomial.eval n f = 0 * p + MvPolynomial.eval n f := by ring
  rw [dec, e, rp_mul_add 0 _ hsmall, evalPlain, MvPolynomial.eval_map]
  rw [show ((MvPolynomial.eval n f : ℤ) : ZMod 2) = Int.castRingHom (ZMod 2)
    (MvPolynomial.eval n f) from rfl, MvPolynomial.eval₂_comp (Int.castRingHom (ZMod 2)) n f]
  congr 1; funext k; exact h2 k

end FheSchemes.DGHV.CMNT11
