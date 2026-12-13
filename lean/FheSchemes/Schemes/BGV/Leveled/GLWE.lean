/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.Refresh

/-!
# Leveled FHE based on GLWE without bootstrapping ([BGV12, §3.4, §4])

The scheme of [BGV12, §3.4] over a ladder of moduli `q_L > … > q_0`, with secret keys
`s_j = (1, s'_j) ∈ R_{q_j}^{n_j+1}`:

* `FHE.KeyGen`: `s'_j ← s_j ⊗ s_j` (`tensorKey`), `s''_j ← BitDecomp(s'_j, q_j)`
  (`GLWE.digitKey`), `τ_{s''_j → s_{j-1}} ← SwitchKeyGen(s''_j, s_{j-1})` (`refreshKey`).
* `FHE.Enc(params, pk, m)`: `E.Enc(A_L, m)` (`fheEnc`; the vector form `(b, −a)` of the
  ciphertext `(a, b)` of `GLWE.enc`, `toVec`).
* `FHE.Dec(params, sk, c)`: `E.Dec(s_j, c) = [[⟨c, s_j⟩]_{q_j}]_r` (`fheDec`).
* `FHE.Add(pk, c₁, c₂)` (`fheAdd`): `c₃ ← c₁ + c₂` padded to `s'_j`, then `FHE.Refresh`.
* `FHE.Mult(pk, c₁, c₂)` (`fheMult`): `c₃ ← c₁ ⊗ c₂` (coefficients of `L^long_{c₁,c₂}`), then
  `FHE.Refresh`.

Correctness ([BGV12, §4]):

* `fheEnc_noise` ([BGV12, Lemma 5]): fresh noise `‖[⟨c, s_L⟩]_{q_L}‖ ≤ r/2 + r·m·N·B_χ`;
* `fheAdd_spec`, `fheMult_spec` ([BGV12, Lemmas 6–9] composed): the output decrypts to
  `m₁ + m₂`, `m₁·m₂` under `s_{j-1}` modulo `q_{j-1}`, with explicit noise;
* `fheMult_noise_le` ([BGV12, §4.4]): under **Property 1** (`B ≥ 2·(η_Scale + η_SwitchKey)`)
  and **Property 2** (`q_j/q_{j-1} ≥ 2·B·γ_R`), noise `≤ B` at level `j` stays `≤ B` at level
  `j − 1`: the induction step of [BGV12, §4.4].

`r` is the plaintext modulus (`2` in the paper), `B`, `B'` the decomposition bases at levels
`j`, `j − 1` (`2` in the paper), `γ_R = N` for `‖·‖_∞` (see `Lattice/GLWE/Refresh`).
-/

namespace FheSchemes.BGV.Leveled

open NegacyclicRing Rq Finset RLWE Decomp Matrix GLWE

variable {q p N : ℕ} [NeZero N]

/-- The vector form `(b, −a) ∈ R_q^{k+1}` of a GLWE ciphertext `(a, b)` ([BGV12, §3.1]:
`c = m + Aᵀr` with `A = (b | −A')`). -/
noncomputable def toVec {k : ℕ} (c : Ciphertext k q N) : Fin (k + 1) → Rq q N := vecCons c.b (-c.a)

omit [NeZero N] in
/-- `⟨(b, −a), (1, s')⟩ = b − ⟨a, s'⟩` is the phase. -/
lemma toVec_dotProduct {k : ℕ} (c : Ciphertext k q N) (s : Secret k q N) :
    toVec c ⬝ᵥ vecCons 1 s = GLWE.phase s c := by
  rw [toVec, cons_dotProduct_cons, mul_one, neg_dotProduct, GLWE.phase, sub_eq_add_neg]

/-! ### Key generation -/

/-- **Algorithm** (`FHE.KeyGen` step 2, [BGV12, §3.4]). `s'_j = s_j ⊗ s_j` for
`s_j = (1, s'_j)`. -/
noncomputable def tensorKey {k : ℕ} (s : Secret k q N) : Fin ((k + 1) * (k + 1)) → Rq q N :=
  tensor (vecCons 1 s) (vecCons 1 s)

/-- **Algorithm** (`FHE.KeyGen` steps 3–4, [BGV12, §3.4]).
`τ_{s''_j → s_{j-1}} = SwitchKeyGen(BitDecomp(s'_j, q_j), s_{j-1})` modulo `q_{j-1} = p`, with
randomness `A`, `e`. -/
noncomputable def refreshKey {k k' : ℕ} (r B ℓ B' ℓ' : ℕ) (s : Secret k q N) (s₂ : Secret k' p N)
    (A : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin k' → Rq p N)
    (e : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin N → ℤ) :
    Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin (k' + 1) → Rq p N :=
  switchKeyGen r B' ℓ' (fun m => ofIntCoeffs (q := p) (digitKey B ℓ (tensorKey s) m)) s₂ A e

/-! ### Encryption, decryption -/

/-- **Algorithm** (`FHE.Enc`, [BGV12, §3.4]). `E.Enc(A_L, m)` in vector form. -/
noncomputable def fheEnc {k m : ℕ} (r : ℕ) (pk : PublicKey k m q N) (msg : Rq r N)
    (ρ : Fin m → Fin N → Bool) : Fin (k + 1) → Rq q N :=
  toVec (enc r pk msg ρ)

/-- **Algorithm** (`FHE.Dec`, [BGV12, §3.4]). `E.Dec(s_j, c) = [[⟨c, s_j⟩]_q]_r`. -/
noncomputable def fheDec {k : ℕ} (r : ℕ) (s : Secret k q N) (c : Fin (k + 1) → Rq q N) : Rq r N :=
  decodeLSBPoly r (c ⬝ᵥ vecCons 1 s)

/-- **Theorem** ([BGV12, Lemma 5]). Fresh ciphertexts have noise at most `r/2 + r·m·N·B_χ`
(the paper: `1 + 2·γ_R·√d·((2n_L+1)·log q_L)·B_χ` for `r = 2`, `m = (2n_L+1)·log q_L` public-key
rows, Euclidean norm), and decrypt correctly when `2r·(m·N·B_χ) + r < q`. -/
theorem fheEnc_noise [Fact (1 < q)] {k m : ℕ} (r : ℕ) [NeZero r] [Fact (1 < r)]
    (s : Secret k q N) (A : Fin m → Fin k → Rq q N) (e : Fin m → Fin N → ℤ) {Bχ : ℕ}
    (he : ∀ i j, (e i j).natAbs ≤ Bχ) (msg : Rq r N) (ρ : Fin m → Fin N → Bool) :
    infNorm (fheEnc r (publicKeyGen r s A e) msg ρ ⬝ᵥ vecCons 1 s) ≤ r / 2 + r * (m * (N * Bχ)) ∧
      (2 * r * (m * (N * Bχ)) + r < q → fheDec r s (fheEnc r (publicKeyGen r s A e) msg ρ) = msg) := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  refine ⟨?_, fun hq => ?_⟩
  · rw [fheEnc, toVec_dotProduct, phase_enc]
    refine (infNorm_add_le _ _).trans (add_le_add (infNorm_liftCentered_le msg) ?_)
    refine (infNorm_natCast_mul_le _ _).trans (Nat.mul_le_mul_left _ ?_)
    refine (infNorm_sum_le _ _).trans ?_
    have : ∀ i : Fin m, infNorm (binPoly (q := q) (ρ i) * ofIntCoeffs (e i)) ≤ N * Bχ := fun i =>
      (expansionBound_N _ _).trans (by
        have h1 := infNorm_binPoly_le (q := q) (ρ i)
        have h2 := infNorm_ofIntCoeffs_le (q := q) (e i) (he i)
        calc N * infNorm (binPoly (q := q) (ρ i)) * infNorm (ofIntCoeffs (q := q) (e i))
            ≤ N * 1 * Bχ := by gcongr
          _ = N * Bχ := by ring)
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp
  · rw [fheDec, fheEnc, toVec_dotProduct]
    exact dec_enc r s A e he hq msg ρ

/-! ### Homomorphic operations -/

/-- **Algorithm** (`FHE.Add`, [BGV12, §3.4]). `FHE.Refresh(pad(c₁ + c₂), τ, q_j, q_{j-1})`. -/
noncomputable def fheAdd {k k' : ℕ} (B ℓ B' ℓ' r q p : ℕ)
    (τ : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin (k' + 1) → Rq p N)
    (c₁ c₂ : Fin (k + 1) → Rq q N) : Fin (k' + 1) → Rq p N :=
  refresh B ℓ B' ℓ' r q p τ (addTensor c₁ c₂)

/-- **Algorithm** (`FHE.Mult`, [BGV12, §3.4]). `FHE.Refresh(c₁ ⊗ c₂, τ, q_j, q_{j-1})`. -/
noncomputable def fheMult {k k' : ℕ} (B ℓ B' ℓ' r q p : ℕ)
    (τ : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin (k' + 1) → Rq p N)
    (c₁ c₂ : Fin (k + 1) → Rq q N) : Fin (k' + 1) → Rq p N :=
  refresh B ℓ B' ℓ' r q p τ (multTensor c₁ c₂)

section Ops

variable [Fact (1 < q)] [Fact (1 < p)] {r : ℕ} [Fact (1 < r)] {k k' B ℓ B' ℓ' : ℕ}
  (hB0 : 0 < B) (hB : q ≤ B ^ ℓ) (hB0' : 0 < B') (hB' : p ≤ B' ^ ℓ')
  (hqp : (r : ℤ) ∣ (q : ℤ) - p) (s : Secret k q N) (s₂ : Secret k' p N)
  (A : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin k' → Rq p N)
  (e : Fin ((k + 1) * (k + 1) * ℓ) → Fin ℓ' → Fin N → ℤ) {Bχ : ℕ}
  (he : ∀ i j l, (e i j l).natAbs ≤ Bχ)

/-- `η_Scale` and `η_SwitchKey` of [BGV12, §4.4], scaled: `K₈ = 2q·η_Scale`,
`K₉ = η_SwitchKey / r`. -/
def K₈ (q r N k ℓ B : ℕ) : ℕ := q * r * N * ((k + 1) * (k + 1) * ℓ * (B - 1))

/-- See `K₈`. -/
def K₉ (N k ℓ ℓ' B' Bχ : ℕ) : ℕ := (k + 1) * (k + 1) * ℓ * (ℓ' * (N * ((B' - 1) * Bχ)))

include hB0 hB hB0' hB' hqp he in
/-- **Theorem** (correctness of `FHE.Mult`, [BGV12, Lemma 7, 8, 9] and §4.3). If `c₁, c₂`
have noises `e₁, e₂` under `s_j` modulo `q`, with `2·N·‖e₁‖·‖e₂‖ < q` (Lemma 7) and
`2p·‖e₁e₂‖ + K₈ + 2q·r·K₉ < p·q` (Lemmas 8, 9), then `FHE.Mult(c₁, c₂)` decrypts to
`m₁·m₂` under `s_{j-1}` modulo `p` with `2q·‖e₃‖ ≤ 2p·‖e₁e₂‖ + K₈ + 2q·r·K₉`. -/
theorem fheMult_spec (c₁ c₂ : Fin (k + 1) → Rq q N)
    (h7 : 2 * (N * infNorm (c₁ ⬝ᵥ vecCons 1 s) * infNorm (c₂ ⬝ᵥ vecCons 1 s)) < q)
    (hsmall : 2 * p * infNorm ((c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s)) + K₈ q r N k ℓ B
      + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) < p * q) :
    fheDec r s₂ (fheMult B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂)
        = fheDec r s c₁ * fheDec r s c₂ ∧
      2 * q * infNorm (fheMult B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂
          ⬝ᵥ vecCons 1 s₂)
        ≤ 2 * p * infNorm ((c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s)) + K₈ q r N k ℓ B
          + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  have hph : multTensor c₁ c₂ ⬝ᵥ tensorKey s = (c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s) :=
    multTensor_dotProduct _ _ _
  have h := refresh_spec (r := r) hB0 hB hB0' hB' hqp (tensorKey s) s₂ A e he (multTensor c₁ c₂)
    (by rw [hph]; exact hsmall)
  rw [hph] at h
  refine ⟨?_, h.2⟩
  rw [fheDec, fheMult, refreshKey, h.1, decodeLSBPoly_mul _ _ h7]
  rfl

include hB0 hB hB0' hB' hqp he in
/-- **Theorem** (correctness of `FHE.Add`, [BGV12, Lemma 6, 8, 9] and §4.3). -/
theorem fheAdd_spec (c₁ c₂ : Fin (k + 1) → Rq q N)
    (h6 : 2 * (infNorm (c₁ ⬝ᵥ vecCons 1 s) + infNorm (c₂ ⬝ᵥ vecCons 1 s)) < q)
    (hsmall : 2 * p * infNorm (c₁ ⬝ᵥ vecCons 1 s + c₂ ⬝ᵥ vecCons 1 s) + K₈ q r N k ℓ B
      + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) < p * q) :
    fheDec r s₂ (fheAdd B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂)
        = fheDec r s c₁ + fheDec r s c₂ ∧
      2 * q * infNorm (fheAdd B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂
          ⬝ᵥ vecCons 1 s₂)
        ≤ 2 * p * infNorm (c₁ ⬝ᵥ vecCons 1 s + c₂ ⬝ᵥ vecCons 1 s) + K₈ q r N k ℓ B
          + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  have hph : addTensor c₁ c₂ ⬝ᵥ tensorKey s = c₁ ⬝ᵥ vecCons 1 s + c₂ ⬝ᵥ vecCons 1 s :=
    addTensor_dotProduct _ _ _ (by simp)
  have h := refresh_spec (r := r) hB0 hB hB0' hB' hqp (tensorKey s) s₂ A e he (addTensor c₁ c₂)
    (by rw [hph]; exact hsmall)
  rw [hph] at h
  refine ⟨?_, h.2⟩
  rw [fheDec, fheAdd, refreshKey, h.1, decodeLSBPoly_add _ _ h6]
  rfl

include hB0 hB hB0' hB' hqp he in
/-- **Theorem** ([BGV12, §4.4], induction step). Let `B_n` bound the noise at level `j`:
`‖⟨c_i, s_j⟩‖ ≤ B_n`. Under

* **Property 1** `K₈ + 2q·r·K₉ ≤ q·B_n` (i.e. `B_n ≥ 2·(η_Scale + η_SwitchKey)`),
* **Property 2** `2·B_n·N·p ≤ q` (i.e. `q_j/q_{j-1} ≥ 2·B_n·γ_R`),

and `2·B_n < p` (the level-`(j−1)` noise bound is below `q_{j-1}/2`), `FHE.Mult(c₁, c₂)`
decrypts to `m₁·m₂` and its noise is again `≤ B_n`:
`(q_{j-1}/q_j)·γ_R·B_n² + η_Scale + η_SwitchKey ≤ B_n/2 + B_n/2 = B_n`. -/
theorem fheMult_noise_le (c₁ c₂ : Fin (k + 1) → Rq q N) {Bn : ℕ}
    (h₁ : infNorm (c₁ ⬝ᵥ vecCons 1 s) ≤ Bn) (h₂ : infNorm (c₂ ⬝ᵥ vecCons 1 s) ≤ Bn)
    (hP1 : K₈ q r N k ℓ B + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) ≤ q * Bn)
    (hP2 : 2 * Bn * N * p ≤ q) (hBp : 2 * Bn < p) :
    fheDec r s₂ (fheMult B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂)
        = fheDec r s c₁ * fheDec r s c₂ ∧
      infNorm (fheMult B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂
          ⬝ᵥ vecCons 1 s₂) ≤ Bn := by
  have hq0 : 0 < q := by have := (Fact.out : 1 < q); omega
  have : NeZero q := ⟨hq0.ne'⟩
  set x₁ := infNorm (c₁ ⬝ᵥ vecCons 1 s)
  set x₂ := infNorm (c₂ ⬝ᵥ vecCons 1 s)
  have hprod : infNorm ((c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s)) ≤ N * Bn ^ 2 :=
    infNorm_mul_le_sq h₁ h₂
  -- `2p·N·B_n² ≤ q·B_n` (Property 2)
  have h2p : 2 * p * (N * Bn ^ 2) ≤ q * Bn := by
    calc 2 * p * (N * Bn ^ 2) = (2 * Bn * N * p) * Bn := by ring
      _ ≤ q * Bn := Nat.mul_le_mul_right _ hP2
  have hx : N * x₁ * x₂ ≤ N * Bn * Bn := by gcongr
  have h7 : 2 * (N * x₁ * x₂) < q := by
    rcases Nat.eq_zero_or_pos (N * Bn) with hz | hz
    · have : N * x₁ * x₂ ≤ 0 := by
        calc N * x₁ * x₂ ≤ N * Bn * Bn := hx
          _ = 0 := by rw [hz, zero_mul]
      omega
    · have h3 : N * Bn * Bn < N * Bn * p := Nat.mul_lt_mul_of_pos_left (by omega) hz
      have h4 : 2 * (N * Bn * p) ≤ q := by
        calc 2 * (N * Bn * p) = 2 * Bn * N * p := by ring
          _ ≤ q := hP2
      omega
  have hE : 2 * p * infNorm ((c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s)) ≤ q * Bn :=
    (Nat.mul_le_mul_left _ hprod).trans h2p
  have hsmall : 2 * p * infNorm ((c₁ ⬝ᵥ vecCons 1 s) * (c₂ ⬝ᵥ vecCons 1 s)) + K₈ q r N k ℓ B
      + 2 * q * (r * K₉ N k ℓ ℓ' B' Bχ) < p * q := by
    have : q * Bn + q * Bn < p * q := by nlinarith
    omega
  have h := fheMult_spec hB0 hB hB0' hB' hqp s s₂ A e he c₁ c₂ h7 hsmall
  refine ⟨h.1, ?_⟩
  have : 2 * q * infNorm (fheMult B ℓ B' ℓ' r q p (refreshKey r B ℓ B' ℓ' s s₂ A e) c₁ c₂
      ⬝ᵥ vecCons 1 s₂) ≤ 2 * q * Bn := by
    refine h.2.trans ?_
    have : 2 * q * Bn = q * Bn + q * Bn := by ring
    omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

end Ops

end FheSchemes.BGV.Leveled
