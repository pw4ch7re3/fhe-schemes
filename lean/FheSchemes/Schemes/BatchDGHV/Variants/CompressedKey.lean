/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Bootstrapping.Recrypt

/-!
# Batch DGHV with compressed public keys ([CLT13, App. D.1])

"In this section, we provide a complete description of our batch FHE scheme with the ciphertext
compression technique of [CNT12]. ... the ciphertext compression technique is applied to both
the public key elements `x_i`'s, `x'_i`'s and `Π_i`'s of the somewhat homomorphic scheme, and to
the encryption `σ_i`'s of the secret key bits." ([CLT13, App. D])

* **KeyGen** ([CLT13, App. D.1]): `x_0 = q_0·π`; with a seed `se_1`, `χ_i, χ'_i, χ^Π_i ∈ [0, x_0)`
  and `x_i = χ_i − Δ_i`, `Δ_i = [χ_i]_π + ξ_i·π − CRT_{p_0,…,p_{ℓ−1}}(2r_{i,0}, …, 2r_{i,ℓ−1})`,
  `ξ_i ← ℤ ∩ [0, 2^{λ+log₂ℓ+ℓ·η}/π)`; likewise `x'_i` with residues `2r'_{i,j} + δ_{i,j}` and `Π_i`
  with residues `2ϖ_{i,j} + δ_{i,j}·2^{ρ'+1}`; the hint `u` from a seed `se_2` (`hintGenB`); with a
  seed `se_3`, `σ_i = χ^σ_i − Δ^σ_i` with residues `2r''_{i,j} + s_{j,i}`. The public key stores
  `x_0`, the seeds and the corrections `Δ`. As in the formalization of [CNT12] the pseudo-random
  outputs `χ = f(se)` are kept abstract: the public key stores the values `χ` (in place of `se`).
* **Encrypt, Add, Mult, Decrypt, Expand, Recrypt**: those of the batch scheme on the recomputed
  `x_i = χ_i − Δ_i` (`CPublicKey.toPK`).

`sub_deltaC`: `χ − Δ = (⌊χ/π⌉ − ξ)·π + CRT(a)`, so a compressed key element is a key element of
the batch scheme (`keyOf`) with quotient `⌊χ/π⌉ − ξ` (`toPK_keyOfC`). Hence `KeyInv` holds
(`keyOfC_keyInv`) and Lemma 1 (`lemma_1C`) and Recrypt (`recryptC_correct`) carry over.
-/

namespace FheSchemes.BatchDGHV.Compressed

open Finset MvPolynomial MvPoly DGHV.Squash

variable {ℓ τ Θ t : ℕ}

/-- `π = ∏_j p_j` as an integer. -/
abbrev piZ (p : Fin ℓ → ℕ) : ℤ := ∏ j, (p j : ℤ)

/-- **Algorithm** (KeyGen correction, [CLT13, App. D.1]):
`Δ = [χ]_π + ξ·π − CRT_{p_0,…,p_{ℓ−1}}(a_0, …, a_{ℓ−1})`. -/
noncomputable def deltaC (p : Fin ℓ → ℕ) (χ ξ : ℤ) (a : Fin ℓ → ℤ) : ℤ :=
  centered (χ : ZMod (∏ j, p j)) + ξ * piZ p - crt p a

/-- The quotient `⌊χ/π⌉ − ξ` of `χ − Δ`. -/
noncomputable def quotC (p : Fin ℓ → ℕ) (χ ξ : ℤ) : ℤ :=
  (χ - centered (χ : ZMod (∏ j, p j))) / piZ p - ξ

/-- **Lemma.** `χ − Δ = (⌊χ/π⌉ − ξ)·π + CRT(a)`. -/
theorem sub_deltaC {p : Fin ℓ → ℕ} (hπ : 0 < ∏ j, p j) (χ ξ : ℤ) (a : Fin ℓ → ℤ) :
    χ - deltaC p χ ξ a = quotC p χ ξ * piZ p + crt p a := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := ∏ j, p j) χ
  have hpi : piZ p = ((∏ j, p j : ℕ) : ℤ) := by push_cast; rfl
  have hne : piZ p ≠ 0 := by rw [hpi]; exact_mod_cast hπ.ne'
  have hq : (χ - centered (χ : ZMod (∏ j, p j))) / piZ p = -k := by
    rw [hk, ← hpi, show χ - (χ + k * piZ p) = -k * piZ p by ring, Int.mul_ediv_cancel _ hne]
  unfold deltaC quotC
  rw [hq, hk, ← hpi]
  ring

/-- **Definition** (compressed public key, [CLT13, App. D.1]): `x_0`, the pseudo-random
values `χ = f_1(se_1)` and the corrections `Δ`. -/
structure CPublicKey (ℓ τ : ℕ) where
  /-- `x_0 = q_0·π`. -/
  x0 : ℤ
  /-- `χ_1, …, χ_τ`. -/
  χ : Fin τ → ℤ
  /-- `χ'_0, …, χ'_{ℓ−1}`. -/
  χ' : Fin ℓ → ℤ
  /-- `χ^Π_0, …, χ^Π_{ℓ−1}`. -/
  χPi : Fin ℓ → ℤ
  /-- `Δ_1, …, Δ_τ`. -/
  Δ : Fin τ → ℤ
  /-- `Δ'_0, …, Δ'_{ℓ−1}`. -/
  Δ' : Fin ℓ → ℤ
  /-- `Δ^Π_0, …, Δ^Π_{ℓ−1}`. -/
  ΔPi : Fin ℓ → ℤ

/-- **Algorithm** (recomputing the key, [CLT13, App. D.1, Encrypt]): `x_i = χ_i − Δ_i`,
`x'_i = χ'_i − Δ'_i`, `Π_i = χ^Π_i − Δ^Π_i`. -/
def CPublicKey.toPK (pk : CPublicKey ℓ τ) : PublicKey ℓ τ :=
  ⟨pk.x0, fun i => pk.χ i - pk.Δ i, fun i => pk.χ' i - pk.Δ' i, fun i => pk.χPi i - pk.ΔPi i⟩

/-- The coins of the compressed KeyGen once `p⃗`, `q_0` are fixed. -/
structure CKeyCoins (ℓ τ : ℕ) where
  χ : Fin τ → ℤ
  χ' : Fin ℓ → ℤ
  χPi : Fin ℓ → ℤ
  ξ : Fin τ → ℤ
  ξ' : Fin ℓ → ℤ
  ξPi : Fin ℓ → ℤ
  rx : Fin τ → Fin ℓ → ℤ
  rx' : Fin ℓ → Fin ℓ → ℤ
  w : Fin ℓ → Fin ℓ → ℤ

/-- **Algorithm** (KeyGen, [CLT13, App. D.1]) on explicit coins. -/
noncomputable def keyOfC (ρ' : ℕ) (p : Fin ℓ → ℕ) (q0 : ℕ) (c : CKeyCoins ℓ τ) :
    CPublicKey ℓ τ where
  x0 := (q0 : ℤ) * piZ p
  χ := c.χ
  χ' := c.χ'
  χPi := c.χPi
  Δ i := deltaC p (c.χ i) (c.ξ i) fun j => 2 * c.rx i j
  Δ' i := deltaC p (c.χ' i) (c.ξ' i) fun j => 2 * c.rx' i j + δ i j
  ΔPi i := deltaC p (c.χPi i) (c.ξPi i) fun j => 2 * c.w i j + δ i j * 2 ^ (ρ' + 1)

/-- The coins of the batch KeyGen that the compressed key stands for. -/
noncomputable def coinsC (p : Fin ℓ → ℕ) (c : CKeyCoins ℓ τ) : KeyCoins ℓ τ where
  qx i := quotC p (c.χ i) (c.ξ i)
  rx := c.rx
  qx' i := quotC p (c.χ' i) (c.ξ' i)
  rx' := c.rx'
  qPi i := quotC p (c.χPi i) (c.ξPi i)
  w := c.w

/-- **The recomputed key is a key of the batch scheme** (`keyOf`). -/
theorem toPK_keyOfC (ρ' : ℕ) {p : Fin ℓ → ℕ} (hπ : 0 < ∏ j, p j) (q0 : ℕ) (c : CKeyCoins ℓ τ) :
    (keyOfC ρ' p q0 c).toPK = keyOf ρ' p q0 (coinsC p c) := by
  simp only [CPublicKey.toPK, keyOfC, keyOf, coinsC, sub_deltaC hπ]

/-- **The compressed KeyGen satisfies `KeyInv`**. -/
theorem keyOfC_keyInv {ρ ρ' q0 : ℕ} {p : Fin ℓ → ℕ} (hp : CRTModuli p) (hq0 : 0 < q0)
    (c : CKeyCoins ℓ τ) (hrx : ∀ i j, 2 * |c.rx i j| < 2 ^ ρ') (hrx' : ∀ i j, |c.rx' i j| < 2 ^ ρ)
    (hw : ∀ i j, |c.w i j| < 2 ^ ρ) : KeyInv ρ ρ' p (keyOfC ρ' p q0 c).toPK := by
  rw [toPK_keyOfC ρ' hp.prod_pos]
  exact keyOf_keyInv hp hq0 _ hrx hrx' hw

/-- **Algorithm** (Encrypt, [CLT13, App. D.1]): eq. (5) on the recomputed key. -/
noncomputable def encC (pk : CPublicKey ℓ τ) (m : Fin ℓ → ZMod 2) (b : Fin τ → ℤ)
    (b' : Fin ℓ → ℤ) : ℤ :=
  enc pk.toPK m b b'

/-- **Correctness** ([CLT13, Lemma 1] for the compressed scheme). -/
theorem lemma_1C {ρ ρ' α α' η n q0 : ℕ} {p : Fin ℓ → ℕ} (hpc : CRTModuli p) (hq0 : 0 < q0)
    (c : CKeyCoins ℓ τ) (hrx : ∀ i j, 2 * |c.rx i j| < 2 ^ ρ') (hrx' : ∀ i j, |c.rx' i j| < 2 ^ ρ)
    (hw : ∀ i j, |c.w i j| < 2 ^ ρ) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hn : 1 ≤ n) (hη : n + 4 ≤ η)
    (hpar : noiseB ℓ τ ρ ρ' α α' < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2))
    {C : ACirc t} (hC : Permitted ℓ α' ρ' η n C.toPoly) (m : Fin t → Fin ℓ → ZMod 2)
    {b : Fin t → Fin τ → ℤ} {b' : Fin t → Fin ℓ → ℤ} (hb : ∀ k i, |b k i| < 2 ^ α)
    (hb' : ∀ k i, |b' k i| < 2 ^ α') :
    let pk := keyOfC ρ' p q0 c
    dec p (eval pk.toPK C fun k => encC pk (m k) (b k) (b' k)) =
      fun j => evalPlain C fun k => m k j :=
  lemma_1 (keyOfC_keyInv hpc hq0 c hrx hrx' hw) hp hn hη hpar hC m hb hb'

/-! ### The encrypted secret key -/

/-- **Algorithm** (the compressed `σ_i`, [CLT13, App. D.1]): `σ_i = χ^σ_i − Δ^σ_i` with
`Δ^σ_i = [χ^σ_i]_π + ξ^σ_i·π − CRT(2r''_{i,0} + s_{0,i}, …, 2r''_{i,ℓ−1} + s_{ℓ−1,i})`. -/
noncomputable def sigmaC (p : Fin ℓ → ℕ) (S : Fin ℓ → Finset (Fin Θ)) (χσ ξσ : Fin Θ → ℤ)
    (r : Fin Θ → Fin ℓ → ℤ) (i : Fin Θ) : ℤ :=
  χσ i - deltaC p (χσ i) (ξσ i) fun j => 2 * r i j + ((keyBit S j i).val : ℤ)

/-- **Recrypt is correct with the compressed `σ_i`** ([CLT13, App. D.1, Recrypt]): slot `j` of
`Recrypt(c)` is the squashed decryption of slot `j` of `c`, for noises `|r''_{i,j}| < 2^ρ`,
`ρ ≤ ρ'`. -/
theorem recryptC_correct {ρ ρ' α' η n K κ : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hpc : CRTModuli p) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hn : 1 ≤ n)
    (hη : n + 4 ≤ η) (hℓ : 1 ≤ ℓ) (hρ : ρ ≤ ρ')
    (hD : Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (DecVar Θ n)) (decPoly n K)))
    {S : Fin ℓ → Finset (Fin Θ)} (hS : ∀ j, #(S j) < 2 ^ K) (χσ ξσ : Fin Θ → ℤ)
    {r : Fin Θ → Fin ℓ → ℤ} (hr : ∀ i j, |r i j| < 2 ^ ρ) (u : Fin Θ → ℤ) (c : ℤ) (j : Fin ℓ) :
    dec p (recrypt pk n K κ u (sigmaC p S χσ ξσ r) c) j =
      squashDec (S j) (expand n κ u c) c := by
  refine recrypt_correct_gen hk hp hn hη hℓ hD hS id _ u c j fun i => ?_
  set v : ℤ := ((keyBit S j i).val : ℤ)
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by
    have := ZMod.val_lt (keyBit S j i); simp only [v]; omega
  refine ⟨2 * r i j + v, ?_, ?_, ?_⟩
  · unfold sigmaC
    rw [sub_deltaC hpc.prod_pos]
    exact keyOf_modEq hpc _ (fun j' => 2 * r i j' + ((keyBit S j' i).val : ℤ)) j
  · simp only [v, id]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    exact ZMod.natCast_zmod_val _
  · have h1 := hr i j
    have h2 : (2 : ℤ) ^ ρ ≤ 2 ^ ρ' := pow_le_pow_right₀ (by norm_num) hρ
    have h3 : (1 : ℤ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
    have h6 : (2 : ℤ) ^ (α' + ρ' + 2) = 4 * 2 ^ (α' + ρ') := by
      rw [pow_add]; ring
    have h7 : (2 : ℤ) ^ ρ' ≤ 2 ^ (α' + ρ') := by
      rw [pow_add]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have habs : |2 * r i j + v| ≤ 2 * |r i j| + 1 := by
      have := abs_add_le (2 * r i j) v
      rw [abs_mul, abs_two, abs_of_nonneg hv0] at this
      linarith
    have : (ℓ : ℤ) * 2 ^ (α' + ρ' + 2) ≥ 4 * 2 ^ (α' + ρ') := by
      rw [h6]; nlinarith [show (0 : ℤ) ≤ 2 ^ (α' + ρ') by positivity]
    have hr1 : |r i j| ≤ 2 ^ ρ - 1 := by linarith [h1]
    linarith

end FheSchemes.BatchDGHV.Compressed
