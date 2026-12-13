/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Bootstrapping.Squash
import FheSchemes.Schemes.DGHV.Bootstrapping.DecCircuit

/-!
# Batch DGHV: bootstrapping and permutations ([CLT13, §4.2, §4.3, App. D.1])

* `permitted_of_evalBound`: the batch analogue of [DGHV10, Lemma 3.5] for the permitted
  circuits of [CLT13, App. A]: `|f(x)| ⩽ L·B^d` for inputs `⩽ B` and
  `L·(ℓ·2^{α'+ρ'+2})^d ⩽ 2^{η−3−n}` make `f` permitted.
* `theorem_2` — **Theorem 2** ("Let `E` be the above scheme, and let `D_E` be the set of
  augmented (squashed) decryption circuits. Then `D_E ⊂ C(P_E)`"; "the proof … is identical
  to the proof of Theorem 5.1 in [CMNT11]"): the augmented circuits `dAdd`, `dMul` of the
  squashed decryption circuit `decPoly` (`FheSchemes.Schemes.DGHV.Bootstrapping.DecCircuit`)
  are permitted under the size condition. The batch decryption equation (13) is the DGHV
  equation (14) in each slot, so the circuit is the same.
* **Recrypt** ([CLT13, §4.2, App. D.1]): "Apply the decryption circuit to the expanded
  ciphertext `z`, and the encrypted secret key bits `σ_i`", where
  "`σ_i = BDGHV.Encrypt(s_{0,i}, …, s_{ℓ−1,i})`". The ciphertext bits (the bits of the `z_i`
  and `c mod 2`) enter the circuit as the integers `0, 1`.
* **Permute** ([CLT13, §4.3]): "`σ^ζ_i = BDGHV.Encrypt(s_{ζ(0),i}, …, s_{ζ(ℓ−1),i})`.
  Performing the ciphertext refresh operation with the `σ^ζ_i`'s instead of the `σ_i`'s gives
  a ciphertext of the plaintext vector `(m_{ζ(0)}, …, m_{ζ(ℓ−1)})`."
* `recrypt_correct` covers both: with `σ_i` encrypting `(s_{π(j),i})_j` for any map
  `π : Fin ℓ → Fin ℓ`, slot `j` of the refreshed ciphertext decrypts to slot `π(j)` of the
  input ("the Recrypt operation is done in parallel over the `ℓ` slots"). `π = id` is Recrypt,
  a permutation `ζ` is ℓ-Permute.
-/

namespace FheSchemes.BatchDGHV

open Finset MvPolynomial MvPoly DGHV.Squash

variable {ℓ τ t Θ : ℕ}

/-! ### Permitted circuits from size bounds -/

/-- The batch analogue of [DGHV10, Lemma 3.5]: if `|f(x)| ⩽ L·B^d` for inputs `⩽ B`
(`L ⩾ 1`) and `L·(ℓ·2^{α'+ρ'+2})^d ⩽ 2^{η−3−n}`, then `f` is permitted. -/
theorem permitted_of_evalBound {α' ρ' η n : ℕ} (hℓ : 1 ≤ ℓ) {f : MvPolynomial (Fin t) ℤ}
    {L : ℝ} {d : ℕ} (hf : EvalBound f L d) (hL : 1 ≤ L)
    (h : L * ((ℓ : ℝ) * 2 ^ (α' + ρ' + 2)) ^ d ≤ 2 ^ (η - 3 - n)) :
    Permitted ℓ α' ρ' η n f := by
  intro i hi x hx
  set B : ℝ := (ℓ : ℝ) * 2 ^ (α' + ρ' + 2) with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hℓ)
    (one_le_pow₀ (by norm_num))
  have hxB : ∀ k, |((x k : ℤ) : ℝ)| ≤ B ^ i := fun k => by
    have h1 : ((ℓ : ℤ) ^ i * 2 ^ (i * (α' + ρ' + 2)) : ℤ) = ((ℓ : ℤ) * 2 ^ (α' + ρ' + 2)) ^ i := by
      rw [mul_pow, ← pow_mul, mul_comm (α' + ρ' + 2)]
    have h2 := (hx k).le
    rw [h1] at h2
    rw [← Int.cast_abs, hB]
    exact_mod_cast h2
  have h1 := hf (B ^ i) (one_le_pow₀ hB1) x hxB
  have hLi : L ≤ L ^ i := le_self_pow₀ hL (by omega)
  have h3 : L * (B ^ i) ^ d ≤ (2 : ℝ) ^ (i * (η - 3 - n)) := by
    calc L * (B ^ i) ^ d ≤ L ^ i * (B ^ d) ^ i := by
          rw [← pow_mul, ← pow_mul, mul_comm i d]
          exact mul_le_mul_of_nonneg_right hLi (by positivity)
      _ = (L * B ^ d) ^ i := (mul_pow _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (η - 3 - n)) ^ i := pow_le_pow_left₀ (by positivity) h i
      _ = (2 : ℝ) ^ (i * (η - 3 - n)) := by rw [← pow_mul, mul_comm]
  have : |((MvPolynomial.eval x f : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (i * (η - 3 - n)) := h1.trans h3
  rw [← Int.cast_abs] at this
  exact_mod_cast this

/-! ### Theorem 2 -/

/-- **Theorem 2** ([CLT13, §4.2]): `D_E ⊂ C(P_E)`. If
`L_D²·(ℓ·2^{α'+ρ'+2})^{2·d_D} ⩽ 2^{η−3−n}` (with `L_D = decL`, `d_D = decD`), both augmented
squashed decryption circuits, as polynomials in their input bits, are permitted. They
compute `Decrypt + Decrypt` and `Decrypt · Decrypt` slot-wise (`DGHV.Squash.dAdd_correct`,
`DGHV.Squash.dMul_correct` in each slot `j`, with `S = S_j`). -/
theorem theorem_2 (hℓ : 1 ≤ ℓ) (n K α' ρ' η : ℕ)
    (h : decL n K Θ ^ 2 * ((ℓ : ℝ) * 2 ^ (α' + ρ' + 2)) ^ (2 * decD n K) ≤ 2 ^ (η - 3 - n)) :
    Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (AugVar Θ n)) (dAdd n K)) ∧
      Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (AugVar Θ n)) (dMul n K)) := by
  have hL : 1 ≤ decL n K Θ ^ 2 := one_le_pow₀ (one_le_decL n K)
  exact ⟨permitted_of_evalBound hℓ ((evalBound_dAdd n K).rename _) hL h,
    permitted_of_evalBound hℓ ((evalBound_dMul n K).rename _) hL h⟩

/-! ### Recrypt and Permute -/

/-- The inputs of Recrypt: the encrypted key bits `σ_i`, the bits of the `z_i` and `c mod 2`. -/
def recInput (n : ℕ) (σ : Fin Θ → ℤ) (Z : Fin Θ → ℕ) (c : ℤ) : DecVar Θ n → ℤ
  | .inl i => σ i
  | .inr (.inl ij) => Decomp.digitNat 2 (Z ij.1) ij.2
  | .inr (.inr _) => c % 2

/-- **Algorithm** (Recrypt, [CLT13, §4.2, App. D.1]): evaluate the squashed decryption circuit
on the encrypted secret-key bits and the expanded ciphertext, reducing mod `x_0`. -/
noncomputable def recrypt (pk : PublicKey ℓ τ) (n K κ : ℕ) (u : Fin Θ → ℤ) (σ : Fin Θ → ℤ)
    (c : ℤ) : ℤ :=
  redX0 pk (MvPolynomial.eval (recInput n σ (expandBits n κ u c) c) (decPoly n K))

/-- The key bits `s_{j,i}` of the subsets `S_j`. -/
def keyBit (S : Fin ℓ → Finset (Fin Θ)) (j : Fin ℓ) (i : Fin Θ) : ZMod 2 :=
  if i ∈ S j then 1 else 0

lemma abs_digit_le (v j : ℕ) : |((Decomp.digitNat 2 v j : ℕ) : ℤ)| ≤ 1 := by
  rcases digitNat_two v j with h | h <;> simp [h]

/-- **Recrypt and ℓ-Permute are correct for any encrypted key bits `σ_i`** whose noise modulo
`p_j` is below `ℓ·2^{α'+ρ'+2}` (as for fresh encryptions, `recrypt_correct`, or for the
compressed `σ_i` of [CLT13, App. D.1]). -/
theorem recrypt_correct_gen {ρ ρ' α' η n K κ : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hn : 1 ≤ n) (hη : n + 4 ≤ η)
    (hℓ : 1 ≤ ℓ)
    (hD : Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (DecVar Θ n)) (decPoly n K)))
    {S : Fin ℓ → Finset (Fin Θ)} (hS : ∀ j, #(S j) < 2 ^ K) (π : Fin ℓ → Fin ℓ)
    (σ : Fin Θ → ℤ) (u : Fin Θ → ℤ) (c : ℤ) (j : Fin ℓ)
    (hσ : ∀ i, ∃ N : ℤ, σ i ≡ N [ZMOD p j] ∧ (N : ZMod 2) = keyBit S (π j) i ∧
      |N| < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2)) :
    dec p (recrypt pk n K κ u σ c) j = squashDec (S (π j)) (expand n κ u c) c := by
  classical
  set e := Fintype.equivFin (DecVar Θ n)
  choose N hN hNm hNb using hσ
  set x := recInput n σ (expandBits n κ u c) c
  set Nx : DecVar Θ n → ℤ := fun v => match v with
    | .inl i => N i
    | .inr w => x (.inr w)
  set mx : DecVar Θ n → ZMod 2 := fun v =>
    ((decInput n (S (π j)) (expandBits n κ u c) c v : ℤ) : ZMod 2)
  -- the value modulo `p_j`
  have h1 : recrypt pk n K κ u σ c ≡ MvPolynomial.eval (Nx ∘ e.symm) (rename e (decPoly n K)) [ZMOD p j] := by
    refine (redX0_modEq hk.x0_pos (hk.dvd_x0 j) _).trans ?_
    rw [eval_rename]
    refine eval_modEq _ fun v => ?_
    rcases v with i | w
    · simpa [Nx, x, recInput] using hN i
    · simp [Nx, x]
  have hNx : ∀ k, |(Nx ∘ e.symm) k| < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2) := fun k => by
    have hpos : (1 : ℤ) < ℓ * 2 ^ (α' + ρ' + 2) := by
      have : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
      have : (2 : ℤ) ≤ 2 ^ (α' + ρ' + 2) := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    simp only [Function.comp]
    rcases e.symm k with i | (ij | _)
    · exact hNb i
    · exact (abs_digit_le _ _).trans_lt hpos
    · have : |c % 2| ≤ 1 := by
        rw [abs_le]; constructor <;> omega
      exact this.trans_lt hpos
  have hm : ∀ k, (((Nx ∘ e.symm) k : ℤ) : ZMod 2) = (mx ∘ e.symm) k := fun k => by
    simp only [Function.comp]
    rcases e.symm k with i | (ij | _)
    · rw [hNm i]; simp [mx, decInput, keyBit]
    · simp [Nx, mx, x, recInput, decInput]
    · simp only [Nx, mx, x, recInput, decInput]
      exact (ZMod.intCast_mod c 2)
  obtain ⟨-, h2⟩ := slot_dec hD (hp j) hn hη h1 hNx hm
  simp only [dec]
  rw [h2, eval_map, eval₂_rename]
  have hcomp : (mx ∘ e.symm) ∘ e = mx := by funext v; simp
  rw [hcomp, ← decPoly_expand n K (S (π j)) (hS _) κ u c,
    show ((MvPolynomial.eval (decInput n (S (π j)) (expandBits n κ u c) c) (decPoly n K) : ℤ) :
      ZMod 2) = Int.castRingHom (ZMod 2)
        (MvPolynomial.eval (decInput n (S (π j)) (expandBits n κ u c) c) (decPoly n K))
    from rfl, eval₂_comp]
  rfl

/-- **Recrypt and ℓ-Permute are correct** ([CLT13, §4.2–4.3]). Let
`σ_i = Encrypt(pk, (s_{π(0),i}, …, s_{π(ℓ−1),i}))` with coins in range, and let the
renamed `decPoly` be permitted (e.g. under `decL·(ℓ·2^{α'+ρ'+2})^{d_D} ⩽ 2^{η−3−n}`, see
`permitted_of_evalBound`). Then slot `j` of `Recrypt(c)` decrypts to the squashed decryption of
slot `π(j)` of `c`; when `c` has the noise of a permitted evaluation (`squash_slot`), this is
slot `π(j)` of `Decrypt(sk, c)`. -/
theorem recrypt_correct {ρ ρ' α α' η n K κ : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hn : 1 ≤ n) (hη : n + 4 ≤ η)
    (hℓ : 1 ≤ ℓ) (hpar : noiseB ℓ τ ρ ρ' α α' < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2))
    (hD : Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (DecVar Θ n)) (decPoly n K)))
    {S : Fin ℓ → Finset (Fin Θ)} (hS : ∀ j, #(S j) < 2 ^ K) (π : Fin ℓ → Fin ℓ)
    {bσ : Fin Θ → Fin τ → ℤ} {b'σ : Fin Θ → Fin ℓ → ℤ} (hb : ∀ i k, |bσ i k| < 2 ^ α)
    (hb' : ∀ i k, |b'σ i k| < 2 ^ α') (u : Fin Θ → ℤ) (c : ℤ) (j : Fin ℓ) :
    let σ : Fin Θ → ℤ := fun i => enc pk (fun j' => keyBit S (π j') i) (bσ i) (b'σ i)
    dec p (recrypt pk n K κ u σ c) j = squashDec (S (π j)) (expand n κ u c) c := by
  intro σ
  refine recrypt_correct_gen hk hp hn hη hℓ hD hS π σ u c j fun i => ?_
  obtain ⟨N, h1, h2, h3⟩ := enc_noise hk (fun j' => keyBit S (π j') i) (hb i) (hb' i) j
  exact ⟨N, h1, h2, h3.trans_lt hpar⟩

/-- **Recrypt/Permute on an evaluated ciphertext**: combining `recrypt_correct` with
`squash_slot`, slot `j` of `Recrypt(c)` is slot `π(j)` of `Decrypt(sk, c)` when, for slot
`π(j)`, `c = a·p_{π(j)} + N` with `2^{n+2}|N| ⩽ p_{π(j)}` and `2^{n+1}|c| < 2^κ`. -/
theorem recrypt_dec {ρ ρ' α α' η n K κ θ : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hodd : ∀ j, Odd (p j))
    (hn : 1 ≤ n) (hη : n + 4 ≤ η) (hℓ : 1 ≤ ℓ)
    (hpar : noiseB ℓ τ ρ ρ' α α' < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2))
    (hD : Permitted ℓ α' ρ' η n (rename (Fintype.equivFin (DecVar Θ n)) (decPoly n K)))
    {S : Fin ℓ → Finset (Fin Θ)} (hSθ : ∀ j, #(S j) ≤ θ) (hθ : θ + 1 ≤ 2 ^ n)
    (hS : ∀ j, #(S j) < 2 ^ K) {u : Fin Θ → ℤ} (hu : ∀ j, HintValid κ (p j) (S j) u)
    (π : Fin ℓ → Fin ℓ)
    {bσ : Fin Θ → Fin τ → ℤ} {b'σ : Fin Θ → Fin ℓ → ℤ} (hb : ∀ i k, |bσ i k| < 2 ^ α)
    (hb' : ∀ i k, |b'σ i k| < 2 ^ α') {c : ℤ} (j : Fin ℓ) {a N : ℤ}
    (hc : c = a * p (π j) + N) (hN : 2 ^ (n + 2) * |N| ≤ p (π j)) (hcκ : 2 ^ (n + 1) * |c| < 2 ^ κ) :
    let σ : Fin Θ → ℤ := fun i => enc pk (fun j' => keyBit S (π j') i) (bσ i) (b'σ i)
    dec p (recrypt pk n K κ u σ c) j = dec p c (π j) := by
  intro σ
  rw [recrypt_correct hk hp hn hη hℓ hpar hD hS π hb hb' u c j,
    squash_slot (hodd _) (hSθ _) hθ (hu _) hc hN hcκ]
  rfl

end FheSchemes.BatchDGHV
