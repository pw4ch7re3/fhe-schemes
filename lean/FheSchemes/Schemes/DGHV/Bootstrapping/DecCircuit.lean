/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Bootstrapping.ColumnSum
import FheSchemes.Common.EvalBound

/-!
# The squashed decryption circuit is permitted ([DGHV10, Theorem 6.2])

[DGHV10, §6.2, Theorem 6.2]: "Let `E` be the scheme above, and let `D_E` be the set of
augmented (squashed) decryption circuits. Then, `D_E ⊂ C(P_E)`." The proof expresses
`m' ← [c* − ⌊Σ s_i z_i⌉]_2` as a polynomial in the bits `s_i` and the bits of the `z_i`:

1. `a_i ← s_i · z_i` (degree 2 in the input bits);
2. the column Hamming weights `W_{−j}` of the bits of the `a_i`, whose bits are
   `e_{2^k}` of the column (Lemma 6.3, `ColumnSum`); since at most `θ` of the `s_i` are `1`,
   `W_{−j} ≤ θ` has `K` bits once `θ < 2^K`;
3. `⌊Σ_j 2^{−j} W_{−j}⌉ mod 2` from these `(n+1)·K` bits.

For step 3 the paper uses three-for-two adders and a degree-4 rounding under the promise that
`Σ s_i z_i` is within `1/4` of an integer, and bounds the degree by `32(n+1)^{1/log(3/2)}`. We
instead write step 3 as the multilinear interpolation of the boolean function itself
(`MvPoly.boolPoly`), of degree `(n+1)·K` and needing no promise on the ciphertext. The whole
circuit (`decPoly`) then has degree `≤ 2^K·(n+1)·K`, which for `K = ⌈log₂(θ+1)⌉` and
`n = ⌈log θ⌉ + 3` is `O(θ log² θ)` like the paper's `64 θ log² θ`.

* `decPoly_correct`: on the bits of `(S, z⃗, c*)` with `|S| < 2^K` it computes the squashed
  Decrypt `squashDec` (for every ciphertext, so Definition 2.5 needs no noise promise; the only
  promise is `|S| ≤ θ`, a property of the secret key).
* `decPoly_expand`: the same for the `z_i` produced by `expand` (reduced mod 2 first).
* `dAdd`, `dMul`: the augmented circuits of Definition 2.5 (`dAdd_correct`, `dMul_correct`).
* `evalBound_decPoly`, `evalBound_dMul`: size bounds `(L, d)`, carried through the circuit
  (`Common/EvalBound`).
* `theorem_6_2`: if `L_D² · (2^{ρ'+2})^{2d_D} ≤ 2^{η−4}` then both augmented circuits are
  permitted ([DGHV10, Remark 3.6]: this holds for `η = ρ·Θ(λ log² λ)`).
-/

namespace FheSchemes.DGHV.Squash

open MvPolynomial Finset MvPoly

variable {Θ : ℕ} (n K : ℕ)

/-- The ciphertext inputs: bit `j` of `Z_i = z_i·2^n` and the parity of `c*`. -/
abbrev CtVar (Θ n : ℕ) := (Fin Θ × Fin (n + 1)) ⊕ Unit

/-- All inputs of one decryption: the secret-key bits `s_i` and a ciphertext. -/
abbrev DecVar (Θ n : ℕ) := Fin Θ ⊕ CtVar Θ n

/-- Step 1–2: bit `k` of the weight of column `j`, `e_{2^k}(s_1 Z_{1,j}, …, s_Θ Z_{Θ,j})`. -/
noncomputable def colPoly (j : Fin (n + 1)) (k : ℕ) : MvPolynomial (DecVar Θ n) ℤ :=
  bind₁ (fun i : Fin Θ => X (Sum.inl i) * X (Sum.inr (Sum.inl (i, j))))
    (esymm (Fin Θ) ℤ (2 ^ k))

/-- Step 3 as a boolean function of the column-weight bits `w_{j,k}`:
`⌊Σ_j 2^{j−n} Σ_k 2^k w_{j,k}⌉ mod 2`. -/
noncomputable def roundFn (w : Fin (n + 1) × Fin K → ZMod 2) : ZMod 2 :=
  ((round ((∑ j : Fin (n + 1), ∑ k : Fin K,
    ((w (j, k)).val : ℚ) * 2 ^ (k : ℕ) * 2 ^ (j : ℕ)) / 2 ^ n) : ℤ) : ZMod 2)

/-- **Algorithm** (the squashed decryption circuit, [DGHV10, §6.2]): `c* + ⌊Σ s_i z_i⌉ mod 2`. -/
noncomputable def decPoly : MvPolynomial (DecVar Θ n) ℤ :=
  X (Sum.inr (Sum.inr ())) +
    bind₁ (fun jk : Fin (n + 1) × Fin K => colPoly n jk.1 jk.2) (boolPoly (roundFn n K))

/-- The input bits: `s⃗` the indicator of `S`, the bits of `Z_i < 2^{n+1}`, and `c*`. -/
def decInput (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (c : ℤ) : DecVar Θ n → ℤ
  | .inl i => if i ∈ S then 1 else 0
  | .inr (.inl ij) => Decomp.digitNat 2 (Z ij.1) ij.2
  | .inr (.inr _) => c

lemma digitNat_two (v j : ℕ) : Decomp.digitNat 2 v j = 0 ∨ Decomp.digitNat 2 v j = 1 := by
  have := Decomp.digitNat_lt (B := 2) two_pos v j; omega

lemma eval_colPoly (S : Finset (Fin Θ)) (Z : Fin Θ → ℕ) (c : ℤ) (j : Fin (n + 1)) (k : ℕ) :
    MvPolynomial.eval (decInput n S Z c) (colPoly n j k) =
      ((colWeight S Z j).choose (2 ^ k) : ℤ) := by
  rw [colPoly, eval_bind₁, colWeight, ← HammingWeight.eval_esymm_indicator]
  congr 2; funext i
  simp only [map_mul, eval_X, decInput, mem_filter]
  rcases digitNat_two (Z i) j with h | h <;> by_cases hi : i ∈ S <;> simp [h, hi]

/-- Rounding mod 2 is unchanged when some `z_i` move by multiples of 2. -/
lemma round_add_two_mul (x : ℚ) (k : ℤ) :
    ((round (x + 2 * k) : ℤ) : ZMod 2) = ((round x : ℤ) : ZMod 2) := by
  rw [show x + 2 * k = x + ((2 * k : ℤ) : ℚ) by push_cast; ring, round_add_intCast]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- **Correctness of the circuit** ([DGHV10, §6.2]): on the bits of `(S, z⃗ = Z⃗/2^n, c*)`
with `|S| < 2^K` and `Z_i < 2^{n+1}`, `decPoly` computes the squashed Decrypt. -/
theorem decPoly_correct (S : Finset (Fin Θ)) (hS : #S < 2 ^ K) (Z : Fin Θ → ℕ)
    (hZ : ∀ i, Z i < 2 ^ (n + 1)) (c : ℤ) :
    ((MvPolynomial.eval (decInput n S Z c) (decPoly n K) : ℤ) : ZMod 2) =
      squashDec S (fun i => (Z i : ℚ) / 2 ^ n) c := by
  rw [decPoly, map_add, eval_X, eval_bind₁, Int.cast_add, cast_eval_boolPoly]
  simp only [eval_colPoly]
  -- the bits of the column weights
  have hW : ∀ j : Fin (n + 1), ∑ k : Fin K,
      ((((((colWeight S Z j).choose (2 ^ (k : ℕ)) : ℕ) : ℤ) : ZMod 2)).val : ℚ) * 2 ^ (k : ℕ) =
        colWeight S Z j := fun j => by
    have hle : colWeight S Z j ≤ #S := card_le_card (filter_subset _ _)
    have h1 := Decomp.sum_digitNat_mul_pow 2 (colWeight S Z j) K
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    have h2 : ∀ k : Fin K, (((((colWeight S Z j).choose (2 ^ (k : ℕ)) : ℕ) : ℤ) : ZMod 2)).val =
        Decomp.digitNat 2 (colWeight S Z j) k := fun k => by
      rw [Int.cast_natCast, ZMod.val_natCast, HammingWeight.choose_two_pow_mod_two]; rfl
    simp only [h2]
    exact_mod_cast h1
  have hsum : (∑ j : Fin (n + 1), ∑ k : Fin K,
      ((((((colWeight S Z j).choose (2 ^ (k : ℕ)) : ℕ) : ℤ) : ZMod 2)).val : ℚ) * 2 ^ (k : ℕ) *
        2 ^ (j : ℕ)) / 2 ^ n = ∑ i ∈ S, (Z i : ℚ) / 2 ^ n := by
    rw [sum_eq_sum_colWeight n S Z hZ, ← sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, hW j]
  simp only [roundFn, decInput, hsum, squashDec]
  rw [Int.cast_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- Reducing every `Z_i` mod `2^{n+1}` (i.e. `z_i` mod 2) does not change the squashed
Decrypt. -/
theorem squashDec_emod (S : Finset (Fin Θ)) (Z : Fin Θ → ℤ) (c : ℤ) :
    squashDec S (fun i => ((Z i % 2 ^ (n + 1) : ℤ) : ℚ) / 2 ^ n) c =
      squashDec S (fun i => (Z i : ℚ) / 2 ^ n) c := by
  simp only [squashDec, Int.cast_sub]
  congr 1
  have h : ∑ i ∈ S, (Z i : ℚ) / 2 ^ n =
      ∑ i ∈ S, ((Z i % 2 ^ (n + 1) : ℤ) : ℚ) / 2 ^ n + 2 * ((∑ i ∈ S, Z i / 2 ^ (n + 1) : ℤ) : ℚ) := by
    rw [Int.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := Int.emod_add_mul_ediv (Z i) (2 ^ (n + 1))
    have h2 : ((2 : ℚ) ^ (n + 1)) = 2 * 2 ^ n := by ring
    field_simp
    have := congrArg (fun z : ℤ => (z : ℚ)) this
    push_cast at this
    rw [h2] at this
    linarith
  rw [h, round_add_two_mul]

/-- The ciphertext bits produced from the `z_i = expand …`: `Z_i = ⌊[c*·y_i]_2 · 2^n⌉ mod 2^{n+1}`. -/
noncomputable def expandBits (κ : ℕ) (u : Fin Θ → ℤ) (c : ℤ) : Fin Θ → ℕ := fun i =>
  (round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n) % 2 ^ (n + 1)).toNat

/-- **Correctness on actual ciphertexts**: on `(S, expand …, c*)`, `decPoly` computes the
squashed Decrypt; by `squash_correct` (Lemma 6.1) this is `Decrypt(p, c*)` under the noise
promise of a permitted evaluation. -/
theorem decPoly_expand (S : Finset (Fin Θ)) (hS : #S < 2 ^ K) (κ : ℕ) (u : Fin Θ → ℤ) (c : ℤ) :
    ((MvPolynomial.eval (decInput n S (expandBits n κ u c) c) (decPoly n K) : ℤ) : ZMod 2) =
      squashDec S (expand n κ u c) c := by
  have hpos : (0 : ℤ) < 2 ^ (n + 1) := by positivity
  rw [decPoly_correct n K S hS (expandBits n κ u c) (fun i => by
    simp only [expandBits]
    have h1 := Int.emod_lt_of_pos (round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n)) hpos
    have h0 := Int.emod_nonneg (round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n)) hpos.ne'
    rw [Int.toNat_lt h0]
    exact_mod_cast h1)]
  have hcast : ∀ i, ((expandBits n κ u c i : ℕ) : ℚ) =
      ((round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n) % 2 ^ (n + 1) : ℤ) : ℚ) := fun i => by
    simp only [expandBits]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  simp only [hcast]
  rw [squashDec_emod]
  rfl

/-! ### Size of the circuit -/

/-- The bound `L_D = 1 + 4^m·((Θ+1)^{2^{K−1}})^m`, `m = (n+1)·K`. -/
noncomputable def decL (Θ : ℕ) : ℝ :=
  1 + 4 ^ ((n + 1) * K) * (((Θ + 1 : ℕ) : ℝ) ^ 2 ^ (K - 1)) ^ ((n + 1) * K)

/-- The degree bound `d_D = max(1, 2^K·(n+1)·K)`. -/
def decD : ℕ := max 1 (2 ^ K * ((n + 1) * K))

lemma evalBound_colPoly (j : Fin (n + 1)) (k : Fin K) :
    EvalBound (colPoly (Θ := Θ) n j k) (((Θ + 1 : ℕ) : ℝ) ^ 2 ^ (K - 1)) (2 ^ K) := by
  have h := (evalBound_esymm (σ := Fin Θ) (2 ^ (k : ℕ))).bind₁
    (g := fun i : Fin Θ => (X (Sum.inl i) * X (Sum.inr (Sum.inl (i, j))) :
      MvPolynomial (DecVar Θ n) ℤ))
    (fun i => (evalBound_X _).mul (evalBound_X _)) (by norm_num)
  have hk : (k : ℕ) ≤ K - 1 := by omega
  refine h.mono ?_ ?_
  · simp only [mul_one, one_pow, Fintype.card_fin]
    calc ((Θ.choose (2 ^ (k : ℕ)) : ℕ) : ℝ) ≤ ((Θ + 1 : ℕ) : ℝ) ^ 2 ^ (k : ℕ) := by
          exact_mod_cast (Nat.choose_le_pow Θ _).trans (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos Θ)
          (Nat.pow_le_pow_right two_pos hk)
  · calc (1 + 1) * 2 ^ (k : ℕ) = 2 ^ ((k : ℕ) + 1) := by ring
      _ ≤ 2 ^ K := Nat.pow_le_pow_right two_pos (by omega)

theorem evalBound_decPoly : EvalBound (decPoly (Θ := Θ) n K) (decL n K Θ) (decD n K) := by
  have h1 : 1 ≤ ((Θ + 1 : ℕ) : ℝ) ^ 2 ^ (K - 1) :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos Θ)
  have h := (evalBound_boolPoly (roundFn n K)).bind₁
    (g := fun jk : Fin (n + 1) × Fin K => colPoly (Θ := Θ) n jk.1 jk.2)
    (fun jk => evalBound_colPoly n K jk.1 jk.2) h1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact (evalBound_X _).add h

/-! ### The augmented circuits of Definition 2.5 -/

/-- Inputs of an augmented circuit: the key bits and two ciphertexts. -/
abbrev AugVar (Θ n : ℕ) := Fin Θ ⊕ (CtVar Θ n ⊕ CtVar Θ n)

/-- Decryption of the first / second ciphertext inside the augmented circuit. -/
def decL₁ : DecVar Θ n → AugVar Θ n := Sum.map id Sum.inl
def decL₂ : DecVar Θ n → AugVar Θ n := Sum.map id Sum.inr

/-- **Algorithm** (`D_add`, Definition 2.5): decrypt both ciphertexts and add. -/
noncomputable def dAdd : MvPolynomial (AugVar Θ n) ℤ :=
  rename (decL₁ n) (decPoly n K) + rename (decL₂ n) (decPoly n K)

/-- **Algorithm** (`D_mul`, Definition 2.5): decrypt both ciphertexts and multiply. -/
noncomputable def dMul : MvPolynomial (AugVar Θ n) ℤ :=
  rename (decL₁ n) (decPoly n K) * rename (decL₂ n) (decPoly n K)

/-- The inputs of an augmented circuit. -/
def augInput (S : Finset (Fin Θ)) (Z₁ Z₂ : Fin Θ → ℕ) (c₁ c₂ : ℤ) : AugVar Θ n → ℤ
  | .inl i => if i ∈ S then 1 else 0
  | .inr (.inl v) => decInput n S Z₁ c₁ (.inr v)
  | .inr (.inr v) => decInput n S Z₂ c₂ (.inr v)

lemma augInput_comp₁ (S : Finset (Fin Θ)) (Z₁ Z₂ : Fin Θ → ℕ) (c₁ c₂ : ℤ) :
    augInput n S Z₁ Z₂ c₁ c₂ ∘ decL₁ n = decInput n S Z₁ c₁ := by
  funext v; rcases v with i | v <;> rfl

lemma augInput_comp₂ (S : Finset (Fin Θ)) (Z₁ Z₂ : Fin Θ → ℕ) (c₁ c₂ : ℤ) :
    augInput n S Z₁ Z₂ c₁ c₂ ∘ decL₂ n = decInput n S Z₂ c₂ := by
  funext v; rcases v with i | v <;> rfl

theorem dAdd_correct (S : Finset (Fin Θ)) (hS : #S < 2 ^ K) (Z₁ Z₂ : Fin Θ → ℕ)
    (hZ₁ : ∀ i, Z₁ i < 2 ^ (n + 1)) (hZ₂ : ∀ i, Z₂ i < 2 ^ (n + 1)) (c₁ c₂ : ℤ) :
    ((MvPolynomial.eval (augInput n S Z₁ Z₂ c₁ c₂) (dAdd n K) : ℤ) : ZMod 2) =
      squashDec S (fun i => (Z₁ i : ℚ) / 2 ^ n) c₁ + squashDec S (fun i => (Z₂ i : ℚ) / 2 ^ n) c₂ := by
  rw [dAdd, map_add, eval_rename, eval_rename, augInput_comp₁, augInput_comp₂, Int.cast_add,
    decPoly_correct n K S hS Z₁ hZ₁, decPoly_correct n K S hS Z₂ hZ₂]

theorem dMul_correct (S : Finset (Fin Θ)) (hS : #S < 2 ^ K) (Z₁ Z₂ : Fin Θ → ℕ)
    (hZ₁ : ∀ i, Z₁ i < 2 ^ (n + 1)) (hZ₂ : ∀ i, Z₂ i < 2 ^ (n + 1)) (c₁ c₂ : ℤ) :
    ((MvPolynomial.eval (augInput n S Z₁ Z₂ c₁ c₂) (dMul n K) : ℤ) : ZMod 2) =
      squashDec S (fun i => (Z₁ i : ℚ) / 2 ^ n) c₁ * squashDec S (fun i => (Z₂ i : ℚ) / 2 ^ n) c₂ := by
  rw [dMul, map_mul, eval_rename, eval_rename, augInput_comp₁, augInput_comp₂, Int.cast_mul,
    decPoly_correct n K S hS Z₁ hZ₁, decPoly_correct n K S hS Z₂ hZ₂]

lemma two_le_decL : 2 ≤ decL n K Θ := by
  unfold decL
  have : (1 : ℝ) ≤ 4 ^ ((n + 1) * K) * (((Θ + 1 : ℕ) : ℝ) ^ 2 ^ (K - 1)) ^ ((n + 1) * K) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast Nat.succ_pos Θ)))
  linarith

lemma one_le_decL : 1 ≤ decL n K Θ := by linarith [two_le_decL (Θ := Θ) n K]

theorem evalBound_dAdd :
    EvalBound (dAdd (Θ := Θ) n K) (decL n K Θ ^ 2) (2 * decD n K) := by
  have h := ((evalBound_decPoly (Θ := Θ) n K).rename (decL₁ n)).add
    ((evalBound_decPoly (Θ := Θ) n K).rename (decL₂ n))
  have hL := two_le_decL (Θ := Θ) n K
  refine h.mono (by nlinarith) (by simp; omega)

theorem evalBound_dMul :
    EvalBound (dMul (Θ := Θ) n K) (decL n K Θ ^ 2) (2 * decD n K) := by
  have h := ((evalBound_decPoly (Θ := Θ) n K).rename (decL₁ n)).mul
    ((evalBound_decPoly (Θ := Θ) n K).rename (decL₂ n))
  exact h.mono (by rw [sq]) (by omega)

end FheSchemes.DGHV.Squash

namespace FheSchemes.DGHV

open MvPoly

/-- **Lemma 3.5** from a circuit bound: if `|f(x)| ≤ L·B^d` for inputs `≤ B` (`L ≥ 1`) and
`L·(2^{ρ'+2})^d ≤ 2^{η−4}`, then `f` is permitted. -/
theorem permitted_of_evalBound {t ρ' η : ℕ} {f : MvPolynomial (Fin t) ℤ} {L : ℝ} {d : ℕ}
    (hf : EvalBound f L d) (hL : 1 ≤ L)
    (h : L * ((2 : ℝ) ^ (ρ' + 2)) ^ d ≤ (2 : ℝ) ^ ((η : ℝ) - 4)) : Permitted ρ' η f := by
  intro α hα x hx
  have hα0 : 0 ≤ α := by linarith
  set X : ℝ := ((2 : ℝ) ^ (ρ' + 2)) ^ d with hXdef
  have hX0 : 0 ≤ X := by positivity
  set B : ℝ := (2 : ℝ) ^ (α * ((ρ' : ℝ) + 2)) with hBdef
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  have hBd : B ^ d = X ^ α := by
    rw [hBdef, hXdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast; ring
  have h1 := hf B hB1 x fun i => (hx i).le
  rw [hBd] at h1
  refine h1.trans ?_
  have hLα : L ≤ L ^ α := Real.self_le_rpow_of_one_le hL hα
  calc L * X ^ α ≤ L ^ α * X ^ α :=
        mul_le_mul_of_nonneg_right hLα (Real.rpow_nonneg hX0 _)
    _ = (L * X) ^ α := (Real.mul_rpow (by linarith) hX0).symm
    _ ≤ ((2 : ℝ) ^ ((η : ℝ) - 4)) ^ α := Real.rpow_le_rpow (by positivity) h hα0
    _ = (2 : ℝ) ^ (α * ((η : ℝ) - 4)) := by rw [← Real.rpow_mul (by norm_num), mul_comm]

open _root_.FheSchemes.DGHV.Squash in
/-- **Theorem 6.2** ([DGHV10, §6.2]): `D_E ⊂ C(P_E)`. If
`L_D² · (2^{ρ'+2})^{2·d_D} ≤ 2^{η−4}` (with `L_D = decL`, `d_D = decD`), both augmented
squashed decryption circuits, as polynomials in their `t = Θ + 2(Θ(n+1) + 1)` input bits,
are permitted. With `θ < 2^K` (`|S| = θ`) they compute `Decrypt + Decrypt` and
`Decrypt · Decrypt` mod 2 (`dAdd_correct`, `dMul_correct`). -/
theorem theorem_6_2 {Θ : ℕ} (n K ρ' η : ℕ)
    (h : decL n K Θ ^ 2 * ((2 : ℝ) ^ (ρ' + 2)) ^ (2 * decD n K) ≤ (2 : ℝ) ^ ((η : ℝ) - 4)) :
    Permitted ρ' η (MvPolynomial.rename (Fintype.equivFin (AugVar Θ n)) (dAdd n K)) ∧
      Permitted ρ' η (MvPolynomial.rename (Fintype.equivFin (AugVar Θ n)) (dMul n K)) := by
  have hL : 1 ≤ decL n K Θ ^ 2 := one_le_pow₀ (one_le_decL n K)
  exact ⟨permitted_of_evalBound ((evalBound_dAdd n K).rename _) hL h,
    permitted_of_evalBound ((evalBound_dMul n K).rename _) hL h⟩

end FheSchemes.DGHV
