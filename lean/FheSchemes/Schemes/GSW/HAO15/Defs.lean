/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.AP.Defs
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Matrix GSW-FHE  ([HAO15, §3.1])

[HAO15, §3.1]: the message space is `{0,1}^{r×r}`, the secret key is
`S = [I_r ‖ −S̄] ∈ ℤ_q^{r×(n+r)}`, ciphertexts are `C ∈ ℤ_q^{(n+r)×N}`, `N = (n+r)ℓ`, the gadget
is `G = gᵗ ⊗ I_{n+r}`, and

* `SecEnc_S(M) = [S̄A + E; A] + [M S; 0] G`,
* `PubEnc_pk(M) = B R + ∑_{M[i,j]=1} P^{(i,j)}` with `B = [S̄A + E; A]`,
  `P^{(i,j)} = B R^{(i,j)} + [M^{(i,j)} S; 0] G`,
* `Dec_S(C) = (⌊⟨s_i, c_{jℓ−1}⟩⌉₂)_{i,j}`,
* `C₁ ⊕ C₂ = C₁ + C₂`, `C₁ ⊡ C₂ = C₁ G⁻¹(C₂)`.

[HAO15, Definition 4]: `C` encrypts `M` with noise `E` if `E = S C − M S G (mod q)`.

Our choices (worst case, as for [AP14] in `GSW/AP/Defs`): rows are indexed by `Fin r ⊕ Fin n`
(the paper's first `r` rows, then the last `n`), columns by `Row × Fin ℓ`; a base `B` with
`Q ≤ B^ℓ` replaces `2`, and `G⁻¹` is the deterministic base-`B` digit decomposition. The
paper's subgaussian statement of Lemma 5 becomes an `ℓ∞` bound, with the factor `M₁ E₂` bounded
by the largest row `ℓ₁` norm of `M₁` (which is `1` for the diagonal and permutation messages
used in [HAO15, §3.2, §4]). Messages are integer matrices.

* `secEnc`, `IsMat.secEnc`, `pubEnc`, `IsMat.pubEnc` : correctness of both encryptions
  ("the correctness of our symmetric encryption can be proven immediately").
* `dec_eq_of_isMat` : [HAO15, Lemma 3].
* `IsMat.add`, `IsMat.mult` : [HAO15, Lemma 5], `E_mult = E₁ G⁻¹(C₂) + M₁ E₂`.
-/

namespace FheSchemes.GSW.HAO

open Matrix Decomp
open FheSchemes.GSW.AP (dist0 bitZ vecMulZ abs_vecMulZ_le decide_dist0_eq)

variable {Q B ℓ r n : ℕ}

/-- Rows of a ciphertext: the first `r`, then the last `n` ([HAO15, §3.1]). -/
abbrev Row (r n : ℕ) := Fin r ⊕ Fin n

/-- Columns of a ciphertext, `N = (n + r)ℓ`. -/
abbrev Col (r n ℓ : ℕ) := Row r n × Fin ℓ

/-- Ciphertexts `ℤ_q^{(n+r)×N}`. -/
abbrev Ct (Q r n ℓ : ℕ) := Matrix (Row r n) (Col r n ℓ) (ZMod Q)

/-- Integer matrices read in `ℤ_Q`. -/
abbrev castM {α β : Type*} (Q : ℕ) (M : Matrix α β ℤ) : Matrix α β (ZMod Q) :=
  M.map (Int.cast : ℤ → ZMod Q)

/-- **Definition** ([HAO15, §3.1]). `G = gᵗ ⊗ I_{n+r}`. -/
def gadget (B ℓ : ℕ) : Ct Q r n ℓ :=
  fun i x => if i = x.1 then (B : ZMod Q) ^ (x.2 : ℕ) else 0

/-- **Definition** (`G⁻¹`, deterministic base-`B` digits). -/
def ginv (B ℓ : ℕ) (C : Ct Q r n ℓ) : Matrix (Col r n ℓ) (Col r n ℓ) (ZMod Q) :=
  fun x c => (digitNat B (C x.1 c).val x.2 : ZMod Q)

theorem sum_pow_mul_digit [NeZero Q] (hB : Q ≤ B ^ ℓ) (x : ZMod Q) :
    ∑ j : Fin ℓ, (B : ZMod Q) ^ (j : ℕ) * (digitNat B x.val j : ZMod Q) = x :=
  congrFun (bitDecompInv_bitDecomp hB (fun _ : Fin 1 => x)) 0

theorem gadget_mul_ginv [NeZero Q] (hB : Q ≤ B ^ ℓ) (C : Ct Q r n ℓ) :
    gadget B ℓ * ginv B ℓ C = C := by
  ext i c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gadget, ite_mul, zero_mul, ginv]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simpa using sum_pow_mul_digit hB (C i c)

theorem val_ginv_lt (hB0 : 0 < B) (hBQ : B ≤ Q) (C : Ct Q r n ℓ) (x c : Col r n ℓ) :
    (ginv B ℓ C x c).val < B := by
  have h := digitNat_lt hB0 (C x.1 c).val x.2
  simp only [ginv]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h hBQ)]
  exact h

/-- **Definition** ([HAO15, §3.1] `KeyGen`). `S = [I_r ‖ −S̄]`. -/
def key (Sbar : Matrix (Fin r) (Fin n) (ZMod Q)) : Matrix (Fin r) (Row r n) (ZMod Q) :=
  fromCols 1 (-Sbar)

/-- **Definition** ([HAO15, Definition 4]). `C` encrypts `M` with noise `E`,
`S C = E + M S G`, `‖E‖∞ ≤ b`. -/
def IsMat (B ℓ : ℕ) (S : Matrix (Fin r) (Row r n) (ZMod Q)) (C : Ct Q r n ℓ)
    (M : Matrix (Fin r) (Fin r) ℤ) (b : ℤ) : Prop :=
  ∃ E : Matrix (Fin r) (Col r n ℓ) ℤ, (∀ i x, |E i x| ≤ b) ∧
    S * C = castM Q E + castM Q M * S * gadget B ℓ

/-- `[X; 0]` for an `r`-row block. -/
def top (X : Matrix (Fin r) (Col r n ℓ) (ZMod Q)) : Ct Q r n ℓ := fromRows X 0

/-- **Algorithm** ([HAO15, §3.1] `SecEnc`). `C = [S̄A + E; A] + [M S; 0] G`. -/
def secEnc (B ℓ : ℕ) (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (A : Matrix (Fin n) (Col r n ℓ) (ZMod Q)) (E : Matrix (Fin r) (Col r n ℓ) ℤ)
    (M : Matrix (Fin r) (Fin r) ℤ) : Ct Q r n ℓ :=
  fromRows (Sbar * A + castM Q E) A + top (castM Q M * key Sbar * gadget B ℓ)

/-- **Algorithm** ([HAO15, §3.1] `KeyGen`, public part). `B = [S̄A + E; A]` with `m` columns. -/
def pkB {m : ℕ} (Sbar : Matrix (Fin r) (Fin n) (ZMod Q)) (A : Matrix (Fin n) (Fin m) (ZMod Q))
    (E : Matrix (Fin r) (Fin m) ℤ) : Matrix (Row r n) (Fin m) (ZMod Q) :=
  fromRows (Sbar * A + castM Q E) A

/-- The unit matrix `M^{(i,j)}`. -/
def unitM (i j : Fin r) : Matrix (Fin r) (Fin r) ℤ := Matrix.single i j 1

/-- **Algorithm** ([HAO15, §3.1] `KeyGen`). `P^{(i,j)} = B R^{(i,j)} + [M^{(i,j)} S; 0] G`. -/
def pkP {m : ℕ} (B ℓ : ℕ) (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (Bm : Matrix (Row r n) (Fin m) (ZMod Q)) (R : Matrix (Fin m) (Col r n ℓ) (ZMod Q))
    (i j : Fin r) : Ct Q r n ℓ :=
  Bm * R + top (castM Q (unitM i j) * key Sbar * gadget B ℓ)

/-- **Algorithm** ([HAO15, §3.1] `PubEnc`). `C = B R + ∑_{M[i,j]=1} P^{(i,j)}`. -/
def pubEnc {m : ℕ} (Bm : Matrix (Row r n) (Fin m) (ZMod Q))
    (P : Fin r → Fin r → Ct Q r n ℓ) (R : Matrix (Fin m) (Col r n ℓ) (ZMod Q))
    (M : Matrix (Fin r) (Fin r) Bool) : Ct Q r n ℓ :=
  Bm * R + ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => M ij.1 ij.2 = true), P ij.1 ij.2

/-- **Algorithm** ([HAO15, §3.1]). `C₁ ⊕ C₂ = C₁ + C₂`. -/
def add (C₁ C₂ : Ct Q r n ℓ) : Ct Q r n ℓ := C₁ + C₂

/-- **Algorithm** ([HAO15, §3.1]). `C₁ ⊡ C₂ = C₁ G⁻¹(C₂)`. -/
def mult (B ℓ : ℕ) (C₁ C₂ : Ct Q r n ℓ) : Ct Q r n ℓ := C₁ * ginv B ℓ C₂

/-- **Algorithm** ([HAO15, §3.1] `Dec`). `M_{ij} = ⌊⟨s_i, c_{(j, l)}⟩⌉₂`, the column of the
`j`-th of the first `r` coordinates and digit `l` (the paper takes `l = ℓ − 1`). -/
def dec (B ℓ : ℕ) (S : Matrix (Fin r) (Row r n) (ZMod Q)) (l : Fin ℓ) (C : Ct Q r n ℓ) :
    Matrix (Fin r) (Fin r) Bool :=
  fun i j =>
    let x := (S * C) i (Sum.inl j, l)
    decide (dist0 (x - (B : ZMod Q) ^ (l : ℕ)) < dist0 x)

/-! ### Correctness -/

theorem key_mul_fromRows {κ : Type*} (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (X : Matrix (Fin r) κ (ZMod Q)) (Y : Matrix (Fin n) κ (ZMod Q)) :
    key Sbar * fromRows X Y = X - Sbar * Y := by
  rw [key, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem key_mul_top (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (X : Matrix (Fin r) (Col r n ℓ) (ZMod Q)) : key Sbar * top X = X := by
  rw [top, key_mul_fromRows, Matrix.mul_zero, sub_zero]

theorem key_mul_pkB {m : ℕ} (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (A : Matrix (Fin n) (Fin m) (ZMod Q)) (E : Matrix (Fin r) (Fin m) ℤ) :
    key Sbar * pkB Sbar A E = castM Q E := by
  rw [pkB, key_mul_fromRows]; abel

theorem IsMat.mono {S : Matrix (Fin r) (Row r n) (ZMod Q)} {C : Ct Q r n ℓ}
    {M : Matrix (Fin r) (Fin r) ℤ} {b b' : ℤ} (h : IsMat B ℓ S C M b) (hb : b ≤ b') :
    IsMat B ℓ S C M b' := by
  obtain ⟨E, hE, hv⟩ := h
  exact ⟨E, fun i x => (hE i x).trans hb, hv⟩

/-- **Theorem.** `M G` (in particular `G = I_r G`) encrypts `M` with noise `0`
([HAO15, §3.1, before Corollary 2]: "the fixed ciphertext `G` of the message `I_r`"). -/
theorem isMat_gadget (Sbar : Matrix (Fin r) (Fin n) (ZMod Q)) :
    IsMat B ℓ (key Sbar) (gadget B ℓ) 1 0 :=
  ⟨0, fun _ _ => by simp, by simp [castM]⟩

/-- **Theorem** ([HAO15, §3.1], correctness of `SecEnc`). -/
theorem IsMat.secEnc (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (A : Matrix (Fin n) (Col r n ℓ) (ZMod Q)) {E : Matrix (Fin r) (Col r n ℓ) ℤ} {b : ℤ}
    (hE : ∀ i x, |E i x| ≤ b) (M : Matrix (Fin r) (Fin r) ℤ) :
    IsMat B ℓ (key Sbar) (HAO.secEnc B ℓ Sbar A E M) M b := by
  refine ⟨E, hE, ?_⟩
  rw [HAO.secEnc, Matrix.mul_add, key_mul_fromRows, key_mul_top]
  abel

/-- Integer matrix product read in `ℤ_Q` (entries of the right factor in `[0, Q)`). -/
def mulZ {α κ ρ : Type*} [Fintype κ] (E : Matrix α κ ℤ) (X : Matrix κ ρ (ZMod Q)) :
    Matrix α ρ ℤ := fun a c => vecMulZ (E a) X c

theorem castM_mul [NeZero Q] {α κ ρ : Type*} [Fintype κ] (E : Matrix α κ ℤ)
    (X : Matrix κ ρ (ZMod Q)) : castM Q E * X = castM Q (mulZ E X) := by
  ext a c
  have := congrFun (FheSchemes.GSW.AP.cast_vecMul (E a) X) c
  simpa [Matrix.mul_apply, vecMul, dotProduct, mulZ] using this

theorem castM_mul_castM {α κ ρ : Type*} [Fintype κ] (M : Matrix α κ ℤ) (E : Matrix κ ρ ℤ) :
    castM Q M * castM Q E = castM Q (M * E) := by
  ext a c; simp [Matrix.mul_apply]

theorem castM_add {α κ : Type*} (E₁ E₂ : Matrix α κ ℤ) :
    castM Q (E₁ + E₂) = castM Q E₁ + castM Q E₂ := by
  ext a c; simp

/-- The largest row `ℓ₁` norm bound: `∑_k |M_{ik}| ≤ m` for every row `i`. -/
def RowL1Le {α κ : Type*} [Fintype κ] (M : Matrix α κ ℤ) (m : ℤ) : Prop :=
  ∀ i, ∑ k, |M i k| ≤ m

theorem abs_mul_apply_le {α κ ρ : Type*} [Fintype κ] {M : Matrix α κ ℤ} {m : ℤ}
    (hM : RowL1Le M m) {E : Matrix κ ρ ℤ} {b : ℤ} (hb : 0 ≤ b) (hE : ∀ k x, |E k x| ≤ b)
    (i : α) (x : ρ) : |(M * E) i x| ≤ m * b := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |M i k * E k x| ≤ ∑ k, |M i k| * b :=
        Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE k x) (abs_nonneg _)
    _ = (∑ k, |M i k|) * b := by rw [Finset.sum_mul]
    _ ≤ m * b := mul_le_mul_of_nonneg_right (hM i) hb

/-- **Theorem** ([HAO15, Lemma 5], addition). -/
theorem IsMat.add {S : Matrix (Fin r) (Row r n) (ZMod Q)} {C₁ C₂ : Ct Q r n ℓ}
    {M₁ M₂ : Matrix (Fin r) (Fin r) ℤ} {b₁ b₂ : ℤ} (h₁ : IsMat B ℓ S C₁ M₁ b₁)
    (h₂ : IsMat B ℓ S C₂ M₂ b₂) : IsMat B ℓ S (HAO.add C₁ C₂) (M₁ + M₂) (b₁ + b₂) := by
  obtain ⟨E₁, hE₁, hv₁⟩ := h₁
  obtain ⟨E₂, hE₂, hv₂⟩ := h₂
  refine ⟨E₁ + E₂, fun i x => (abs_add_le _ _).trans (add_le_add (hE₁ i x) (hE₂ i x)), ?_⟩
  rw [HAO.add, Matrix.mul_add, hv₁, hv₂, castM_add, castM_add, Matrix.add_mul, Matrix.add_mul]
  abel

variable [NeZero Q]

/-- **Theorem** ([HAO15, Lemma 5], multiplication; worst case). `C₁ ⊡ C₂` encrypts `M₁ M₂` with
noise `E₁ G⁻¹(C₂) + M₁ E₂`, bounded by `N(B−1)b₁ + m b₂` where `m` bounds the row `ℓ₁` norms
of `M₁`. -/
theorem IsMat.mult (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {S : Matrix (Fin r) (Row r n) (ZMod Q)} {C₁ C₂ : Ct Q r n ℓ}
    {M₁ M₂ : Matrix (Fin r) (Fin r) ℤ} {b₁ b₂ m : ℤ} (h₁ : IsMat B ℓ S C₁ M₁ b₁)
    (h₂ : IsMat B ℓ S C₂ M₂ b₂) (hM : RowL1Le M₁ m) (hb₂ : 0 ≤ b₂) :
    IsMat B ℓ S (HAO.mult B ℓ C₁ C₂) (M₁ * M₂)
      (((r + n) * ℓ : ℕ) * ((B : ℤ) - 1) * b₁ + m * b₂) := by
  obtain ⟨E₁, hE₁, hv₁⟩ := h₁
  obtain ⟨E₂, hE₂, hv₂⟩ := h₂
  set X := ginv B ℓ C₂
  refine ⟨mulZ E₁ X + M₁ * E₂, fun i x => ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul_apply_le hM hb₂ hE₂ i x))
    have := abs_vecMulZ_le (hE₁ i) (val_ginv_lt hB0 hBQ C₂) x
    simpa [mulZ, Fintype.card_sum, Nat.cast_mul, Nat.cast_add] using this
  · have hG : castM Q M₁ * S * gadget B ℓ * X = castM Q M₁ * (S * C₂) := by
      rw [Matrix.mul_assoc, gadget_mul_ginv hB, Matrix.mul_assoc]
    rw [HAO.mult, ← Matrix.mul_assoc, hv₁, Matrix.add_mul, castM_mul, hG, hv₂, Matrix.mul_add,
      castM_mul_castM, castM_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, castM_mul_castM]
    abel

theorem abs_sum_apply_le {ι α ρ : Type*} (F : Finset ι) (f : ι → Matrix α ρ ℤ) {c : ℤ}
    (hf : ∀ k ∈ F, ∀ i x, |f k i x| ≤ c) (i : α) (x : ρ) :
    |(∑ k ∈ F, f k) i x| ≤ F.card * c := by
  rw [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ F, |f k i x| ≤ ∑ _k ∈ F, c := Finset.sum_le_sum fun k hk => hf k hk i x
    _ = F.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

theorem sum_unitM_filter (M : Matrix (Fin r) (Fin r) Bool) :
    ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => M ij.1 ij.2 = true), unitM ij.1 ij.2 =
      M.map bitZ := by
  ext a c
  rw [Matrix.sum_apply, Finset.sum_filter]
  simp only [unitM, Matrix.single_apply]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp),
    Finset.sum_eq_single c (fun y _ hy => by simp [hy]) (by simp)]
  simp [bitZ]

/-- **Theorem** ([HAO15, §3.1], correctness of `PubEnc`, cf. the proof of Lemma 3). With binary
`R`, `R^{(i,j)}` and `‖E‖∞ ≤ b` in `B = [S̄A + E; A]`, `PubEnc_pk(M)` encrypts `M` with noise
`E (R + ∑ R^{(i,j)})`, of size at most `(1 + r²) m b`. -/
theorem IsMat.pubEnc {m : ℕ} (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (A : Matrix (Fin n) (Fin m) (ZMod Q)) {E : Matrix (Fin r) (Fin m) ℤ} {b : ℤ}
    (hE : ∀ i x, |E i x| ≤ b) (hb : 0 ≤ b)
    {R : Matrix (Fin m) (Col r n ℓ) (ZMod Q)} (hR : ∀ a c, (R a c).val < 2)
    {Rij : Fin r → Fin r → Matrix (Fin m) (Col r n ℓ) (ZMod Q)}
    (hRij : ∀ i j a c, (Rij i j a c).val < 2) (M : Matrix (Fin r) (Fin r) Bool) :
    IsMat B ℓ (key Sbar)
      (HAO.pubEnc (pkB Sbar A E) (fun i j => pkP B ℓ Sbar (pkB Sbar A E) (Rij i j) i j) R M)
      (M.map bitZ) ((1 + r * r) * m * b) := by
  set F := Finset.univ.filter (fun ij : Fin r × Fin r => M ij.1 ij.2 = true)
  have hmb : (0 : ℤ) ≤ m * b := mul_nonneg (by positivity) hb
  have hone : ∀ {X : Matrix (Fin m) (Col r n ℓ) (ZMod Q)}, (∀ a c, (X a c).val < 2) →
      ∀ i x, |mulZ E X i x| ≤ m * b := by
    intro X hX i x
    have := abs_vecMulZ_le (B := 2) (hE i) hX x
    simpa [mulZ] using this
  refine ⟨mulZ E R + ∑ ij ∈ F, mulZ E (Rij ij.1 ij.2), fun i x => ?_, ?_⟩
  · have h2 : |(∑ ij ∈ F, mulZ E (Rij ij.1 ij.2) : Matrix (Fin r) (Col r n ℓ) ℤ) i x| ≤
        r * r * (m * b) := by
      refine (abs_sum_apply_le F _ (fun ij _ => hone (hRij ij.1 ij.2)) i x).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hmb
      have : F.card ≤ r * r := (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have h1 := hone hR i x
    calc _ = |mulZ E R i x +
          (∑ ij ∈ F, mulZ E (Rij ij.1 ij.2) : Matrix (Fin r) (Col r n ℓ) ℤ) i x| := rfl
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by nlinarith
  · rw [HAO.pubEnc, Matrix.mul_add, ← Matrix.mul_assoc, key_mul_pkB, Matrix.mul_sum]
    simp only [pkP, Matrix.mul_add, ← Matrix.mul_assoc, key_mul_pkB, key_mul_top,
      Finset.sum_add_distrib]
    rw [castM_add, castM_mul, ← sum_unitM_filter M]
    have hs : ∀ (f : Fin r × Fin r → Matrix (Fin r) (Fin r) ℤ),
        castM Q (∑ ij ∈ F, f ij) = ∑ ij ∈ F, castM Q (f ij) := by
      intro f; ext a c; simp [Matrix.sum_apply]
    have hs' : castM Q (∑ ij ∈ F, mulZ E (Rij ij.1 ij.2)) =
        ∑ ij ∈ F, castM Q (mulZ E (Rij ij.1 ij.2)) := by
      ext a c; simp [Matrix.sum_apply]
    rw [hs, hs', Matrix.sum_mul, Matrix.sum_mul]
    simp only [castM_mul]
    abel

/-- **Theorem** ([HAO15, Lemma 3]). If `C` encrypts `M ∈ {0,1}^{r×r}` under `S = [I_r ‖ −S̄]`
with noise `‖E‖∞ < Q/8` and the gadget entry `v = B^l ∈ [Q/4, Q/2)`, `Dec_S(C) = M`. -/
theorem dec_eq_of_isMat (Sbar : Matrix (Fin r) (Fin n) (ZMod Q)) {C : Ct Q r n ℓ}
    {M : Matrix (Fin r) (Fin r) Bool} {b : ℤ} (h : IsMat B ℓ (key Sbar) C (M.map bitZ) b)
    (l : Fin ℓ) (hB0 : 0 < B) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (l : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (l : ℕ) < Q) (hb : 8 * b < Q) : dec B ℓ (key Sbar) l C = M := by
  obtain ⟨E, hE, hv⟩ := h
  ext i j
  have hSG : ∀ k, (key Sbar * (gadget B ℓ : Ct Q r n ℓ) :
      Matrix (Fin r) (Col r n ℓ) (ZMod Q)) k (Sum.inl j, l) =
      if k = j then (B : ZMod Q) ^ (l : ℕ) else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
    · by_cases hk : k = j <;> simp [key, gadget, hk]
    · intro y _ hy; simp [gadget, hy]
    · simp
  have hx : (key Sbar * C) i (Sum.inl j, l) =
      ((E i (Sum.inl j, l) + bitZ (M i j) * (B : ℤ) ^ (l : ℕ) : ℤ) : ZMod Q) := by
    rw [hv, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hSG, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [castM]
  have := decide_dist0_eq (Q := Q) (M i j) (hE i (Sum.inl j, l))
    (pow_pos (by exact_mod_cast hB0) _) hv1 hv2 hb
  simp only [dec, hx]
  simpa using this

end FheSchemes.GSW.HAO
