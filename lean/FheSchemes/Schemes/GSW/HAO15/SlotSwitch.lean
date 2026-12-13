/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.HAO15.Defs
import Mathlib.Data.Matrix.PEquiv

/-!
# Chains of multiplications and plaintext-slot switching  ([HAO15, Corollary 2, §3.2])

* `chainOn`, `IsMat.chainOn` : [HAO15, Corollary 2] (worst case): for ciphertexts `C_i` of
  messages `M_i` whose rows have `ℓ₁` norm `≤ 1` (the worst-case form of the paper's
  `‖(M_i E)ᵗ‖₂ ≤ ‖Eᵗ‖₂`), `C₁ ⊡ (C₂ ⊡ ⋯ (C_k ⊡ C₀))` encrypts `M₁ ⋯ M_k M₀` with noise
  `N(B−1) ∑ b_i + b₀`. `chain` is the paper's case `C₀ = G` (message `I_r`, noise `0`).
* `permM` : the permutation matrix `Σ` of `σ` ([HAO15, §3.2]); `permM σ.symm = Σᵗ`.
* `switchKeyGen`, `slotSwitch`, `IsMat.slotSwitch` : [HAO15, §3.2] `SwitchKeyGen`,
  `SlotSwitch_ssk(C) = W_σ ⊡ (C ⊡ (W_{σ⁻¹} ⊡ G))`, which encrypts `Σ M Σᵗ`, i.e. `M` with rows and
  columns permuted by `σ`; on a diagonal message `diag(v)` it gives `diag(v ∘ σ)`.
-/

namespace FheSchemes.GSW.HAO

open Matrix

variable {Q B ℓ r n : ℕ} [NeZero Q]

/-- The worst-case expansion factor `N(B − 1)` of one `⊡`, `N = (r + n)ℓ`. -/
def expF (r n ℓ B : ℕ) : ℤ := ((r + n) * ℓ : ℕ) * ((B : ℤ) - 1)

theorem expF_nonneg (hB0 : 0 < B) : 0 ≤ expF r n ℓ B := by
  unfold expF
  have : (1 : ℤ) ≤ B := by exact_mod_cast hB0
  exact mul_nonneg (by positivity) (by linarith)

/-- **Algorithm** ([HAO15, Corollary 2]). `C₁ ⊡ (C₂ ⊡ ⋯ (C_k ⊡ C₀))`. -/
def chainOn (B ℓ : ℕ) (C₀ : Ct Q r n ℓ) : List (Ct Q r n ℓ) → Ct Q r n ℓ
  | [] => C₀
  | C :: Cs => HAO.mult B ℓ C (chainOn B ℓ C₀ Cs)

/-- **Algorithm** ([HAO15, Corollary 2]). `⊡_{i} C_i ⊡ G`. -/
def chain (B ℓ : ℕ) (Cs : List (Ct Q r n ℓ)) : Ct Q r n ℓ := chainOn B ℓ (gadget B ℓ) Cs

omit [NeZero Q] in
/-- `G` encrypts `I_r` with noise `0` under any key. -/
theorem isMat_gadget' (S : Matrix (Fin r) (Row r n) (ZMod Q)) :
    IsMat B ℓ S (gadget B ℓ) 1 0 :=
  ⟨0, fun _ _ => by simp, by simp [castM]⟩

/-- **Theorem** ([HAO15, Corollary 2]; worst case). -/
theorem IsMat.chainOn (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {S : Matrix (Fin r) (Row r n) (ZMod Q)} {C₀ : Ct Q r n ℓ} {M₀ : Matrix (Fin r) (Fin r) ℤ}
    {b₀ : ℤ} (h₀ : IsMat B ℓ S C₀ M₀ b₀) (hb₀ : 0 ≤ b₀) :
    ∀ (L : List (Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ)),
      (∀ p ∈ L, IsMat B ℓ S p.1 p.2.1 p.2.2 ∧ RowL1Le p.2.1 1 ∧ 0 ≤ p.2.2) →
      IsMat B ℓ S (HAO.chainOn B ℓ C₀ (L.map Prod.fst)) ((L.map fun p => p.2.1).prod * M₀)
        (expF r n ℓ B * (L.map fun p => p.2.2).sum + b₀)
  | [], _ => by simpa [HAO.chainOn] using h₀
  | p :: L, hL => by
    have ih := IsMat.chainOn hB hB0 hBQ h₀ hb₀ L (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    obtain ⟨hp, hpM, hpb⟩ := hL p (List.mem_cons_self ..)
    have hsum : 0 ≤ (L.map fun p => p.2.2).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact (hL q (List.mem_cons_of_mem _ hq)).2.2)
    have hb : 0 ≤ expF r n ℓ B * (L.map fun p => p.2.2).sum + b₀ :=
      add_nonneg (mul_nonneg (expF_nonneg hB0) hsum) hb₀
    have h := IsMat.mult hB hB0 hBQ hp ih hpM hb
    have heq : ((r + n) * ℓ : ℕ) * ((B : ℤ) - 1) * p.2.2 +
        1 * (expF r n ℓ B * (L.map fun p => p.2.2).sum + b₀) =
        expF r n ℓ B * (p.2.2 + (L.map fun p => p.2.2).sum) + b₀ := by
      simp only [expF]; ring
    rw [heq] at h
    simpa [HAO.chainOn, Matrix.mul_assoc] using h

/-- **Theorem** ([HAO15, Corollary 2], `C₀ = G`). -/
theorem IsMat.chain (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {S : Matrix (Fin r) (Row r n) (ZMod Q)}
    (L : List (Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ))
    (hL : ∀ p ∈ L, IsMat B ℓ S p.1 p.2.1 p.2.2 ∧ RowL1Le p.2.1 1 ∧ 0 ≤ p.2.2) :
    IsMat B ℓ S (HAO.chain B ℓ (L.map Prod.fst)) (L.map fun p => p.2.1).prod
      (expF r n ℓ B * (L.map fun p => p.2.2).sum) := by
  simpa [HAO.chain] using IsMat.chainOn hB hB0 hBQ (isMat_gadget' S) le_rfl L hL

/-! ### Plaintext-slot switching -/

/-- **Definition** ([HAO15, §3.2]). The permutation matrix `Σ` of `σ`. -/
def permM (σ : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) ℤ := σ.toPEquiv.toMatrix

theorem permM_symm (σ : Equiv.Perm (Fin r)) : permM σ.symm = (permM σ)ᵀ := by
  rw [permM, permM, ← PEquiv.toMatrix_symm, Equiv.toPEquiv_symm]

theorem rowL1Le_permM (σ : Equiv.Perm (Fin r)) : RowL1Le (permM σ) 1 := by
  intro i
  simp [permM, PEquiv.toMatrix_apply, apply_ite]

theorem rowL1Le_diagonal {v : Fin r → ℤ} (hv : ∀ k, |v k| ≤ 1) : RowL1Le (diagonal v) 1 := by
  intro i
  simp only [diagonal_apply, apply_ite, abs_zero]
  simpa using hv i

theorem permM_mul_mul_permM (σ : Equiv.Perm (Fin r)) (M : Matrix (Fin r) (Fin r) ℤ) :
    permM σ * M * permM σ.symm = M.submatrix σ σ := by
  rw [permM, permM, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

/-- **Algorithm** ([HAO15, §3.2] `SwitchKeyGen`). `W_σ = SecEnc(Σ)`, `W_{σ⁻¹} = SecEnc(Σᵗ)`. -/
def switchKeyGen (B ℓ : ℕ) (Sbar : Matrix (Fin r) (Fin n) (ZMod Q)) (σ : Equiv.Perm (Fin r))
    (A A' : Matrix (Fin n) (Col r n ℓ) (ZMod Q)) (E E' : Matrix (Fin r) (Col r n ℓ) ℤ) :
    Ct Q r n ℓ × Ct Q r n ℓ :=
  (secEnc B ℓ Sbar A E (permM σ), secEnc B ℓ Sbar A' E' (permM σ.symm))

/-- **Algorithm** ([HAO15, §3.2] `SlotSwitch`). `W_σ ⊡ (C ⊡ (W_{σ⁻¹} ⊡ G))`. -/
def slotSwitch (B ℓ : ℕ) (ssk : Ct Q r n ℓ × Ct Q r n ℓ) (C : Ct Q r n ℓ) : Ct Q r n ℓ :=
  HAO.chain B ℓ [ssk.1, C, ssk.2]

/-- A switch key for `σ` with noise `≤ b`. -/
def IsSwitchKey (B ℓ : ℕ) (S : Matrix (Fin r) (Row r n) (ZMod Q)) (σ : Equiv.Perm (Fin r))
    (ssk : Ct Q r n ℓ × Ct Q r n ℓ) (b : ℤ) : Prop :=
  IsMat B ℓ S ssk.1 (permM σ) b ∧ IsMat B ℓ S ssk.2 (permM σ.symm) b

omit [NeZero Q] in
theorem isSwitchKey_switchKeyGen (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (σ : Equiv.Perm (Fin r)) (A A' : Matrix (Fin n) (Col r n ℓ) (ZMod Q))
    {E E' : Matrix (Fin r) (Col r n ℓ) ℤ} {b : ℤ} (hE : ∀ i x, |E i x| ≤ b)
    (hE' : ∀ i x, |E' i x| ≤ b) :
    IsSwitchKey B ℓ (key Sbar) σ (switchKeyGen B ℓ Sbar σ A A' E E') b :=
  ⟨IsMat.secEnc Sbar A hE _, IsMat.secEnc Sbar A' hE' _⟩

/-- **Theorem** ([HAO15, §3.2], correctness of `SlotSwitch`; worst case). If `C` encrypts `M`
(rows of `ℓ₁` norm `≤ 1`) with noise `≤ b_C`, then `SlotSwitch(C)` encrypts `Σ M Σᵗ` with noise
`≤ N(B−1)(2 b_W + b_C)`. -/
theorem IsMat.slotSwitch (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {S : Matrix (Fin r) (Row r n) (ZMod Q)} {σ : Equiv.Perm (Fin r)}
    {ssk : Ct Q r n ℓ × Ct Q r n ℓ} {bW : ℤ} (hW : IsSwitchKey B ℓ S σ ssk bW) (hbW : 0 ≤ bW)
    {C : Ct Q r n ℓ} {M : Matrix (Fin r) (Fin r) ℤ} {bC : ℤ} (hC : IsMat B ℓ S C M bC)
    (hM : RowL1Le M 1) (hbC : 0 ≤ bC) :
    IsMat B ℓ S (HAO.slotSwitch B ℓ ssk C) (M.submatrix σ σ)
      (expF r n ℓ B * (2 * bW + bC)) := by
  have h := IsMat.chain hB hB0 hBQ [(ssk.1, permM σ, bW), (C, M, bC), (ssk.2, permM σ.symm, bW)]
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨hW.1, rowL1Le_permM σ, hbW⟩
      · exact ⟨hC, hM, hbC⟩
      · exact ⟨hW.2, rowL1Le_permM σ.symm, hbW⟩)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    List.sum_cons, List.sum_nil, add_zero] at h
  rw [← Matrix.mul_assoc, permM_mul_mul_permM] at h
  exact h.mono (le_of_eq (by ring))

theorem diagonal_submatrix (v : Fin r → ℤ) (σ : Equiv.Perm (Fin r)) :
    (diagonal v).submatrix σ σ = diagonal (v ∘ σ) :=
  submatrix_diagonal_equiv v σ

end FheSchemes.GSW.HAO
