/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.Algorithms

/-!
# Correctness of GSW  ([GSW13, §3.1, §3.3, §3.4])

Throughout, `q ≤ B^ℓ` (so that `BitDecomp` is exact) and `0 < B ≤ q`; `N = (n+1)·ℓ`.

* `IsGSW.enc` : [GSW13, §3.1]: `C · v = μ · v + R · e`, error `≤ ‖e‖₁`.
* `dec_eq_of_isGSW` : [GSW13, §3.1] `Dec` returns `μ` when `2E < B^j` and
  `2(|μ| B^j + E) < q` (*our hypotheses*). The paper's condition `v_i ∈ (q/4, q/2]`,
  `|e| ≤ q/8` lets `μ v_i + e` wrap around modulo `q` for `μ = 1`, `v_i > 3q/8`, `e > 0`
  (then the centered value rounds to `−1`); for `B = 2` a row with `v_i ∈ (q/8, q/4]` and
  `|e| < q/16` always satisfies our hypotheses.
* `IsGSW.multConst`, `IsGSW.add`, `IsGSW.mult`, `IsGSW.nand` : [GSW13, §3.3], errors
  `N(B−1)E`, `E₁ + E₂`, `|μ₂| E₁ + N(B−1) E₂` (for `B = 2`: "at most a factor `N`", "`N + 1`").
* `NandCirc`, `IsGSW.evalCirc` : [GSW13, §3.3 "Circuits", §3.4]: a NAND circuit of depth `L`
  on `E`-bounded encryptions of bits gives error `≤ (N(B−1)+1)^L E`; `dec_evalCirc` decrypts it.
-/

namespace FheSchemes.GSW

open Matrix Decomp

variable {q n m B ℓ : ℕ} [NeZero q]

theorem flattenM_mulVec_eigen (hB : q ≤ B ^ ℓ) (C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q))
    (t : Fin n → ZMod q) : flattenM B ℓ C *ᵥ eigen B ℓ t = C *ᵥ eigen B ℓ t :=
  flattenM_mulVec_powers hB C _

/-- A flat matrix times an integer vector, computed in `ℤ`. -/
def mulZ {ρ κ : Type*} [Fintype κ] (C : Matrix ρ κ (ZMod q)) (e : κ → ℤ) : ρ → ℤ :=
  fun r => ∑ c, ((C r c).val : ℤ) * e c

theorem mulVec_cast {ρ κ : Type*} [Fintype κ] (C : Matrix ρ κ (ZMod q)) (e : κ → ℤ) :
    (C *ᵥ fun x => (e x : ZMod q)) = fun r => (mulZ C e r : ZMod q) := by
  funext r
  simp only [mulVec, dotProduct, mulZ]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem abs_mulZ_le {ρ κ : Type*} [Fintype κ] {C : Matrix ρ κ (ZMod q)}
    (hC : ∀ r c, (C r c).val < B) {e : κ → ℤ} {E : ℤ} (he : ∀ x, |e x| ≤ E) (r : ρ) :
    |mulZ C e r| ≤ Fintype.card κ * ((B : ℤ) - 1) * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c, |((C r c).val : ℤ) * e c| ≤ ∑ _c : κ, ((B : ℤ) - 1) * E :=
        Finset.sum_le_sum fun c _ => by
          rw [abs_mul, Nat.abs_cast]
          have : ((C r c).val : ℤ) ≤ B - 1 := by have := hC r c; omega
          exact mul_le_mul this (he c) (abs_nonneg _) (by have := hC r c; omega)
    _ = _ := by simp; ring

/-- The number of rows `N = (n+1)·ℓ`. -/
abbrev dimN (n ℓ : ℕ) : ℕ := (n + 1) * ℓ

theorem card_idx : Fintype.card (Idx n ℓ) = dimN n ℓ := by simp [Idx, dimN]

omit [NeZero q] in
theorem IsGSW.mono {t : Fin n → ZMod q} {C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ : ℤ}
    {E E' : ℤ} (h : IsGSW B ℓ t C μ E) (hE : E ≤ E') : IsGSW B ℓ t C μ E' := by
  obtain ⟨hf, e, he, hv⟩ := h
  exact ⟨hf, e, fun x => (he x).trans hE, hv⟩

omit [NeZero q] in
theorem IsGSW.E_nonneg {t : Fin n → ZMod q} {C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ E : ℤ}
    (h : IsGSW B ℓ t C μ E) (x : Idx n ℓ) : 0 ≤ E := by
  obtain ⟨_, e, he, _⟩ := h
  exact (abs_nonneg _).trans (he x)

/-! ### Encryption and decryption -/

omit [NeZero q] in
theorem publicKeyGen_mulVec (t : Fin n → ZMod q) (Bm : Matrix (Fin m) (Fin n) (ZMod q))
    (e : Fin m → ℤ) : publicKeyGen t Bm e *ᵥ gswKey t = fun r => (e r : ZMod q) := by
  funext r
  simp only [mulVec, dotProduct, publicKeyGen, gswKey, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Pi.neg_apply, mul_one, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NeZero q] in
theorem boolMat_mulVec_cast {ρ κ : Type*} [Fintype κ] (R : Matrix ρ κ Bool) (e : κ → ℤ) :
    (boolMat (q := q) R *ᵥ fun x => (e x : ZMod q)) =
      fun r => ((∑ c, if R r c then e c else 0 : ℤ) : ZMod q) := by
  funext r
  simp only [mulVec, dotProduct, boolMat]
  push_cast
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- **Theorem** ([GSW13, §3.1]). A fresh encryption: `C · v = μ · v + R · e`, error `≤ ‖e‖₁`. -/
theorem IsGSW.enc (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q) (t : Fin n → ZMod q)
    (Bm : Matrix (Fin m) (Fin n) (ZMod q)) (e : Fin m → ℤ) (μ : ℤ)
    (R : Matrix (Idx n ℓ) (Fin m) Bool) :
    IsGSW B ℓ t (GSW.enc B ℓ (publicKeyGen t Bm e) μ R) μ (∑ r, |e r|) := by
  refine ⟨fun r c => val_flatten_lt hB0 hBq _ _, fun x => ∑ c, if R x c then e c else 0,
    fun x => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs <;> simp
  · rw [GSW.enc, flattenM_mulVec_eigen hB, add_mulVec, smul_mulVec, one_mulVec, eigen,
      bitDecompM_mulVec_powers hB, ← mulVec_mulVec, publicKeyGen_mulVec, boolMat_mulVec_cast]

/-- **Theorem** ([GSW13, §3.1] `Dec`; our hypotheses, see the module docstring). -/
theorem dec_eq_of_isGSW {t : Fin n → ZMod q} {C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)}
    {μ E : ℤ} (h : IsGSW B ℓ t C μ E) (j : Fin ℓ) (hB0 : 0 < B)
    (hE : 2 * E < (B : ℤ) ^ (j : ℕ)) (hq : 2 * (|μ| * (B : ℤ) ^ (j : ℕ) + E) < q) :
    dec B ℓ t j C = μ := by
  obtain ⟨_, e, he, hv⟩ := h
  have hx : (C *ᵥ eigen B ℓ t) (0, j) = ((μ * (B : ℤ) ^ (j : ℕ) + e (0, j) : ℤ) : ZMod q) := by
    rw [hv]; simp [eigen_zero]
  have hsmall : 2 * |μ * (B : ℤ) ^ (j : ℕ) + e (0, j)| < q := by
    have h1 := abs_add_le (μ * (B : ℤ) ^ (j : ℕ)) (e (0, j))
    rw [abs_mul, abs_pow, Nat.abs_cast] at h1
    have := he (0, j)
    linarith
  have hc := centered_intCast_of_small hsmall
  unfold dec
  rw [hx, hc]
  have hBj : (0 : ℝ) < (B : ℝ) ^ (j : ℕ) := by positivity
  set y : ℝ := (((μ * (B : ℤ) ^ (j : ℕ) + e (0, j) : ℤ) : ℝ)) / (B : ℝ) ^ (j : ℕ)
  have hy : |y - μ| < 1 / 2 := by
    have : y - μ = (e (0, j) : ℝ) / (B : ℝ) ^ (j : ℕ) := by
      simp only [y]; push_cast; field_simp; ring
    rw [this, abs_div, abs_of_pos hBj, div_lt_iff₀ hBj]
    have h1 : (2 * |e (0, j)| : ℤ) < (B : ℤ) ^ (j : ℕ) := by linarith [he (0, j)]
    have h2 : (2 * |(e (0, j) : ℝ)|) < (B : ℝ) ^ (j : ℕ) := by exact_mod_cast h1
    linarith
  have hr := round_le y μ
  have h3 : |((round y : ℤ) : ℝ) - μ| < 1 := by
    have := abs_sub_le ((round y : ℤ) : ℝ) y μ
    rw [abs_sub_comm] at hr
    linarith
  have h4 : |round y - μ| < 1 := by exact_mod_cast h3
  rw [abs_lt] at h4
  omega

/-! ### Homomorphic operations -/

variable {t : Fin n → ZMod q}

/-- **Theorem** ([GSW13, §3.3] `Add`). -/
theorem IsGSW.add (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q)
    {C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ₁ μ₂ E₁ E₂ : ℤ}
    (h₁ : IsGSW B ℓ t C₁ μ₁ E₁) (h₂ : IsGSW B ℓ t C₂ μ₂ E₂) :
    IsGSW B ℓ t (GSW.add B ℓ C₁ C₂) (μ₁ + μ₂) (E₁ + E₂) := by
  obtain ⟨_, e₁, he₁, hv₁⟩ := h₁
  obtain ⟨_, e₂, he₂, hv₂⟩ := h₂
  refine ⟨fun r c => val_flatten_lt hB0 hBq _ _, fun x => e₁ x + e₂ x,
    fun x => (abs_add_le _ _).trans (add_le_add (he₁ x) (he₂ x)), ?_⟩
  rw [GSW.add, flattenM_mulVec_eigen hB, add_mulVec, hv₁, hv₂]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Theorem** ([GSW13, §3.3] `Mult`). Error `|μ₂| E₁ + N (B−1) E₂`. -/
theorem IsGSW.mult (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q)
    {C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ₁ μ₂ E₁ E₂ : ℤ}
    (h₁ : IsGSW B ℓ t C₁ μ₁ E₁) (h₂ : IsGSW B ℓ t C₂ μ₂ E₂) :
    IsGSW B ℓ t (GSW.mult B ℓ C₁ C₂) (μ₁ * μ₂) (|μ₂| * E₁ + dimN n ℓ * ((B : ℤ) - 1) * E₂) := by
  obtain ⟨hf₁, e₁, he₁, hv₁⟩ := h₁
  obtain ⟨_, e₂, he₂, hv₂⟩ := h₂
  refine ⟨fun r c => val_flatten_lt hB0 hBq _ _, fun x => μ₂ * e₁ x + mulZ C₁ e₂ x,
    fun x => ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he₁ x) (abs_nonneg _)
    · have := abs_mulZ_le hf₁ he₂ x
      rwa [card_idx] at this
  · rw [GSW.mult, flattenM_mulVec_eigen hB, ← mulVec_mulVec, hv₂, mulVec_add, mulVec_smul, hv₁,
      mulVec_cast]
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Theorem** ([GSW13, §3.3] `NAND`). Error `|μ₂| E₁ + N (B−1) E₂`. -/
theorem IsGSW.nand (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q)
    {C₁ C₂ : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ₁ μ₂ E₁ E₂ : ℤ}
    (h₁ : IsGSW B ℓ t C₁ μ₁ E₁) (h₂ : IsGSW B ℓ t C₂ μ₂ E₂) :
    IsGSW B ℓ t (GSW.nand B ℓ C₁ C₂) (1 - μ₁ * μ₂)
      (|μ₂| * E₁ + dimN n ℓ * ((B : ℤ) - 1) * E₂) := by
  obtain ⟨hf₁, e₁, he₁, hv₁⟩ := h₁
  obtain ⟨_, e₂, he₂, hv₂⟩ := h₂
  refine ⟨fun r c => val_flatten_lt hB0 hBq _ _, fun x => -(μ₂ * e₁ x + mulZ C₁ e₂ x),
    fun x => ?_, ?_⟩
  · rw [abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he₁ x) (abs_nonneg _)
    · have := abs_mulZ_le hf₁ he₂ x
      rwa [card_idx] at this
  · rw [GSW.nand, flattenM_mulVec_eigen hB, sub_mulVec, one_mulVec, ← mulVec_mulVec, hv₂,
      mulVec_add, mulVec_smul, hv₁, mulVec_cast]
    funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Theorem** ([GSW13, §3.3] `MultConst`). Error `N (B−1) E`, independent of `α`. -/
theorem IsGSW.multConst (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q) (α : ℤ)
    {C : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {μ E : ℤ} (h : IsGSW B ℓ t C μ E) :
    IsGSW B ℓ t (GSW.multConst B ℓ α C) (α * μ) (dimN n ℓ * ((B : ℤ) - 1) * E) := by
  obtain ⟨_, e, he, hv⟩ := h
  set M := flattenM B ℓ ((α : ZMod q) • (1 : Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)))
  have hMf : ∀ r c, (M r c).val < B := fun r c => val_flatten_lt hB0 hBq _ _
  have hMv : M *ᵥ eigen B ℓ t = (α : ZMod q) • eigen B ℓ t := by
    rw [flattenM_mulVec_eigen hB, smul_mulVec, one_mulVec]
  refine ⟨fun r c => val_flatten_lt hB0 hBq _ _, mulZ M e, fun x => ?_, ?_⟩
  · have := abs_mulZ_le hMf he x
    rwa [card_idx] at this
  · rw [GSW.multConst, flattenM_mulVec_eigen hB, ← mulVec_mulVec, hv, mulVec_add, mulVec_smul,
      hMv, mulVec_cast, smul_smul]
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M]; push_cast; ring

/-! ### NAND circuits -/

/-- A Boolean circuit of NAND gates over inputs indexed by `ι` ([GSW13, §3.3 "Circuits"]). -/
inductive NandCirc (ι : Type*) where
  | input : ι → NandCirc ι
  | nand : NandCirc ι → NandCirc ι → NandCirc ι

namespace NandCirc

variable {ι : Type*}

/-- Plain evaluation. -/
def eval (x : ι → Bool) : NandCirc ι → Bool
  | input i => x i
  | nand a b => !(eval x a && eval x b)

/-- NAND depth. -/
def depth : NandCirc ι → ℕ
  | input _ => 0
  | nand a b => max (depth a) (depth b) + 1

end NandCirc

/-- **Algorithm** ([GSW13, §3.3]). Homomorphic evaluation with `GSW.nand`. -/
def evalCirc {ι : Type*} (B ℓ : ℕ) (C : ι → Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)) :
    NandCirc ι → Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)
  | .input i => C i
  | .nand a b => GSW.nand B ℓ (evalCirc B ℓ C a) (evalCirc B ℓ C b)

/-- The integer `0/1` of a bit. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- **Theorem** ([GSW13, §3.3 "Circuits", §3.4]). A NAND circuit of depth `L` on encryptions of
bits with error `≤ E` outputs an encryption of its value with error `≤ (N(B−1)+1)^L E`. -/
theorem IsGSW.evalCirc (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q) {ι : Type*}
    {C : ι → Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {x : ι → Bool} {E : ℤ} (hE : 0 ≤ E)
    (hC : ∀ i, IsGSW B ℓ t (C i) (bitZ (x i)) E) (c : NandCirc ι) :
    IsGSW B ℓ t (GSW.evalCirc B ℓ C c) (bitZ (c.eval x))
      ((dimN n ℓ * ((B : ℤ) - 1) + 1) ^ c.depth * E) := by
  have hK : (0 : ℤ) ≤ dimN n ℓ * ((B : ℤ) - 1) := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB0
    positivity
  induction c with
  | input i => simpa [GSW.evalCirc, NandCirc.depth, NandCirc.eval] using hC i
  | nand a b iha ihb =>
    set K : ℤ := dimN n ℓ * ((B : ℤ) - 1) + 1
    have hK1 : 1 ≤ K := by linarith
    have hmon : ∀ d, d ≤ max a.depth b.depth → K ^ d * E ≤ K ^ max a.depth b.depth * E :=
      fun d hd => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hd) hE
    have ha := iha.mono (hmon _ (le_max_left _ _))
    have hb := ihb.mono (hmon _ (le_max_right _ _))
    have h := IsGSW.nand hB hB0 hBq ha hb
    have hmsg : 1 - bitZ (a.eval x) * bitZ (b.eval x) = bitZ ((NandCirc.nand a b).eval x) := by
      simp only [NandCirc.eval, bitZ]
      rcases Bool.eq_false_or_eq_true (a.eval x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (b.eval x) with h2 | h2 <;> simp [h1, h2]
    rw [hmsg] at h
    refine h.mono ?_
    have hμ : |bitZ (b.eval x)| ≤ 1 := by unfold bitZ; split_ifs <;> simp
    have hM : 0 ≤ K ^ max a.depth b.depth * E := by positivity
    simp only [NandCirc.depth, pow_succ]
    calc |bitZ (b.eval x)| * (K ^ max a.depth b.depth * E) +
          dimN n ℓ * ((B : ℤ) - 1) * (K ^ max a.depth b.depth * E)
        ≤ 1 * (K ^ max a.depth b.depth * E) +
          dimN n ℓ * ((B : ℤ) - 1) * (K ^ max a.depth b.depth * E) := by gcongr
      _ = K ^ max a.depth b.depth * K * E := by simp only [K]; ring

/-- **Theorem** ([GSW13, §3.4]: "as long as `q/B > 8(N+1)^L` … `Dec` will decrypt correctly";
our hypotheses as in `dec_eq_of_isGSW`). -/
theorem dec_evalCirc (hB : q ≤ B ^ ℓ) (hB0 : 0 < B) (hBq : B ≤ q) {ι : Type*}
    {C : ι → Matrix (Idx n ℓ) (Idx n ℓ) (ZMod q)} {x : ι → Bool} {E : ℤ} (hE : 0 ≤ E)
    (hC : ∀ i, IsGSW B ℓ t (C i) (bitZ (x i)) E) (c : NandCirc ι) (j : Fin ℓ)
    (h1 : 2 * ((dimN n ℓ * ((B : ℤ) - 1) + 1) ^ c.depth * E) < (B : ℤ) ^ (j : ℕ))
    (h2 : 2 * ((B : ℤ) ^ (j : ℕ) + (dimN n ℓ * ((B : ℤ) - 1) + 1) ^ c.depth * E) < q) :
    dec B ℓ t j (GSW.evalCirc B ℓ C c) = bitZ (c.eval x) := by
  refine dec_eq_of_isGSW (IsGSW.evalCirc hB hB0 hBq hE hC c) j hB0 h1 ?_
  have : |bitZ (c.eval x)| ≤ 1 := by unfold bitZ; split_ifs <;> simp
  have hBj : (0 : ℤ) ≤ (B : ℤ) ^ (j : ℕ) := by positivity
  nlinarith

end FheSchemes.GSW
