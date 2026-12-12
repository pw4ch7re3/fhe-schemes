/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.Decomp.Vec
import FheSchemes.Common.Centered

/-!
# The GSW variant of Alperin-Sheriff and Peikert  ([AP14, §3.1–3.3])

[AP14, §3.2]: a ciphertext is a rectangular matrix `C ∈ ℤ_Q^{n × nℓ}`, the secret key is
`s = (s̄, 1)` and `sᵗ C = eᵗ + μ · sᵗ G (mod Q)` with the gadget matrix
`G = gᵗ ⊗ I_n`, `g = (1, 2, …, 2^{ℓ−1})` ([AP14, eq. (3.1)]). Homomorphic multiplication is
`C₁ ⊡ C₂ = C₁ · G⁻¹(C₂)`.

Our choices (worst case): the paper's dimension `n` is our `n + 1` (so `s̄ ∈ ℤ_Q^n`); a base `B`
with `Q ≤ B^ℓ` replaces `2`; and `G⁻¹` is the deterministic base-`B` digit decomposition
(entries `< B`) instead of the randomized subgaussian `g⁻¹` of [AP14, Claim 3.1], so all
bounds are `ℓ∞` bounds; the subgaussian versions are left to the average-case layer.

* `gadget`, `vecMul_gadget` : `G`, `sᵗ G = Powersof2(s)`.
* `ginv`, `gadget_mul_ginv` : `G · G⁻¹(C) = C`.
* `enc`, `IsAP.enc` : [AP14, §3.2] `GSW.Enc`, `sᵗ C = eᵗ + μ sᵗ G`.
* `IsAP` : [AP14, Definitions 3.2–3.3] "designed to encrypt `μ` with error vector `e`" (with
  `‖e‖∞ ≤ E`).
* `IsAP.add`, `IsAP.mult` : [AP14, Lemma 3.5], error `e₁ + e₂` and `e₁ X + μ₁ e₂`
  (worst case `N(B−1)E₁ + |μ₁|E₂`, `N = (n+1)ℓ`).
* `dec`, `dec_eq_of_isAP` : [AP14, Claim 3.4]: for `μ ∈ {0, 1}` and the column whose gadget
  entry `v` lies in `[Q/4, Q/2)`, `|e| < Q/8` suffices.
-/

namespace FheSchemes.GSW.AP

open Matrix Decomp

variable {Q n B ℓ : ℕ}

/-- Columns of a ciphertext, `Fin (n+1) × Fin ℓ` (`nℓ` in the paper). -/
abbrev Col (n ℓ : ℕ) := Fin (n + 1) × Fin ℓ

/-- **Definition** ([AP14, eq. (3.1)]). `G = gᵗ ⊗ I`. -/
def gadget (B ℓ : ℕ) : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  fun i x => if i = x.1 then (B : ZMod Q) ^ (x.2 : ℕ) else 0

theorem vecMul_gadget (s : Fin (n + 1) → ZMod Q) :
    s ᵥ* gadget B ℓ = powersOf B ℓ s := by
  funext x
  simp only [vecMul, dotProduct, gadget, powersOf, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Definition** ([AP14, §3.1] `G⁻¹`, deterministic base-`B` digits). -/
def ginv (B ℓ : ℕ) (C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) :
    Matrix (Col n ℓ) (Col n ℓ) (ZMod Q) :=
  fun x c => (digitNat B (C x.1 c).val x.2 : ZMod Q)

theorem gadget_mul_ginv [NeZero Q] (hB : Q ≤ B ^ ℓ) (C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) :
    gadget B ℓ * ginv B ℓ C = C := by
  ext i c
  have h := congrFun (bitDecompInv_bitDecomp hB (fun i => C i c)) i
  simp only [bitDecompInv, bitDecomp] at h
  rw [← h, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gadget, ite_mul, zero_mul, ginv]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

theorem val_ginv_lt (hB0 : 0 < B) (hBQ : B ≤ Q) (C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q))
    (x c : Col n ℓ) : (ginv B ℓ C x c).val < B := by
  have h := digitNat_lt hB0 (C x.1 c).val x.2
  simp only [ginv]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le h hBQ)]
  exact h

/-- **Definition** ([AP14, §3.2] `GSW.Gen`). `s = (s̄, 1)`. -/
def apKey (sbar : Fin n → ZMod Q) : Fin (n + 1) → ZMod Q := Fin.snoc sbar 1

/-- **Definition** ([AP14, Definitions 3.2–3.3]). `C` encrypts `μ` under `s` with an error
vector `e`, `sᵗ C − μ sᵗ G = eᵗ`, `‖e‖∞ ≤ E`. -/
def IsAP (B ℓ : ℕ) (s : Fin (n + 1) → ZMod Q) (C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q))
    (μ : ℤ) (E : ℤ) : Prop :=
  ∃ e : Col n ℓ → ℤ, (∀ x, |e x| ≤ E) ∧
    s ᵥ* C = (fun x => (e x : ZMod Q)) + (μ : ZMod Q) • powersOf B ℓ s

/-- **Algorithm** ([AP14, §3.2] `GSW.Enc`). `C = [C̄; bᵗ] + μ G`, `bᵗ = eᵗ − s̄ᵗ C̄`. -/
def enc (B ℓ : ℕ) (sbar : Fin n → ZMod Q) (Cbar : Matrix (Fin n) (Col n ℓ) (ZMod Q))
    (e : Col n ℓ → ℤ) (μ : ℤ) : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  Matrix.of (Fin.snoc (α := fun _ => Col n ℓ → ZMod Q) Cbar
      (fun c => (e c : ZMod Q) - (sbar ᵥ* Cbar) c)) +
    (μ : ZMod Q) • gadget B ℓ

/-- **Algorithm** ([AP14, §3.2]). `C₁ ⊞ C₂ = C₁ + C₂`. -/
def add (C₁ C₂ : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) :
    Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) := C₁ + C₂

/-- **Algorithm** ([AP14, §3.2]). `C₁ ⊡ C₂ = C₁ · G⁻¹(C₂)`. -/
def mult (B ℓ : ℕ) (C₁ C₂ : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) :
    Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) := C₁ * ginv B ℓ C₂

/-- The distance `|[x]_Q|` from `0`. -/
def dist0 (x : ZMod Q) : ℕ := (centered x).natAbs

/-- **Algorithm** ([AP14, §3.2] `GSW.Dec`). With the column `(last, j)` whose gadget entry is
`v = B^j`: `1` iff `⟨s, c⟩` is closer to `v` than to `0`. -/
def dec (B ℓ : ℕ) (s : Fin (n + 1) → ZMod Q) (j : Fin ℓ)
    (C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) : Bool :=
  let x := (s ᵥ* C) (Fin.last n, j)
  decide (dist0 (x - (B : ZMod Q) ^ (j : ℕ)) < dist0 x)

/-! ### Correctness -/

/-- Integer vector times a matrix over `ℤ_Q` with entries read in `[0, Q)`. -/
def vecMulZ {κ ρ : Type*} [Fintype κ] (e : κ → ℤ) (X : Matrix κ ρ (ZMod Q)) : ρ → ℤ :=
  fun c => ∑ r, e r * ((X r c).val : ℤ)

theorem cast_vecMul [NeZero Q] {κ ρ : Type*} [Fintype κ] (e : κ → ℤ) (X : Matrix κ ρ (ZMod Q)) :
    (fun x => (e x : ZMod Q)) ᵥ* X = fun c => (vecMulZ e X c : ZMod Q) := by
  funext c
  simp only [vecMul, dotProduct, vecMulZ]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ZMod.natCast_zmod_val]

theorem abs_vecMulZ_le {κ ρ : Type*} [Fintype κ] {e : κ → ℤ} {E : ℤ} (he : ∀ x, |e x| ≤ E)
    {X : Matrix κ ρ (ZMod Q)} (hX : ∀ r c, (X r c).val < B) (c : ρ) :
    |vecMulZ e X c| ≤ Fintype.card κ * ((B : ℤ) - 1) * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r, |e r * ((X r c).val : ℤ)| ≤ ∑ _r : κ, ((B : ℤ) - 1) * E :=
        Finset.sum_le_sum fun r _ => by
          rw [abs_mul, Nat.abs_cast, mul_comm]
          have : ((X r c).val : ℤ) ≤ B - 1 := by have := hX r c; omega
          exact mul_le_mul this (he r) (abs_nonneg _) (by have := hX r c; omega)
    _ = _ := by simp; ring

theorem card_col : Fintype.card (Col n ℓ) = (n + 1) * ℓ := by simp [Col]

theorem IsAP.mono {s : Fin (n + 1) → ZMod Q} {C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {μ E E' : ℤ} (h : IsAP B ℓ s C μ E) (hE : E ≤ E') : IsAP B ℓ s C μ E' := by
  obtain ⟨e, he, hv⟩ := h
  exact ⟨e, fun x => (he x).trans hE, hv⟩

/-- **Theorem.** `μ G` encrypts `μ` with error `0` ([AP14, §3.3]). -/
theorem isAP_smul_gadget (s : Fin (n + 1) → ZMod Q) (μ : ℤ) :
    IsAP B ℓ s ((μ : ZMod Q) • gadget B ℓ) μ 0 :=
  ⟨0, fun _ => by simp, by rw [vecMul_smul, vecMul_gadget]; funext x; simp⟩

/-- **Theorem** ([AP14, §3.2]). `sᵗ C = eᵗ + μ sᵗ G` for a fresh encryption. -/
theorem IsAP.enc (sbar : Fin n → ZMod Q) (Cbar : Matrix (Fin n) (Col n ℓ) (ZMod Q))
    {e : Col n ℓ → ℤ} {E : ℤ} (he : ∀ x, |e x| ≤ E) (μ : ℤ) :
    IsAP B ℓ (apKey sbar) (AP.enc B ℓ sbar Cbar e μ) μ E := by
  refine ⟨e, he, ?_⟩
  rw [AP.enc, vecMul_add, vecMul_smul, vecMul_gadget]
  congr 1
  funext c
  simp only [vecMul, dotProduct, apKey, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    one_mul, Matrix.of_apply]
  simp [Fin.snoc]

variable [NeZero Q]

omit [NeZero Q] in
/-- **Theorem** ([AP14, Lemma 3.5], addition). -/
theorem IsAP.add {s : Fin (n + 1) → ZMod Q} {C₁ C₂ : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {μ₁ μ₂ E₁ E₂ : ℤ} (h₁ : IsAP B ℓ s C₁ μ₁ E₁) (h₂ : IsAP B ℓ s C₂ μ₂ E₂) :
    IsAP B ℓ s (AP.add C₁ C₂) (μ₁ + μ₂) (E₁ + E₂) := by
  obtain ⟨e₁, he₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂⟩ := h₂
  refine ⟨fun x => e₁ x + e₂ x, fun x => (abs_add_le _ _).trans (add_le_add (he₁ x) (he₂ x)), ?_⟩
  rw [AP.add, vecMul_add, hv₁, hv₂]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Theorem** ([AP14, Lemma 3.5], multiplication; worst case). `C₁ ⊡ C₂` has error
`e₁ X + μ₁ e₂`, `X = G⁻¹(C₂)`, bounded by `N(B−1)E₁ + |μ₁|E₂`. -/
theorem IsAP.mult (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q) {s : Fin (n + 1) → ZMod Q}
    {C₁ C₂ : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {μ₁ μ₂ E₁ E₂ : ℤ}
    (h₁ : IsAP B ℓ s C₁ μ₁ E₁) (h₂ : IsAP B ℓ s C₂ μ₂ E₂) :
    IsAP B ℓ s (AP.mult B ℓ C₁ C₂) (μ₁ * μ₂)
      (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * E₁ + |μ₁| * E₂) := by
  obtain ⟨e₁, he₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂⟩ := h₂
  set X := ginv B ℓ C₂
  have hG : powersOf B ℓ s ᵥ* X = s ᵥ* C₂ := by
    rw [← vecMul_gadget, vecMul_vecMul, gadget_mul_ginv hB]
  refine ⟨fun x => vecMulZ e₁ X x + μ₁ * e₂ x, fun x => ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have := abs_vecMulZ_le he₁ (val_ginv_lt hB0 hBQ C₂) x
      rwa [card_col] at this
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he₂ x) (abs_nonneg _)
  · rw [AP.mult, ← vecMul_vecMul, hv₁, add_vecMul, cast_vecMul, smul_vecMul, hG, hv₂]
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

omit [NeZero Q] in
/-- `|[y]_Q| ≥ min(|y|, Q − |y|)` for an integer `y`. -/
theorem dist0_intCast_ge (y : ℤ) :
    min |y| ((Q : ℤ) - |y|) ≤ (dist0 (y : ZMod Q) : ℤ) := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := Q) y
  unfold dist0
  rw [Int.natCast_natAbs, hk]
  rcases lt_trichotomy k 0 with h | h | h
  · have : k ≤ -1 := by omega
    have hQ : (0 : ℤ) ≤ Q := by positivity
    refine (min_le_right _ _).trans ?_
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rcases abs_cases (y + k * Q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> nlinarith
  · subst h; simp
  · have : 1 ≤ k := by omega
    have hQ : (0 : ℤ) ≤ Q := by positivity
    refine (min_le_right _ _).trans ?_
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rcases abs_cases (y + k * Q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> nlinarith

theorem dist0_intCast_le (y : ℤ) : (dist0 (y : ZMod Q) : ℤ) ≤ |y| := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := Q) y
  unfold dist0
  rw [Int.natCast_natAbs]
  have h1 := centered_mul_two_mem_Ioc (q := Q) (y : ZMod Q)
  rcases lt_trichotomy k 0 with h | h | h
  · rw [hk] at h1 ⊢
    obtain ⟨a, b⟩ := h1
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rcases abs_cases (y + k * Q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> nlinarith
  · subst h; simp [hk]
  · rw [hk] at h1 ⊢
    obtain ⟨a, b⟩ := h1
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
      rcases abs_cases (y + k * Q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> nlinarith

/-- The integer `0/1` of a bit. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- The decoding step of [AP14, Claim 3.4] on an integer phase `y + b·v`: if `|y| ≤ E`,
`8E < Q` and `v ∈ [Q/4, Q/2)`, then "closer to `v` than to `0`" recovers `b`. -/
theorem decide_dist0_eq {y v E : ℤ} (b : Bool) (hy : |y| ≤ E) (hv0 : 0 < v)
    (hv1 : (Q : ℤ) ≤ 4 * v) (hv2 : 2 * v < Q) (hE : 8 * E < Q) :
    decide (dist0 (((y + bitZ b * v : ℤ) : ZMod Q) - (v : ZMod Q)) <
      dist0 ((y + bitZ b * v : ℤ) : ZMod Q)) = b := by
  have hsub : (((y + bitZ b * v : ℤ) : ZMod Q) - (v : ZMod Q)) =
      ((y + bitZ b * v - v : ℤ) : ZMod Q) := by push_cast; ring
  rw [hsub]
  cases b
  · simp only [bitZ, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, decide_eq_false_iff_not,
      not_lt]
    have h1 := dist0_intCast_ge (Q := Q) (y - v)
    have h2 := dist0_intCast_le (Q := Q) y
    have : (dist0 (y : ZMod Q) : ℤ) ≤ dist0 ((y - v : ℤ) : ZMod Q) := by
      refine h2.trans (le_trans ?_ h1)
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (y - v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [le_min_iff] <;> constructor <;> linarith
    exact_mod_cast this
  · simp only [bitZ, ↓reduceIte, one_mul, add_sub_cancel_right, decide_eq_true_eq]
    have h1 := dist0_intCast_ge (Q := Q) (y + v)
    have h2 := dist0_intCast_le (Q := Q) y
    have : (dist0 (y : ZMod Q) : ℤ) < dist0 ((y + v : ℤ) : ZMod Q) := by
      refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ h1)
      rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (y + v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp only [lt_min_iff] <;> constructor <;> linarith
    exact_mod_cast this

/-- **Theorem** ([AP14, Claim 3.4]). If `C` encrypts a bit with error `< Q/8` and the gadget
entry `v = B^j` lies in `[Q/4, Q/2)`, `Dec` returns the bit. -/
theorem dec_eq_of_isAP {s : Fin (n + 1) → ZMod Q} (hs : s (Fin.last n) = 1)
    {C : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {b : Bool} {E : ℤ}
    (h : IsAP B ℓ s C (bitZ b) E) (j : Fin ℓ) (hB0 : 0 < B) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (j : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (j : ℕ) < Q) (hE : 8 * E < Q) : dec B ℓ s j C = b := by
  obtain ⟨e, he, hv⟩ := h
  have hx : (s ᵥ* C) (Fin.last n, j) =
      ((e (Fin.last n, j) + bitZ b * (B : ℤ) ^ (j : ℕ) : ℤ) : ZMod Q) := by
    rw [hv]; simp [powersOf, hs]
  have := decide_dist0_eq (Q := Q) b (he (Fin.last n, j)) (pow_pos (by exact_mod_cast hB0) _)
    hv1 hv2 hE
  simp only [dec, hx]
  simpa using this

end FheSchemes.GSW.AP
