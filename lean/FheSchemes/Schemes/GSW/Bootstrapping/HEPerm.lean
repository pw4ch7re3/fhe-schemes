/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.AP.Defs

/-!
# Homomorphic encryption for cyclic groups `ℤ_r ⊆ S_r`  ([AP14, §4.1–4.3])

[AP14, §4.3] ("Optimized `ℤ_r` embeddings"): an element `x ∈ ℤ_r` embedded in `S_r` is
represented by its indicator vector `p ∈ {0,1}^r` and encrypted entry-wise with GSW; the
composition of `x` and `y` is the matrix-vector product `P_x · q` (the rows of `P_x` are cyclic
rotations of `p`), computed homomorphically with `⊡` and `⊞` as in [AP14, eq. (4.1)]; the
equality test `Eq?(C, x)` just returns the entry at position `x`.

* `IsInd` : `c : ℤ_r → C` encrypts the indicator vector of `x` with errors `≤ E`.
* `compose`, `IsInd.compose` : [AP14, Lemma 4.1] (worst case, our bound): `c_i = ⊞_l a_{i−l} ⊡ b_l`
  encrypts `x + y` with error `≤ r · N(B−1) E_a + E_b` (the error of `b` passes through
  unchanged, `Pπ · Eσ`, since exactly one `a_{i−l}` encrypts `1`).
* `ident`, `isInd_ident` : the zero-error encryption `J` of the identity (`0 ∈ ℤ_r`).
* `composeChain`, `IsInd.composeChain` : [AP14, Corollary 4.2] (worst case): the right-associative
  chain `C₁ ⊡ (C₂ ⊡ ⋯ (C_k ⊡ J))` over the selected `j` encrypts `∑ x_j` with error
  `≤ k · r · N(B−1) E`.
-/

namespace FheSchemes.GSW.AP

open Matrix Decomp

variable {Q n B ℓ r : ℕ} [NeZero Q] [NeZero r]

/-- **Definition** ([AP14, §4.1, §4.3]). `c` encrypts the indicator vector of `x ∈ ℤ_r`. -/
def IsInd (B ℓ : ℕ) (s : Fin (n + 1) → ZMod Q) (c : ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q))
    (x : ZMod r) (E : ℤ) : Prop :=
  ∀ i, IsAP B ℓ s (c i) (bitZ (decide (i = x))) E

/-- **Algorithm** ([AP14, eq. (4.1)], cyclic case). `c_i = ⊞_l a_{i−l} ⊡ b_l`. -/
def compose (B ℓ : ℕ) (a b : ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) :
    ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  fun i => ∑ l, AP.mult B ℓ (a (i - l)) (b l)

/-- **Definition** ([AP14, §4.1] `J`). The zero-error encryption of `0 ∈ ℤ_r`. -/
def ident (B ℓ : ℕ) : ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  fun i => ((bitZ (decide (i = 0)) : ℤ) : ZMod Q) • gadget B ℓ

omit [NeZero Q] [NeZero r] in
theorem isInd_ident (s : Fin (n + 1) → ZMod Q) : IsInd B ℓ s (ident (r := r) B ℓ) 0 0 :=
  fun _ => isAP_smul_gadget s _

omit [NeZero Q] [NeZero r] in
theorem vecMul_sum {ι κ ρ : Type*} [Fintype κ] (s : κ → ZMod Q) (M : ι → Matrix κ ρ (ZMod Q))
    (S : Finset ι) : s ᵥ* (∑ l ∈ S, M l) = ∑ l ∈ S, s ᵥ* M l := by
  funext c
  simp only [vecMul, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [NeZero Q] in
theorem sum_bitZ_sub_smul {M : Type*} [AddCommGroup M] (i x : ZMod r) (g : ZMod r → M) :
    ∑ l, bitZ (decide (i - l = x)) • g l = g (i - x) := by
  rw [Finset.sum_eq_single (i - x)]
  · simp [bitZ]
  · intro l _ hl
    have : i - l ≠ x := fun h => hl (by rw [← h]; ring)
    simp [bitZ, this]
  · simp

/-- **Theorem** ([AP14, Lemma 4.1], cyclic case; worst case, our bound). -/
theorem IsInd.compose (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q) {s : Fin (n + 1) → ZMod Q}
    {a b : ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {x y : ZMod r} {Ea Eb : ℤ}
    (ha : IsInd B ℓ s a x Ea) (hb : IsInd B ℓ s b y Eb) :
    IsInd B ℓ s (AP.compose B ℓ a b) (x + y)
      (r * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ea) + Eb) := by
  choose ea hea hva using ha
  choose eb heb hvb using hb
  intro i
  refine ⟨fun c => ∑ l, vecMulZ (ea (i - l)) (ginv B ℓ (b l)) c + eb (i - x) c, fun c => ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ (heb _ c))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |vecMulZ (ea (i - l)) (ginv B ℓ (b l)) c|
        ≤ ∑ _l : ZMod r, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ea :=
          Finset.sum_le_sum fun l _ => by
            have := abs_vecMulZ_le (hea (i - l)) (val_ginv_lt hB0 hBQ (b l)) c
            rwa [card_col] at this
      _ = _ := by simp [ZMod.card]
  · have hG : ∀ l, powersOf B ℓ s ᵥ* ginv B ℓ (b l) = s ᵥ* b l := fun l => by
      rw [← vecMul_gadget, vecMul_vecMul, gadget_mul_ginv hB]
    have hterm : ∀ l, s ᵥ* AP.mult B ℓ (a (i - l)) (b l) =
        (fun c => (vecMulZ (ea (i - l)) (ginv B ℓ (b l)) c : ZMod Q)) +
          bitZ (decide (i - l = x)) • (fun c => (eb l c : ZMod Q)) +
          (bitZ (decide (i - l = x)) * bitZ (decide (l = y))) • powersOf B ℓ s := by
      intro l
      rw [AP.mult, ← vecMul_vecMul, hva, add_vecMul, cast_vecMul, smul_vecMul, hG, hvb]
      funext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]
      push_cast; ring
    rw [AP.compose, vecMul_sum, Finset.sum_congr rfl fun l _ => hterm l,
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_bitZ_sub_smul]
    have hmsg : ∑ l, (bitZ (decide (i - l = x)) * bitZ (decide (l = y))) • powersOf B ℓ s =
        bitZ (decide (i = x + y)) • powersOf B ℓ s := by
      rw [← Finset.sum_smul]
      congr 1
      rw [Finset.sum_eq_single (i - x)]
      · simp only [sub_sub_cancel, decide_true, bitZ, ↓reduceIte, one_mul]
        by_cases h : i = x + y
        · have : i - x = y := by rw [h]; ring
          simp [h]
        · have : i - x ≠ y := fun h' => h (by rw [← h']; ring)
          simp [h, this]
      · intro l _ hl
        have : i - l ≠ x := fun h => hl (by rw [← h]; ring)
        simp [bitZ, this]
      · simp
    rw [hmsg]
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply]
    push_cast; ring

/-- **Algorithm** ([AP14, eq. (5.1)]). The right-associative chain `⊡_{j : sel_j} a_j ⊡ J`. -/
def composeChain (B ℓ : ℕ) : {d : ℕ} → (Fin d → Bool) →
    (Fin d → ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) →
    ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)
  | 0, _, _ => ident B ℓ
  | _ + 1, sel, a =>
    if sel 0 then AP.compose B ℓ (a 0) (composeChain B ℓ (Fin.tail sel) (Fin.tail a))
    else composeChain B ℓ (Fin.tail sel) (Fin.tail a)

/-- **Theorem** ([AP14, Corollary 4.2], cyclic case; worst case, our bound). The chain over the
selected `j` encrypts `∑_{j : sel_j} x_j` with error `≤ d · r · N(B−1) E`. -/
theorem IsInd.composeChain (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q) {s : Fin (n + 1) → ZMod Q}
    {E : ℤ} (hE : 0 ≤ E) : ∀ {d : ℕ} (sel : Fin d → Bool)
    {a : Fin d → ZMod r → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {x : Fin d → ZMod r},
    (∀ j, IsInd B ℓ s (a j) (x j) E) →
    IsInd B ℓ s (AP.composeChain B ℓ sel a) (∑ j, if sel j then x j else 0)
      (d * (r * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * E)))
  | 0, sel, a, x, _ => by
    intro i
    simpa [AP.composeChain] using isInd_ident (r := r) (B := B) (ℓ := ℓ) s i
  | d + 1, sel, a, x, ha => by
    have ih := IsInd.composeChain hB hB0 hBQ hE (Fin.tail sel) (a := Fin.tail a) (x := Fin.tail x)
      (fun j => ha j.succ)
    have hK : (0 : ℤ) ≤ r * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * E) := by
      have : (1 : ℤ) ≤ B := by exact_mod_cast hB0
      have : (0 : ℤ) ≤ (B : ℤ) - 1 := by linarith
      positivity
    have hsum : (∑ j : Fin (d + 1), if sel j then x j else 0) =
        (if sel 0 then x 0 else 0) + ∑ j : Fin d, if Fin.tail sel j then Fin.tail x j else 0 := by
      rw [Fin.sum_univ_succ]; rfl
    rw [hsum]
    unfold AP.composeChain
    by_cases h0 : sel 0
    · simp only [h0, ↓reduceIte]
      intro i
      refine ((IsInd.compose hB hB0 hBQ (ha 0) ih) i).mono ?_
      push_cast at hK ⊢; nlinarith
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, zero_add]
      intro i
      refine (ih i).mono ?_
      push_cast at hK ⊢; nlinarith

end FheSchemes.GSW.AP
