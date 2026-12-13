/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.Bootstrapping.HEPerm

/-!
# Bootstrapping with polynomial error  ([AP14, §5.1–5.3])

The scheme to be bootstrapped has binary ciphertexts `c ∈ {0,1}^d`, a key `s ∈ ℤ_q^d` and
decryption `Dec_s(c) = f(⟨s, c⟩)` for some `f : ℤ_q → {0,1}` ([AP14, §5.1]). The modulus is
`q = ∏ r_i` and `φ_i : ℤ_q → ℤ_{r_i}` are the CRT components ([AP14, §5.2]); we only use that
the `φ_i` are additive and jointly injective (`hinj`), which the Chinese Remainder Theorem
gives for pairwise coprime `r_i` (`Common/CRTMaps`; the choice of `r_i` by [AP14, Lemma 2.2] is
`Common/MaxPrimePowers.ap14_modulus`).

* `bootGen`, `isInd_bootGen` : [AP14, §5.2] `BootGen`: `bk_{i,j}` encrypts `φ_i(s_j)` with
  `HEPerm` (entry-wise fresh GSW encryptions of the indicator vector).
* `innerProd` : [AP14, eq. (5.1)] `C_i = ⊡_{j : c_j = 1} C_{i,j} ⊡ J`.
* `chainMult`, `IsAP.chainMult` : [AP14, Corollary 3.6] (worst case): `C₁ ⊡ (⋯ (C_k ⊡ G))` on
  encryptions of bits has error `≤ ∑ N(B−1) E_i`.
* `bootstrap` : [AP14, eq. (5.2)] `C = ⊞_{x : f(x) = 1} (⊡_i Eq?(C_i, φ_i(x)) ⊡ G)`.
* `IsAP.bootstrap` : [AP14, Lemma 5.2] (the output is designed to encrypt `f(⟨s, c⟩)`) together
  with our worst-case counterpart of [AP14, Lemma 5.3]: error
  `≤ q · ∑_i N(B−1) · d · r_i · N(B−1) · E_bk`. The paper's subgaussian bound
  `O(s n ℓ √(r d q))` needs the randomized `G⁻¹`; ours is the `ℓ∞` bound for the
  deterministic digits.
* `dec_bootstrap` : with [AP14, Claim 3.4], the bootstrapped ciphertext decrypts to `f(⟨s, c⟩)`
  once `8 · error < Q`.
-/

namespace FheSchemes.GSW.AP

open Matrix Decomp

variable {Q n B ℓ : ℕ} [NeZero Q]

/-- **Algorithm** ([AP14, Corollary 3.6]). `C₁ ⊡ (C₂ ⊡ ⋯ (C_k ⊡ G))`. -/
def chainMult (B ℓ : ℕ) : {k : ℕ} → (Fin k → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)) →
    Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)
  | 0, _ => gadget B ℓ
  | _ + 1, c => AP.mult B ℓ (c 0) (chainMult B ℓ (Fin.tail c))

/-- **Theorem** ([AP14, Corollary 3.6]; worst case, our bound). -/
theorem IsAP.chainMult (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q) {s : Fin (n + 1) → ZMod Q} :
    ∀ {k : ℕ} {c : Fin k → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {b : Fin k → Bool}
      {E : Fin k → ℤ}, (∀ i, 0 ≤ E i) → (∀ i, IsAP B ℓ s (c i) (bitZ (b i)) (E i)) →
      IsAP B ℓ s (AP.chainMult B ℓ c) (bitZ (decide (∀ i, b i = true)))
        (∑ i, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * E i)
  | 0, c, b, E, _, _ => by
    simpa [AP.chainMult, bitZ] using isAP_smul_gadget (B := B) (ℓ := ℓ) s 1 |>.mono le_rfl
  | k + 1, c, b, E, hE, hc => by
    have ih := IsAP.chainMult hB hB0 hBQ (c := Fin.tail c) (b := Fin.tail b) (E := Fin.tail E)
      (fun i => hE i.succ) (fun i => hc i.succ)
    have h := IsAP.mult hB hB0 hBQ (hc 0) ih
    have hmsg : bitZ (b 0) * bitZ (decide (∀ i, Fin.tail b i = true)) =
        bitZ (decide (∀ i, b i = true)) := by
      have : (∀ i, b i = true) ↔ (b 0 = true ∧ ∀ i : Fin k, Fin.tail b i = true) := by
        constructor
        · intro h; exact ⟨h 0, fun i => h i.succ⟩
        · intro ⟨h0, h1⟩ i
          refine Fin.cases h0 (fun j => h1 j) i
      by_cases h0 : b 0 = true <;> by_cases h1 : ∀ i : Fin k, Fin.tail b i = true <;>
        simp [bitZ, this, h0, h1]
    rw [hmsg] at h
    refine h.mono ?_
    rw [Fin.sum_univ_succ]
    have hb : |bitZ (b 0)| ≤ 1 := by unfold bitZ; split_ifs <;> simp
    have hr : 0 ≤ ∑ i : Fin k, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Fin.tail E i := by
      have : (1 : ℤ) ≤ B := by exact_mod_cast hB0
      have h2 : (0 : ℤ) ≤ (B : ℤ) - 1 := by linarith
      exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) h2) (hE i.succ)
    have : |bitZ (b 0)| * (∑ i : Fin k, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Fin.tail E i) ≤
        ∑ i : Fin k, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * E i.succ := by
      simpa [Fin.tail] using mul_le_of_le_one_left hr hb
    linarith

omit [NeZero Q] in
/-- **Theorem.** Homomorphic sums over a finite set ([AP14, Lemma 3.5], addition). -/
theorem IsAP.sum {ι : Type*} {s : Fin (n + 1) → ZMod Q} (S : Finset ι)
    {C : ι → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)} {μ E : ι → ℤ}
    (h : ∀ x ∈ S, IsAP B ℓ s (C x) (μ x) (E x)) :
    IsAP B ℓ s (∑ x ∈ S, C x) (∑ x ∈ S, μ x) (∑ x ∈ S, E x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp, by funext c; simp [vecMul]⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact IsAP.add (h a (Finset.mem_insert_self a S))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

variable {q d t : ℕ} {r : Fin t → ℕ} [∀ i, NeZero (r i)]

/-- **Algorithm** ([AP14, §5.2] `BootGen`), with explicit coins: `bk_{i,j}` is the entry-wise
GSW encryption of the indicator vector of `φ_i(s_j) ∈ ℤ_{r_i}`. -/
def bootGen (B ℓ : ℕ) (φ : (i : Fin t) → ZMod q →+ ZMod (r i)) (sk : Fin d → ZMod q)
    (sbar : Fin n → ZMod Q)
    (Cbar : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin n) (Col n ℓ) (ZMod Q))
    (e : (i : Fin t) → Fin d → ZMod (r i) → Col n ℓ → ℤ) :
    (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  fun i j p => AP.enc B ℓ sbar (Cbar i j p) (e i j p) (bitZ (decide (p = φ i (sk j))))

omit [NeZero Q] [∀ i, NeZero (r i)] in
theorem isInd_bootGen (φ : (i : Fin t) → ZMod q →+ ZMod (r i)) (sk : Fin d → ZMod q)
    (sbar : Fin n → ZMod Q)
    (Cbar : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin n) (Col n ℓ) (ZMod Q))
    {e : (i : Fin t) → Fin d → ZMod (r i) → Col n ℓ → ℤ} {E : ℤ} (he : ∀ i j p x, |e i j p x| ≤ E)
    (i : Fin t) (j : Fin d) :
    IsInd B ℓ (apKey sbar) (bootGen B ℓ φ sk sbar Cbar e i j) (φ i (sk j)) E :=
  fun p => IsAP.enc sbar (Cbar i j p) (he i j p) _

/-- **Algorithm** ([AP14, eq. (5.1)]). `C_i = ⊡_{j : c_j = 1} bk_{i,j} ⊡ J`. -/
def innerProd (B ℓ : ℕ)
    (bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q))
    (c : Fin d → Bool) (i : Fin t) : ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  composeChain B ℓ c (bk i)

/-- **Algorithm** ([AP14, eq. (5.2)] `Bootstrap`). -/
def bootstrap (B ℓ : ℕ) (φ : (i : Fin t) → ZMod q →+ ZMod (r i)) (f : ZMod q → Bool)
    (bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q))
    (c : Fin d → Bool) [NeZero q] : Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q) :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = true),
    chainMult B ℓ (fun i => innerProd B ℓ bk c i (φ i x))

/-- The rounded inner product `⟨s, c⟩ = ∑_{j : c_j = 1} s_j` ([AP14, §5.2]). -/
def innerZ (sk : Fin d → ZMod q) (c : Fin d → Bool) : ZMod q := ∑ j, if c j then sk j else 0

/-- The error bound of `bootstrap` (worst case, our counterpart of [AP14, Lemma 5.3]). -/
def bootErr (n ℓ B q d : ℕ) (r : Fin t → ℕ) (Ebk : ℤ) : ℤ :=
  q * ∑ i, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) *
    (d * (r i * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ebk)))

/-- **Theorem** ([AP14, Lemma 5.2] and our worst-case [AP14, Lemma 5.3]). If `bk_{i,j}` encrypts
`φ_i(s_j)` with errors `≤ E_bk`, then `bootstrap` encrypts `f(⟨s, c⟩)` with error
`≤ bootErr`. -/
theorem IsAP.bootstrap [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {s : Fin (n + 1) → ZMod Q} (φ : (i : Fin t) → ZMod q →+ ZMod (r i))
    (hinj : ∀ v x : ZMod q, (∀ i, φ i v = φ i x) → v = x) (f : ZMod q → Bool)
    (sk : Fin d → ZMod q)
    {bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {Ebk : ℤ} (hEbk : 0 ≤ Ebk) (hbk : ∀ i j, IsInd B ℓ s (bk i j) (φ i (sk j)) Ebk)
    (c : Fin d → Bool) :
    IsAP B ℓ s (AP.bootstrap B ℓ φ f bk c) (bitZ (f (innerZ sk c))) (bootErr n ℓ B q d r Ebk) := by
  set v := innerZ sk c
  have hK : (0 : ℤ) ≤ ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB0
    exact mul_nonneg (by positivity) (by linarith)
  -- inner products
  have hC : ∀ i, IsInd B ℓ s (innerProd B ℓ bk c i) (φ i v)
      (d * (r i * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ebk))) := by
    intro i
    have h := IsInd.composeChain hB hB0 hBQ hEbk c (fun j => hbk i j)
    have hv : (∑ j, if c j then φ i (sk j) else 0) = φ i v := by
      simp only [v, innerZ, map_sum, apply_ite (φ i), map_zero]
    rwa [hv] at h
  -- one equality test per `x`
  have hx : ∀ x, IsAP B ℓ s (AP.chainMult B ℓ (fun i => innerProd B ℓ bk c i (φ i x)))
      (bitZ (decide (v = x))) (∑ i, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) *
        (d * (r i * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ebk)))) := by
    intro x
    have h := IsAP.chainMult hB hB0 hBQ (c := fun i => innerProd B ℓ bk c i (φ i x))
      (b := fun i => decide (φ i x = φ i v)) (E := fun i => d * (r i * (((n + 1) * ℓ : ℕ) *
        ((B : ℤ) - 1) * Ebk))) (fun i => by positivity) (fun i => hC i (φ i x))
    have hdec : decide (∀ i, decide (φ i x = φ i v) = true) = decide (v = x) := by
      by_cases hvx : v = x
      · simp [hvx]
      · have : ¬ ∀ i, φ i x = φ i v := fun h => hvx (hinj v x fun i => (h i).symm)
        simp [hvx, this]
    rwa [hdec] at h
  have hs := IsAP.sum (Finset.univ.filter (fun x => f x = true)) (fun x _ => hx x)
  have hmsg : ∑ x ∈ Finset.univ.filter (fun x => f x = true), bitZ (decide (v = x)) =
      bitZ (f v) := by
    by_cases hf : f v = true
    · rw [Finset.sum_eq_single v]
      · simp [bitZ, hf]
      · intro x _ hx; simp [bitZ, Ne.symm hx]
      · intro hv; simp [hf] at hv
    · rw [Finset.sum_eq_zero]
      · simp [bitZ, hf]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have : v ≠ x := fun h => hf (h ▸ hx)
        simp [bitZ, this]
  rw [hmsg, Finset.sum_const] at hs
  refine hs.mono ?_
  unfold bootErr
  have hcard : ((Finset.univ.filter (fun x : ZMod q => f x = true)).card : ℤ) ≤ q := by
    have := Finset.card_filter_le (Finset.univ : Finset (ZMod q)) (fun x => f x = true)
    rw [Finset.card_univ, ZMod.card] at this
    exact_mod_cast this
  have hnn : 0 ≤ ∑ i, ((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) *
      (d * (r i * (((n + 1) * ℓ : ℕ) * ((B : ℤ) - 1) * Ebk))) :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hnn

/-- **Theorem** ([AP14, Lemma 5.3] with [AP14, Claim 3.4]). The bootstrapped ciphertext decrypts
to `f(⟨s, c⟩)` when `8 · bootErr < Q` and the decryption column has gadget entry in
`[Q/4, Q/2)`. -/
theorem dec_bootstrap [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {s : Fin (n + 1) → ZMod Q} (hs : s (Fin.last n) = 1) (φ : (i : Fin t) → ZMod q →+ ZMod (r i))
    (hinj : ∀ v x : ZMod q, (∀ i, φ i v = φ i x) → v = x) (f : ZMod q → Bool)
    (sk : Fin d → ZMod q)
    {bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {Ebk : ℤ} (hEbk : 0 ≤ Ebk) (hbk : ∀ i j, IsInd B ℓ s (bk i j) (φ i (sk j)) Ebk)
    (c : Fin d → Bool) (j : Fin ℓ) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (j : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (j : ℕ) < Q) (hE : 8 * bootErr n ℓ B q d r Ebk < Q) :
    dec B ℓ s j (AP.bootstrap B ℓ φ f bk c) = f (innerZ sk c) :=
  dec_eq_of_isAP hs (IsAP.bootstrap hB hB0 hBQ φ hinj f sk hEbk hbk c) j hB0 hv1 hv2 hE

end FheSchemes.GSW.AP
