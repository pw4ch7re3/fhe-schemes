/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GSW.HAO15.SlotSwitch
import FheSchemes.Schemes.GSW.Bootstrapping.AP14

/-!
# Optimized bootstrapping with matrix GSW  ([HAO15, §4])

The setting is that of [AP14, §5] (`GSW/Bootstrapping/AP14`): binary ciphertexts `c ∈ {0,1}^d`,
a key `s ∈ ℤ_q^d`, decryption `f(⟨s, c⟩)` ([HAO15, §4.1, footnote 2]: any `f : ℤ_q → {0,1}`),
`q = ∏ r_i` with CRT maps `φ_i : ℤ_q → ℤ_{r_i}` (we use that they are additive and jointly
injective, `hinj`). [HAO15, §4.1] represents `φ_i(x)` by an indicator vector in the `r` plaintext
slots, packed on the diagonal of one matrix GSW ciphertext, and adds `φ_i(s_j)` by a slot
switch (a cyclic shift of the slots).

Formalization of the slots: `e i : ℤ_{r_i} ≃ {k : Fin r // p_i k}` places `ℤ_{r_i}` in the slots
with `e_i(0)` the common first slot `slot0` ([HAO15]: "`x mod r_i`-th position"); `ind i a` is the
indicator vector of `e_i(φ_i(a))`; `slotPerm i y` is the cyclic shift by `φ_i(y)` on the slots of
`ℤ_{r_i}`, identity elsewhere ([HAO15]: "`x ∈ ℤ_{r_i}` corresponds to a cyclic permutation").

* `bootKeyGen`, `isBootKey_bootKeyGen` : [HAO15, §4.1] `BootKeyGen`: `τ_{i,j} = SecEnc(diag(φ_i(s_j)))`,
  `ssk_{i,j}`, `ssk_{φ_i(x)}` and `P_{(1,0,…,0)}`.
* `innerIter`, `IsMat.innerIter` : the inner product phase as stated in [HAO15, §4.1]:
  `C*_i ← τ_{i,h}`, then `C*_i ← SlotSwitch_{ssk_{i,j}}(C*_i)` for `j > h`, `c_j = 1`. Its message
  is right ([HAO15, Lemma 7]), but the noise is **not** additive: `C*_i` is the *left* factor of
  `C*_i ⊡ (W_{σ⁻¹} ⊡ G)`, so its noise is multiplied by `G⁻¹(·)` in every step; the worst-case
  bound `iterBound` grows like `(N(B−1))^d`, and with the randomized `G⁻¹` the subgaussian
  parameter grows by a factor `Θ(√N)` per step. Corollary 2 (used in the proof of
  [HAO15, Lemma 8]) only covers right-nested chains `C₁ ⊡ (⋯ (C_k ⊡ G))` of fresh ciphertexts.
* `innerChain`, `IsMat.innerChain` : the fix. The same product written as one right-nested chain
  `W_{j_k} ⊡ (⋯ (W_{j_1} ⊡ (τ_{i,h} ⊡ (W'_{j_1} ⊡ ⋯ (W'_{j_k} ⊡ G)))))`, which has the same message
  `Σ_k ⋯ Σ_1 diag(φ_i(s_h)) Σ_1ᵗ ⋯ Σ_kᵗ` and, by Corollary 2, additive noise
  `N(B−1)(1 + 2k) b`.
* `bootstrap`, `IsMat.bootstrap` : [HAO15, eq. (1)] `C* = ∑_{x : f(x)=1} (⊡_i SlotSwitch_{ssk_{φ_i(x)}}(C*_i)) ⊡ P`
  with the chain inner product; [HAO15, Lemma 7] (it encrypts `f(⟨s,c⟩)` in the first slot and
  `0` elsewhere) and our worst-case counterpart of [HAO15, Lemma 8].
* `bootstrapIter`, `IsMat.bootstrapIter` : `Bootstrap` exactly as stated; Lemma 7 holds, the
  worst-case noise carries `iterBound`.
* `dec_bootstrap` : with [HAO15, Lemma 3], `Dec(C*) = diag(f(⟨s,c⟩), 0, …, 0)`.

We generate the hint keys `ssk_{φ_i(x)}` for all `x ∈ ℤ_q`, not only those with `f(x) = 1`,
and use `P` for the (excluded in the paper) case `c = 0`, where `⟨s,c⟩ = 0` and
`diag(e_{slot0}) = diag(φ_i(0))`.
-/

namespace FheSchemes.GSW.HAO

open Matrix
open FheSchemes.GSW.AP (bitZ)

variable {Q B ℓ r n : ℕ} [NeZero Q] {q d t : ℕ} {rr : Fin t → ℕ}
  {p : Fin t → Fin r → Prop} [∀ i, DecidablePred (p i)]

section Slots

variable (e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k})
  (φ : (i : Fin t) → ZMod q →+ ZMod (rr i))

/-- **Definition** ([HAO15, §4.1] `π_{φ_i(y)}`). The cyclic shift by `φ_i(y)` of the slots of
`ℤ_{r_i}`. -/
def slotPerm (i : Fin t) (y : ZMod q) : Equiv.Perm (Fin r) :=
  (Equiv.addRight (φ i y)).extendDomain (e i)

/-- **Definition** ([HAO15, §4.1] `φ_i(a)` as a vector in `{0,1}^r`). -/
def ind (i : Fin t) (a : ZMod q) : Fin r → ℤ :=
  fun k => if k = (e i (φ i a) : Fin r) then 1 else 0

/-- The unit vector of the first slot. -/
def unitVec (slot0 : Fin r) : Fin r → ℤ := fun k => if k = slot0 then 1 else 0

theorem ind_comp_slotPerm_symm (i : Fin t) (a y : ZMod q) :
    ind e φ i a ∘ (slotPerm e φ i y).symm = ind e φ i (a + y) := by
  funext k
  simp only [Function.comp_apply, ind, Equiv.symm_apply_eq, slotPerm,
    Equiv.Perm.extendDomain_apply_image, Equiv.coe_addRight, map_add]

omit [∀ i, DecidablePred (p i)] in
theorem abs_ind_le (i : Fin t) (a : ZMod q) (k : Fin r) : |ind e φ i a k| ≤ 1 := by
  unfold ind; split_ifs <;> simp

omit [∀ i, DecidablePred (p i)] in
theorem rowL1Le_ind (i : Fin t) (a : ZMod q) : RowL1Le (diagonal (ind e φ i a)) 1 :=
  rowL1Le_diagonal (abs_ind_le e φ i a)

end Slots

/-- The bootstrapping key ([HAO15, §4.1]). -/
structure BootKey (Q r n ℓ t d q : ℕ) where
  /-- `τ_{i,j}`. -/
  tau : Fin t → Fin d → Ct Q r n ℓ
  /-- `ssk_{i,j}`. -/
  ssk : Fin t → Fin d → Ct Q r n ℓ × Ct Q r n ℓ
  /-- `ssk_{φ_i(x)}`. -/
  sskX : Fin t → ZMod q → Ct Q r n ℓ × Ct Q r n ℓ
  /-- `P_{(1,0,…,0)}`. -/
  P : Ct Q r n ℓ

/-- Coin indices of `BootKeyGen`. -/
inductive BkIdx (t d q : ℕ)
  | tau (i : Fin t) (j : Fin d)
  | w (i : Fin t) (j : Fin d)
  | w' (i : Fin t) (j : Fin d)
  | wx (i : Fin t) (x : ZMod q)
  | wx' (i : Fin t) (x : ZMod q)
  | p

/-- **Algorithm** ([HAO15, §4.1] `BootKeyGen`), with explicit coins `A`, `E`. -/
def bootKeyGen (B ℓ : ℕ) (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k})
    (φ : (i : Fin t) → ZMod q →+ ZMod (rr i)) (sk : Fin d → ZMod q) (slot0 : Fin r)
    (A : BkIdx t d q → Matrix (Fin n) (Col r n ℓ) (ZMod Q))
    (E : BkIdx t d q → Matrix (Fin r) (Col r n ℓ) ℤ) : BootKey Q r n ℓ t d q where
  tau i j := secEnc B ℓ Sbar (A (.tau i j)) (E (.tau i j)) (diagonal (ind e φ i (sk j)))
  ssk i j := switchKeyGen B ℓ Sbar (slotPerm e φ i (sk j)).symm (A (.w i j)) (A (.w' i j))
    (E (.w i j)) (E (.w' i j))
  sskX i x := switchKeyGen B ℓ Sbar (slotPerm e φ i (-x)).symm (A (.wx i x)) (A (.wx' i x))
    (E (.wx i x)) (E (.wx' i x))
  P := secEnc B ℓ Sbar (A .p) (E .p) (diagonal (unitVec slot0))

/-- A valid bootstrapping key with noise `≤ b`. -/
structure IsBootKey (B ℓ : ℕ) (S : Matrix (Fin r) (Row r n) (ZMod Q))
    (e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k})
    (φ : (i : Fin t) → ZMod q →+ ZMod (rr i)) (sk : Fin d → ZMod q) (slot0 : Fin r)
    (bk : BootKey Q r n ℓ t d q) (b : ℤ) : Prop where
  tau : ∀ i j, IsMat B ℓ S (bk.tau i j) (diagonal (ind e φ i (sk j))) b
  ssk : ∀ i j, IsSwitchKey B ℓ S (slotPerm e φ i (sk j)).symm (bk.ssk i j) b
  sskX : ∀ i x, IsSwitchKey B ℓ S (slotPerm e φ i (-x)).symm (bk.sskX i x) b
  P : IsMat B ℓ S bk.P (diagonal (unitVec slot0)) b

omit [NeZero Q] in
theorem isBootKey_bootKeyGen (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k})
    (φ : (i : Fin t) → ZMod q →+ ZMod (rr i)) (sk : Fin d → ZMod q) (slot0 : Fin r)
    (A : BkIdx t d q → Matrix (Fin n) (Col r n ℓ) (ZMod Q))
    {E : BkIdx t d q → Matrix (Fin r) (Col r n ℓ) ℤ} {b : ℤ} (hE : ∀ k i x, |E k i x| ≤ b) :
    IsBootKey B ℓ (key Sbar) e φ sk slot0 (bootKeyGen B ℓ Sbar e φ sk slot0 A E) b where
  tau _ _ := IsMat.secEnc Sbar _ (hE _) _
  ssk _ _ := isSwitchKey_switchKeyGen Sbar _ _ _ (hE _) (hE _)
  sskX _ _ := isSwitchKey_switchKeyGen Sbar _ _ _ (hE _) (hE _)
  P := IsMat.secEnc Sbar _ (hE _) _

/-! ### Inner product -/

section Inner

variable (bk : BootKey Q r n ℓ t d q)

/-- **Algorithm** ([HAO15, §4.1], inner product as stated). For the indices `J = (h, j₁, …)` with
`c_j = 1`: `C*_i ← τ_{i,h}`, then `C*_i ← SlotSwitch_{ssk_{i,j}}(C*_i)`. -/
def innerIter (B : ℕ) (i : Fin t) : List (Fin d) → Ct Q r n ℓ
  | [] => bk.P
  | h :: rest => rest.foldl (fun C j => slotSwitch B ℓ (bk.ssk i j) C) (bk.tau i h)

/-- The ciphertext list `W_{j_k}, …, W_{j_1}, τ, W'_{j_1}, …, W'_{j_k}` for `js = [j_k, …, j_1]`. -/
def wrap (i : Fin t) (τ : Ct Q r n ℓ) : List (Fin d) → List (Ct Q r n ℓ)
  | [] => [τ]
  | j :: js => (bk.ssk i j).1 :: wrap i τ js ++ [(bk.ssk i j).2]

/-- **Algorithm** (the inner product as one right-nested chain; our fix, see the module doc). -/
def innerChain (B : ℕ) (i : Fin t) : List (Fin d) → Ct Q r n ℓ
  | [] => bk.P
  | h :: rest => chain B ℓ (wrap bk i (bk.tau i h) rest.reverse)

end Inner

section InnerCorrect

variable {S : Matrix (Fin r) (Row r n) (ZMod Q)}
  {e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k}}
  {φ : (i : Fin t) → ZMod q →+ ZMod (rr i)} {sk : Fin d → ZMod q} {slot0 : Fin r}
  {bk : BootKey Q r n ℓ t d q} {b : ℤ}

omit [∀ i, DecidablePred (p i)] in
theorem ind_zero (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0) (i : Fin t) :
    ind e φ i 0 = unitVec slot0 := by
  funext k; simp [ind, unitVec, he0]

/-- The worst-case noise of `innerIter` after `k` slot switches. -/
def iterBound (r n ℓ B : ℕ) (b : ℤ) : ℕ → ℤ
  | 0 => b
  | k + 1 => expF r n ℓ B * (2 * b + iterBound r n ℓ B b k)

theorem iterBound_nonneg (hB0 : 0 < B) {b : ℤ} (hb : 0 ≤ b) :
    ∀ k, 0 ≤ iterBound r n ℓ B b k
  | 0 => hb
  | k + 1 => mul_nonneg (expF_nonneg hB0) (by have := iterBound_nonneg hB0 hb k; linarith)

/-- **Theorem** ([HAO15, Lemma 7], inner product as stated): `innerIter` encrypts
`diag(φ_i(∑_{j ∈ J} s_j))`, with the worst-case noise `iterBound` (exponential in `|J|`). -/
theorem IsMat.innerIter (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) (i : Fin t) (J : List (Fin d)) :
    IsMat B ℓ S (HAO.innerIter bk B i J) (diagonal (ind e φ i (J.map sk).sum))
      (iterBound r n ℓ B b (J.length - 1)) := by
  cases J with
  | nil => simpa [HAO.innerIter, ind_zero he0, iterBound] using hk.P
  | cons h rest =>
    simp only [HAO.innerIter, List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
    suffices H : ∀ (js : List (Fin d)) (C : Ct Q r n ℓ) (a : ZMod q) (k : ℕ),
        IsMat B ℓ S C (diagonal (ind e φ i a)) (iterBound r n ℓ B b k) →
        IsMat B ℓ S (js.foldl (fun C j => HAO.slotSwitch B ℓ (bk.ssk i j) C) C)
          (diagonal (ind e φ i (a + (js.map sk).sum))) (iterBound r n ℓ B b (k + js.length)) by
      simpa using H rest (bk.tau i h) (sk h) 0 (hk.tau i h)
    intro js
    induction js with
    | nil => intro C a k hC; simpa using hC
    | cons j js ih =>
      intro C a k hC
      have h1 := IsMat.slotSwitch hB hB0 hBQ (hk.ssk i j) hb hC (rowL1Le_ind e φ i a)
        (iterBound_nonneg hB0 hb k)
      rw [diagonal_submatrix, ind_comp_slotPerm_symm] at h1
      have := ih _ _ (k + 1) h1
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
      rw [show k + (js.length + 1) = k + 1 + js.length by omega, ← add_assoc]
      exact this

/-- The triples (ciphertext, message, noise bound) of `wrap`. -/
def wrapT (e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k})
    (φ : (i : Fin t) → ZMod q →+ ZMod (rr i)) (sk : Fin d → ZMod q)
    (bk : BootKey Q r n ℓ t d q) (b : ℤ) (i : Fin t)
    (τ : Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ) :
    List (Fin d) → List (Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ)
  | [] => [τ]
  | j :: js => ((bk.ssk i j).1, permM (slotPerm e φ i (sk j)).symm, b) ::
      wrapT e φ sk bk b i τ js ++ [((bk.ssk i j).2, permM (slotPerm e φ i (sk j)).symm.symm, b)]

omit [NeZero Q] in
theorem wrapT_fst (τ : Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ) (i : Fin t) :
    ∀ js : List (Fin d), (wrapT e φ sk bk b i τ js).map Prod.fst = wrap bk i τ.1 js
  | [] => rfl
  | j :: js => by simp [wrapT, wrap, wrapT_fst τ i js]

omit [NeZero Q] in
theorem wrapT_prod (i : Fin t) (C : Ct Q r n ℓ) (a : ZMod q) (bτ : ℤ) :
    ∀ js : List (Fin d), ((wrapT e φ sk bk b i (C, diagonal (ind e φ i a), bτ) js).map
      fun p => p.2.1).prod = diagonal (ind e φ i (a + (js.map sk).sum))
  | [] => by simp [wrapT]
  | j :: js => by
    simp only [wrapT, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      List.map_nil, List.prod_nil, Matrix.mul_one, wrapT_prod i C a bτ js,
      permM_mul_mul_permM, diagonal_submatrix, ind_comp_slotPerm_symm, List.sum_cons]
    congr 2; abel

omit [NeZero Q] in
theorem wrapT_sum (i : Fin t) (τ : Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ) :
    ∀ js : List (Fin d), ((wrapT e φ sk bk b i τ js).map fun p => p.2.2).sum =
      τ.2.2 + 2 * js.length * b
  | [] => by simp [wrapT]
  | j :: js => by
    simp only [wrapT, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_nil, List.sum_nil, wrapT_sum i τ js, List.length_cons]
    push_cast; ring

omit [NeZero Q] in
theorem wrapT_valid (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) (i : Fin t)
    (τ : Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ) (hτ : IsMat B ℓ S τ.1 τ.2.1 τ.2.2)
    (hτM : RowL1Le τ.2.1 1) (hτb : 0 ≤ τ.2.2) :
    ∀ js : List (Fin d), ∀ x ∈ wrapT e φ sk bk b i τ js,
      IsMat B ℓ S x.1 x.2.1 x.2.2 ∧ RowL1Le x.2.1 1 ∧ 0 ≤ x.2.2
  | [] => by intro x hx; simp only [wrapT, List.mem_singleton] at hx; subst hx; exact ⟨hτ, hτM, hτb⟩
  | j :: js => by
    intro x hx
    simp only [wrapT, List.mem_cons, List.mem_append] at hx
    rcases hx with (rfl | hx) | hx
    · exact ⟨(hk.ssk i j).1, rowL1Le_permM _, hb⟩
    · exact wrapT_valid hk hb i τ hτ hτM hτb js x hx
    · obtain rfl | h := hx
      · exact ⟨(hk.ssk i j).2, rowL1Le_permM _, hb⟩
      · simp at h

/-- **Theorem** ([HAO15, Lemma 7] for the inner product, and its noise via Corollary 2). The chain
form encrypts `diag(φ_i(∑_{j ∈ J} s_j))` with noise `≤ N(B−1)(1 + 2(|J| − 1)) b`. -/
theorem IsMat.innerChain (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) (i : Fin t) (J : List (Fin d)) :
    IsMat B ℓ S (HAO.innerChain bk B i J) (diagonal (ind e φ i (J.map sk).sum))
      (expF r n ℓ B * (1 + 2 * (J.length - 1 : ℕ)) * b + b) := by
  cases J with
  | nil =>
    simp only [HAO.innerChain, List.map_nil, List.sum_nil, ind_zero he0]
    refine hk.P.mono ?_
    have := mul_nonneg (mul_nonneg (expF_nonneg (r := r) (n := n) (ℓ := ℓ) hB0)
      (by positivity : (0 : ℤ) ≤ 1 + 2 * ((0 : ℕ) : ℤ))) hb
    simp only [List.length_nil, Nat.zero_sub] at this ⊢
    linarith
  | cons h rest =>
    simp only [HAO.innerChain, List.length_cons, Nat.add_sub_cancel, List.map_cons,
      List.sum_cons]
    set τ : Ct Q r n ℓ × Matrix (Fin r) (Fin r) ℤ × ℤ :=
      (bk.tau i h, diagonal (ind e φ i (sk h)), b) with hτdef
    have hv := wrapT_valid hk hb i τ (hk.tau i h) (rowL1Le_ind e φ i (sk h)) hb rest.reverse
    have hL := IsMat.chain hB hB0 hBQ (wrapT e φ sk bk b i τ rest.reverse) hv
    rw [wrapT_fst, wrapT_prod, wrapT_sum] at hL
    have hEb := mul_nonneg (expF_nonneg (r := r) (n := n) (ℓ := ℓ) hB0) hb
    simp only [List.length_reverse, List.map_reverse, List.sum_reverse, hτdef] at hL
    refine hL.mono ?_
    nlinarith

end InnerCorrect

/-! ### Rounding and the bootstrapped ciphertext -/

/-- **Algorithm** ([HAO15, eq. (1)], one summand). `(⊡_{i} SlotSwitch_{ssk_{φ_i(x)}}(C*_i)) ⊡ P`. -/
def roundX (B : ℕ) (bk : BootKey Q r n ℓ t d q) (Cs : Fin t → Ct Q r n ℓ) (x : ZMod q) :
    Ct Q r n ℓ :=
  chainOn B ℓ bk.P ((List.finRange t).map fun i => HAO.slotSwitch B ℓ (bk.sskX i x) (Cs i))

/-- The indices `j` with `c_j = 1`, in increasing order (`h` is the first). -/
def support (c : Fin d → Bool) : List (Fin d) := (List.finRange d).filter fun j => c j

/-- **Algorithm** ([HAO15, §4.1] `Bootstrap`, with the chain inner product `innerChain`). -/
def bootstrap [NeZero q] (B : ℕ) (bk : BootKey Q r n ℓ t d q) (f : ZMod q → Bool)
    (c : Fin d → Bool) : Ct Q r n ℓ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = true),
    roundX B bk (fun i => innerChain bk B i (support c)) x

/-- **Algorithm** ([HAO15, §4.1] `Bootstrap` exactly as stated, with `innerIter`). -/
def bootstrapIter [NeZero q] (B : ℕ) (bk : BootKey Q r n ℓ t d q) (f : ZMod q → Bool)
    (c : Fin d → Bool) : Ct Q r n ℓ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = true),
    roundX B bk (fun i => innerIter bk B i (support c)) x

/-- The output message `diag(β, 0, …, 0)` (with `β` in the slot `slot0`). -/
def outMsg (slot0 : Fin r) (β : Bool) : Matrix (Fin r) (Fin r) Bool :=
  fun k k' => decide (k = slot0 ∧ k' = slot0) && β

theorem outMsg_map (slot0 : Fin r) (β : Bool) :
    (outMsg slot0 β).map bitZ = diagonal (fun k => if k = slot0 then bitZ β else 0) := by
  ext k k'
  simp only [outMsg, Matrix.map_apply, diagonal_apply]
  by_cases h0 : k = slot0 <;> by_cases h1 : k' = slot0
  · subst h0 h1; cases β <;> simp [bitZ]
  · subst h0; simp [h1, Ne.symm h1, bitZ]
  · subst h1; simp [h0, bitZ]
  · simp [h0, h1, bitZ]

theorem prod_map_diagonal {ι : Type*} (g : ι → Fin r → ℤ) :
    ∀ L : List ι, (L.map fun i => diagonal (g i)).prod =
      diagonal (fun k => (L.map fun i => g i k).prod)
  | [] => by simp
  | i :: L => by simp [prod_map_diagonal g L, diagonal_mul_diagonal]

theorem prod_map_ite {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    ∀ L : List ι, (L.map fun i => if P i then (1 : ℤ) else 0).prod =
      if ∀ i ∈ L, P i then 1 else 0
  | [] => by simp
  | i :: L => by
    simp only [List.map_cons, List.prod_cons, prod_map_ite P L, List.mem_cons, forall_eq_or_imp]
    by_cases h : P i <;> by_cases h' : ∀ x ∈ L, P x <;> simp [h, h']

section RoundCorrect

variable {S : Matrix (Fin r) (Row r n) (ZMod Q)}
  {e : (i : Fin t) → ZMod (rr i) ≃ {k : Fin r // p i k}}
  {φ : (i : Fin t) → ZMod q →+ ZMod (rr i)} {sk : Fin d → ZMod q} {slot0 : Fin r}
  {bk : BootKey Q r n ℓ t d q} {b : ℤ}

omit [NeZero Q] [∀ i, DecidablePred (p i)] in
theorem prod_ind_slot0 (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hinj : ∀ y, (∀ i, φ i y = 0) → y = 0) (a x : ZMod q) :
    ((List.finRange t).map fun i => ind e φ i (a + -x) slot0).prod = bitZ (decide (a = x)) := by
  have hiff : ∀ i, (slot0 = ((e i (φ i (a + -x)) : {k // p i k}) : Fin r)) ↔ φ i (a + -x) = 0 := by
    intro i
    constructor
    · intro h; rw [← he0 i] at h; exact (e i).injective (Subtype.ext h.symm)
    · intro h; rw [h, he0]
  simp only [ind, hiff]
  rw [prod_map_ite]
  have : (∀ i ∈ List.finRange t, φ i (a + -x) = 0) ↔ a = x := by
    constructor
    · intro h
      have := hinj _ (fun i => h i (List.mem_finRange i))
      rw [← sub_eq_add_neg, sub_eq_zero] at this; exact this
    · rintro rfl i _; simp
  by_cases hax : a = x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (this.2 hax))]; simp [bitZ, hax]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hax (this.1 h)))]; simp [bitZ, hax]

/-- **Theorem** ([HAO15, proof of Lemma 7]). If every `C*_i` encrypts `diag(φ_i(a))`, the summand
for `x` encrypts `diag([a = x], 0, …, 0)`; worst-case noise via Corollary 2. -/
theorem IsMat.roundX (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hinj : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) {Cs : Fin t → Ct Q r n ℓ} {a : ZMod q}
    {bs : ℤ} (hCs : ∀ i, IsMat B ℓ S (Cs i) (diagonal (ind e φ i a)) bs) (hbs : 0 ≤ bs)
    (x : ZMod q) :
    IsMat B ℓ S (HAO.roundX B bk Cs x) ((outMsg slot0 (decide (a = x))).map bitZ)
      (expF r n ℓ B * (t * (expF r n ℓ B * (2 * b + bs))) + b) := by
  set L := (List.finRange t).map fun i => (HAO.slotSwitch B ℓ (bk.sskX i x) (Cs i),
    diagonal (ind e φ i (a + -x)), expF r n ℓ B * (2 * b + bs)) with hLdef
  have hv : ∀ y ∈ L, IsMat B ℓ S y.1 y.2.1 y.2.2 ∧ RowL1Le y.2.1 1 ∧ 0 ≤ y.2.2 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    refine ⟨?_, rowL1Le_ind e φ i _, mul_nonneg (expF_nonneg hB0) (by linarith)⟩
    have := IsMat.slotSwitch hB hB0 hBQ (hk.sskX i x) hb (hCs i) (rowL1Le_ind e φ i a) hbs
    rwa [diagonal_submatrix, ind_comp_slotPerm_symm] at this
  have h := IsMat.chainOn hB hB0 hBQ hk.P hb L hv
  have hfst : L.map Prod.fst =
      (List.finRange t).map fun i => HAO.slotSwitch B ℓ (bk.sskX i x) (Cs i) := by
    simp [hLdef]
  have hmsg : (L.map fun y => y.2.1).prod * diagonal (unitVec slot0) =
      (outMsg slot0 (decide (a = x))).map bitZ := by
    rw [hLdef, List.map_map]
    simp only [Function.comp_def]
    rw [prod_map_diagonal, diagonal_mul_diagonal, outMsg_map]
    congr 1; funext k
    by_cases hk0 : k = slot0
    · subst hk0; simp [unitVec, prod_ind_slot0 he0 hinj]
    · simp [unitVec, hk0]
  have hsum : (L.map fun y => y.2.2).sum = t * (expF r n ℓ B * (2 * b + bs)) := by
    rw [hLdef, List.map_map]
    simp only [Function.comp_def]
    rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
  rw [hfst, hmsg, hsum] at h
  exact h

omit [NeZero Q] [∀ i, DecidablePred (p i)] in
theorem IsMat.finsetSum {ι : Type*} (F : Finset ι) {C : ι → Ct Q r n ℓ}
    {M : ι → Matrix (Fin r) (Fin r) ℤ} {bb : ℤ} (h : ∀ x ∈ F, IsMat B ℓ S (C x) (M x) bb) :
    IsMat B ℓ S (∑ x ∈ F, C x) (∑ x ∈ F, M x) (F.card * bb) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ _ => by simp, ?_⟩
    simp [castM]
  | insert y F hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, Finset.card_insert_of_notMem hy]
    have := IsMat.add (h y (Finset.mem_insert_self y F))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine this.mono (le_of_eq ?_)
    push_cast; ring

theorem sum_diagonal {ι : Type*} (F : Finset ι) (g : ι → Fin r → ℤ) :
    ∑ x ∈ F, diagonal (g x) = diagonal (∑ x ∈ F, g x) := by
  have hd := map_sum (diagonalAddMonoidHom (Fin r) ℤ) g F
  simp only [diagonalAddMonoidHom_apply] at hd
  exact hd.symm

theorem support_sum (sk : Fin d → ZMod q) (c : Fin d → Bool) :
    ((support c).map sk).sum = FheSchemes.GSW.AP.innerZ sk c := by
  rw [FheSchemes.GSW.AP.innerZ, ← Finset.sum_filter, support,
    ← List.sum_toFinset _ ((List.nodup_finRange d).filter _)]
  congr 1
  ext j; simp

omit [∀ i, DecidablePred (p i)] in
theorem sum_outMsg [NeZero q] (slot0 : Fin r) (f : ZMod q → Bool) (a : ZMod q) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod q => f x = true),
      (outMsg slot0 (decide (a = x))).map bitZ = (outMsg slot0 (f a)).map bitZ := by
  simp only [outMsg_map]
  rw [sum_diagonal]
  congr 1; funext k
  rw [Finset.sum_apply]
  by_cases hk0 : k = slot0
  · simp only [hk0, ↓reduceIte, bitZ, decide_eq_true_eq]
    rw [Finset.sum_ite_eq]
    by_cases hfa : f a = true <;> simp [hfa]
  · simp [hk0]

theorem card_filter_le_q [NeZero q] (f : ZMod q → Bool) :
    ((Finset.univ.filter (fun x : ZMod q => f x = true)).card : ℤ) ≤ q := by
  have := Finset.card_filter_le (Finset.univ : Finset (ZMod q)) (fun x => f x = true)
  rw [Finset.card_univ, ZMod.card] at this
  exact_mod_cast this

/-- The worst-case noise of `bootstrap` (our counterpart of [HAO15, Lemma 8]). -/
def bootBound (r n ℓ B q d t : ℕ) (b : ℤ) : ℤ :=
  q * (expF r n ℓ B * (t * (expF r n ℓ B * (2 * b + (expF r n ℓ B * (1 + 2 * d) * b + b)))) + b)

/-- **Theorem** ([HAO15, Lemma 7] and our worst-case [HAO15, Lemma 8]). `bootstrap` encrypts
`diag(f(⟨s, c⟩), 0, …, 0)` with noise `≤ bootBound`, linear in `d` (`N(B−1)` plays the role of
the paper's `O(s √N)`). -/
theorem IsMat.bootstrap [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hinj : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) (f : ZMod q → Bool)
    (c : Fin d → Bool) :
    IsMat B ℓ S (HAO.bootstrap B bk f c)
      ((outMsg slot0 (f (FheSchemes.GSW.AP.innerZ sk c))).map bitZ) (bootBound r n ℓ B q d t b) := by
  set a := FheSchemes.GSW.AP.innerZ sk c
  have hE := expF_nonneg (r := r) (n := n) (ℓ := ℓ) hB0
  set bs := expF r n ℓ B * (1 + 2 * d) * b + b
  have hbs : 0 ≤ bs := add_nonneg (mul_nonneg (mul_nonneg hE (by positivity)) hb) hb
  have hCs : ∀ i, IsMat B ℓ S (HAO.innerChain bk B i (support c)) (diagonal (ind e φ i a)) bs := by
    intro i
    have := IsMat.innerChain hB hB0 hBQ he0 hk hb i (support c)
    rw [support_sum] at this
    refine this.mono ?_
    have hlen : ((support c).length - 1 : ℕ) ≤ d := by
      have : (support c).length ≤ d := by
        simpa [support] using List.length_filter_le (fun j => c j) (List.finRange d)
      omega
    have : (((support c).length - 1 : ℕ) : ℤ) ≤ d := by exact_mod_cast hlen
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) + 2 * (((support c).length - 1 : ℕ) : ℤ)
      ≤ 1 + 2 * d) hE
    have := mul_le_mul_of_nonneg_right this hb
    simp only [bs]; linarith
  have hR := fun x => IsMat.roundX hB hB0 hBQ he0 hinj hk hb hCs hbs x
  have hS := IsMat.finsetSum (B := B) (ℓ := ℓ) (S := S)
    (Finset.univ.filter (fun x : ZMod q => f x = true)) (fun x _ => hR x)
  rw [sum_outMsg] at hS
  refine hS.mono ?_
  have hR0 : 0 ≤ expF r n ℓ B * (t * (expF r n ℓ B * (2 * b + bs))) + b :=
    add_nonneg (mul_nonneg hE (mul_nonneg (by positivity) (mul_nonneg hE (by linarith)))) hb
  exact mul_le_mul_of_nonneg_right (card_filter_le_q f) hR0

/-- **Theorem** ([HAO15, Lemma 7] for `Bootstrap` exactly as stated). The message is right; the
worst-case noise carries `iterBound` of the iterated inner product (exponential in `d`). -/
theorem IsMat.bootstrapIter [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hinj : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (hk : IsBootKey B ℓ S e φ sk slot0 bk b) (hb : 0 ≤ b) (f : ZMod q → Bool)
    (c : Fin d → Bool) :
    IsMat B ℓ S (HAO.bootstrapIter B bk f c)
      ((outMsg slot0 (f (FheSchemes.GSW.AP.innerZ sk c))).map bitZ)
      (q * (expF r n ℓ B * (t * (expF r n ℓ B *
        (2 * b + iterBound r n ℓ B b ((support c).length - 1)))) + b)) := by
  set a := FheSchemes.GSW.AP.innerZ sk c
  have hE := expF_nonneg (r := r) (n := n) (ℓ := ℓ) hB0
  set bs := iterBound r n ℓ B b ((support c).length - 1)
  have hbs : 0 ≤ bs := iterBound_nonneg hB0 hb _
  have hCs : ∀ i, IsMat B ℓ S (HAO.innerIter bk B i (support c)) (diagonal (ind e φ i a)) bs := by
    intro i
    have := IsMat.innerIter hB hB0 hBQ he0 hk hb i (support c)
    rwa [support_sum] at this
  have hR := fun x => IsMat.roundX hB hB0 hBQ he0 hinj hk hb hCs hbs x
  have hS := IsMat.finsetSum (B := B) (ℓ := ℓ) (S := S)
    (Finset.univ.filter (fun x : ZMod q => f x = true)) (fun x _ => hR x)
  rw [sum_outMsg] at hS
  refine hS.mono ?_
  have hR0 : 0 ≤ expF r n ℓ B * (t * (expF r n ℓ B * (2 * b + bs))) + b :=
    add_nonneg (mul_nonneg hE (mul_nonneg (by positivity) (mul_nonneg hE (by linarith)))) hb
  exact mul_le_mul_of_nonneg_right (card_filter_le_q f) hR0

/-- **Theorem** ([HAO15, Lemma 7] with [HAO15, Lemma 3]). Under `S = [I ‖ −S̄]`, if
`8 · bootBound < Q` and the gadget entry `B^l ∈ [Q/4, Q/2)`, the bootstrapped ciphertext
decrypts to `diag(f(⟨s, c⟩), 0, …, 0)`. -/
theorem dec_bootstrap [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (Sbar : Matrix (Fin r) (Fin n) (ZMod Q))
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r) = slot0)
    (hinj : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (hk : IsBootKey B ℓ (key Sbar) e φ sk slot0 bk b) (hb : 0 ≤ b) (f : ZMod q → Bool)
    (c : Fin d → Bool) (l : Fin ℓ) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (l : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (l : ℕ) < Q) (hbound : 8 * bootBound r n ℓ B q d t b < Q) :
    dec B ℓ (key Sbar) l (HAO.bootstrap B bk f c) =
      outMsg slot0 (f (FheSchemes.GSW.AP.innerZ sk c)) :=
  dec_eq_of_isMat Sbar (IsMat.bootstrap hB hB0 hBQ he0 hinj hk hb f c) l hB0 hv1 hv2 hbound

end RoundCorrect

end FheSchemes.GSW.HAO
