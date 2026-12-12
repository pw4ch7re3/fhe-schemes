/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.HE

/-!
# Multi-challenge IND-CPA from single-challenge IND-CPA (hybrid argument)

[LMSS22, Definition 13] (IND-CPA for FHE): the IND-CPA game is the game of
[LMSS22, Algorithm 1] with the encryption oracle `E_b(m₀, m₁)` only; since `Eval` is public
(it only uses `ek`), this is the IND-CPA^D game of [LM21, Definition 2] (`HE.indcpaDExp`)
restricted to adversaries that never query `D` (`NoDec`). This file proves the standard
hybrid argument: if such an adversary makes at most `n` queries to `E`, its advantage is at
most the sum of `n` advantages against the single-challenge IND-CPA game (`PKE.cpaAdv`) of
the underlying public-key scheme `(KeyGen, Enc)` with public `(pk, ek)`.

* `EncBound n Q` : `Q` never queries `D` and makes at most `n` queries to `E` on every path;
* `runHyb sel` : the oracles where the `j`-th `E` query encrypts `m_{sel j}`;
* `hybAdversary A i` : the single-challenge adversary that runs `A`, answers the first `i`
  queries with encryptions of `m₁`, turns query `i` into its challenge, and answers the rest
  with encryptions of `m₀`;
* `indcpaDAdv_le_sum_cpaAdv` : `adv ≤ Σ_{i<n} cpaAdv(hybAdversary A i)`;
* `indcpaDAdv_le_mul` : hence `adv ≤ n·ε` if the single-challenge advantage is at most `ε`.
-/

namespace FheSchemes

open PMF

variable {PK SK EK M C G : Type*}

/-- `p.bind f = p.bind g` when `f` and `g` agree on the support of `p`. -/
theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

/-- Telescoping: `|f 0 − f n| ≤ Σ_{i<n} |f i − f (i+1)|`. -/
theorem abs_sub_le_sum_range (f : ℕ → ℝ) :
    ∀ n, |f 0 - f n| ≤ ∑ i ∈ Finset.range n, |f i - f (i + 1)|
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    exact (abs_sub_le _ (f n) _).trans (add_le_add (abs_sub_le_sum_range f n) le_rfl)

/-- **Definition.** `Q` makes no `D` query and at most `n` `E` queries on every path. -/
def EncBound : ℕ → Query M C G → Prop
  | _, .guess _ => True
  | 0, .enc _ _ _ => False
  | n + 1, .enc _ _ k => ∀ c, EncBound n (k c)
  | n, .eval _ _ k => ∀ c, EncBound n (k c)
  | _, .dec _ _ => False
  | n, .sample _ k => ∀ m, EncBound n (k m)

theorem EncBound.mono : ∀ {n m : ℕ} {Q : Query M C G}, n ≤ m → EncBound n Q → EncBound m Q
  | _, _, .guess _, _, _ => trivial
  | 0, _, .enc _ _ _, _, h => h.elim
  | n + 1, m, .enc _ _ k, hnm, h => by
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact fun c => EncBound.mono (by omega) (h c)
  | n, m, .eval _ _ k, hnm, h => by
      cases n <;> cases m <;> exact fun c => EncBound.mono (by omega) (h c)
  | n, m, .dec _ _, _, h => by cases n <;> exact h.elim
  | n, m, .sample _ k, hnm, h => by
      cases n <;> cases m <;> exact fun c => EncBound.mono (by omega) (h c)

/-- **Definition** (hybrid oracles). The `j`-th `E` query (0-based) encrypts `m_{sel j}`; `D` is
answered by `⊥` (only used for strategies without `D` queries). -/
noncomputable def runHyb (E : HEScheme PK SK EK M C G) (sel : ℕ → Bool) (pk : PK) (ek : EK) :
    ℕ → List (M × M × C) → Query M C G → PMF Bool
  | _, _, .guess p => p
  | j, S, .enc m₀ m₁ k =>
      (E.enc pk (if sel j then m₁ else m₀)).bind fun c =>
        runHyb E sel pk ek (j + 1) (S ++ [(m₀, m₁, c)]) (k c)
  | j, S, .eval g J k =>
      match J.mapM (fun j => S[j]?) with
      | none => runHyb E sel pk ek j S (k none)
      | some T =>
          (E.eval ek g (T.map fun t => t.2.2)).bind fun c =>
            runHyb E sel pk ek j
              (S ++ [(E.apply g (T.map fun t => t.1), E.apply g (T.map fun t => t.2.1), c)])
              (k (some c))
  | j, S, .dec _ k => runHyb E sel pk ek j S (k none)
  | j, S, .sample p k => p.bind fun m => runHyb E sel pk ek j S (k m)

/-- For strategies without `D` queries, the oracles of [LM21, Definition 2] with bit `b` are the
hybrid oracles with constant selector `b`. -/
theorem runOracles_eq_runHyb (E : HEScheme PK SK EK M C G) (b : Bool) (pk : PK) (sk : SK)
    (ek : EK) : ∀ (n : ℕ) (Q : Query M C G) (j : ℕ) (S : List (M × M × C)), EncBound n Q →
      runOracles E b pk sk ek S Q = runHyb E (fun _ => b) pk ek j S Q
  | _, .guess p, _, _, _ => by simp [runOracles, runHyb]
  | 0, .enc _ _ _, _, _, h => h.elim
  | n + 1, .enc m₀ m₁ k, j, S, h => by
      simp only [runOracles, runHyb]
      congr 1; funext c; exact runOracles_eq_runHyb E b pk sk ek n (k c) _ _ (h c)
  | n, .eval g J k, j, S, h => by
      simp only [runHyb]
      split <;> rename_i hT
      · simp only [runOracles, hT]
        exact runOracles_eq_runHyb E b pk sk ek n (k none) _ _ (by cases n <;> exact h none)
      · simp only [runOracles, hT]
        congr 1; funext c
        exact runOracles_eq_runHyb E b pk sk ek n (k (some c)) _ _
          (by cases n <;> exact h (some c))
  | n, .dec _ _, _, _, h => by cases n <;> exact h.elim
  | n, .sample p k, j, S, h => by
      simp only [runOracles, runHyb]
      congr 1; funext m
      exact runOracles_eq_runHyb E b pk sk ek n (k m) _ _ (by cases n <;> exact h m)

/-- The hybrid oracles only depend on the selector from the current index on. -/
theorem runHyb_congr (E : HEScheme PK SK EK M C G) {sel sel' : ℕ → Bool} (pk : PK) (ek : EK) :
    ∀ (Q : Query M C G) (j : ℕ) (S : List (M × M × C)), (∀ j', j ≤ j' → sel j' = sel' j') →
      runHyb E sel pk ek j S Q = runHyb E sel' pk ek j S Q
  | .guess p, _, _, _ => by simp [runHyb]
  | .enc m₀ m₁ k, j, S, h => by
      simp only [runHyb, h j le_rfl]
      congr 1; funext c
      exact runHyb_congr E pk ek (k c) _ _ fun j' hj' => h j' (by omega)
  | .eval g J k, j, S, h => by
      simp only [runHyb]
      split
      · exact runHyb_congr E pk ek (k none) _ _ h
      · congr 1; funext c; exact runHyb_congr E pk ek (k (some c)) _ _ h
  | .dec _ k, j, S, h => runHyb_congr E pk ek (k none) _ _ h
  | .sample p k, j, S, h => by
      simp only [runHyb]
      congr 1; funext m; exact runHyb_congr E pk ek (k m) _ _ h

/-- With at most `m` queries left at index `j` and `j + m ≤ n`, the selector `j' < n` is
the constant `true`. -/
theorem runHyb_lt_eq_true (E : HEScheme PK SK EK M C G) (pk : PK) (ek : EK) (n : ℕ) :
    ∀ (m : ℕ) (Q : Query M C G) (j : ℕ) (S : List (M × M × C)), EncBound m Q → j + m ≤ n →
      runHyb E (fun j' => decide (j' < n)) pk ek j S Q = runHyb E (fun _ => true) pk ek j S Q
  | _, .guess p, _, _, _, _ => by simp [runHyb]
  | 0, .enc _ _ _, _, _, h, _ => h.elim
  | m + 1, .enc m₀ m₁ k, j, S, h, hjn => by
      have hj : decide (j < n) = true := decide_eq_true (by omega)
      simp only [runHyb, hj]
      congr 1; funext c
      exact runHyb_lt_eq_true E pk ek n m (k c) _ _ (h c) (by omega)
  | m, .eval g J k, j, S, h, hjn => by
      simp only [runHyb]
      split
      · exact runHyb_lt_eq_true E pk ek n m (k none) _ _ (by cases m <;> exact h none) hjn
      · congr 1; funext c
        exact runHyb_lt_eq_true E pk ek n m (k (some c)) _ _ (by cases m <;> exact h (some c)) hjn
  | m, .dec _ _, _, _, h, _ => by cases m <;> exact h.elim
  | m, .sample p k, j, S, h, hjn => by
      simp only [runHyb]
      congr 1; funext x
      exact runHyb_lt_eq_true E pk ek n m (k x) _ _ (by cases m <;> exact h x) hjn

/-- Where `runPre` stops: either the strategy ended (with its guess distribution) or it made
its challenge query `(m₀, m₁)` with continuation `k` and state `S`. -/
abbrev PreOut (M C G : Type*) := PMF Bool ⊕ (M × M × (C → Query M C G) × List (M × M × C))

/-- **Definition.** Run the hybrid oracles (encrypting `m₁`) up to the `i`-th `E` query and stop
there. -/
noncomputable def runPre (E : HEScheme PK SK EK M C G) (i : ℕ) (pk : PK) (ek : EK) :
    ℕ → List (M × M × C) → Query M C G → PMF (PreOut M C G)
  | _, _, .guess p => PMF.pure (.inl p)
  | j, S, .enc m₀ m₁ k =>
      if j = i then PMF.pure (.inr (m₀, m₁, k, S))
      else (E.enc pk m₁).bind fun c => runPre E i pk ek (j + 1) (S ++ [(m₀, m₁, c)]) (k c)
  | j, S, .eval g J k =>
      match J.mapM (fun j => S[j]?) with
      | none => runPre E i pk ek j S (k none)
      | some T =>
          (E.eval ek g (T.map fun t => t.2.2)).bind fun c =>
            runPre E i pk ek j
              (S ++ [(E.apply g (T.map fun t => t.1), E.apply g (T.map fun t => t.2.1), c)])
              (k (some c))
  | j, S, .dec _ k => runPre E i pk ek j S (k none)
  | j, S, .sample p k => p.bind fun m => runPre E i pk ek j S (k m)

/-- **Definition.** After the challenge: answer it with `Enc(m_b)` and every later `E` query with
an encryption of `m₀`. -/
noncomputable def postChal (E : HEScheme PK SK EK M C G) (i : ℕ) (pk : PK) (ek : EK) (b : Bool) :
    PreOut M C G → PMF Bool
  | .inl p => p
  | .inr (m₀, m₁, k, S) =>
      (E.enc pk (if b then m₁ else m₀)).bind fun c =>
        runHyb E (fun _ => false) pk ek (i + 1) (S ++ [(m₀, m₁, c)]) (k c)

/-- The hybrid selector `H_i`: the first `i` queries encrypt `m₁`. -/
def hybSel (i : ℕ) : ℕ → Bool := fun j => decide (j < i)

/-- **Lemma** (one hybrid step). Stopping at query `i` and answering the challenge with `m_b` is
the hybrid `H_{i + b}`. -/
theorem runPre_bind_postChal (E : HEScheme PK SK EK M C G) (i : ℕ) (pk : PK) (ek : EK)
    (b : Bool) : ∀ (Q : Query M C G) (j : ℕ) (S : List (M × M × C)), j ≤ i →
      (runPre E i pk ek j S Q).bind (postChal E i pk ek b)
        = runHyb E (hybSel (if b then i + 1 else i)) pk ek j S Q
  | .guess p, _, _, _ => by simp [runPre, runHyb, postChal]
  | .enc m₀ m₁ k, j, S, hj => by
      simp only [runPre]
      by_cases hji : j = i
      · rw [ite_eq_left hji]
        subst hji
        rw [PMF.pure_bind]
        simp only [postChal, runHyb]
        have hs : hybSel (if b then j + 1 else j) j = b := by
          cases b <;> simp [hybSel]
        rw [hs]
        congr 1; funext c
        refine runHyb_congr E pk ek (k c) _ _ fun j' hj' => ?_
        cases b <;> simp [hybSel] <;> omega
      · rw [ite_eq_right hji, PMF.bind_bind]
        simp only [runHyb]
        have hs : hybSel (if b then i + 1 else i) j = true := by
          cases b <;> simp [hybSel] <;> omega
        rw [hs]
        simp only [ite_true]
        congr 1; funext c
        exact runPre_bind_postChal E i pk ek b (k c) _ _ (by omega)
  | .eval g J k, j, S, hj => by
      simp only [runPre, runHyb]
      split
      · exact runPre_bind_postChal E i pk ek b (k none) _ _ hj
      · rw [PMF.bind_bind]; congr 1; funext c
        exact runPre_bind_postChal E i pk ek b (k (some c)) _ _ hj
  | .dec _ k, j, S, hj => runPre_bind_postChal E i pk ek b (k none) _ _ hj
  | .sample p k, j, S, hj => by
      simp only [runPre, runHyb]
      rw [PMF.bind_bind]; congr 1; funext m
      exact runPre_bind_postChal E i pk ek b (k m) _ _ hj

/-- State of the single-challenge adversary. -/
abbrev HybState (PK EK M C G : Type*) :=
  PMF Bool ⊕ (PK × EK × M × M × (C → Query M C G) × List (M × M × C))

/-- **Definition** (the reduction). The IND-CPA adversary against `(KeyGen, Enc)` (public key
`(pk, ek)`) that runs `A` in the hybrid oracles, embedding its challenge at query `i`. If `A`
stops before query `i`, it challenges on `(m, m)` for an arbitrary message and outputs `A`'s
guess. -/
noncomputable def hybAdversary [Inhabited M] (E : HEScheme PK SK EK M C G)
    (A : CPADAdversary PK EK M C G) (i : ℕ) : CPAAdversary (PK × EK) M C (HybState PK EK M C G) where
  choose pe := (A pe.1 pe.2).bind fun Q => (runPre E i pe.1 pe.2 0 [] Q).map fun
    | .inl p => (default, default, .inl p)
    | .inr (m₀, m₁, k, S) => (m₀, m₁, .inr (pe.1, pe.2, m₀, m₁, k, S))
  guess
    | .inl p, _ => p
    | .inr (pk, ek, m₀, m₁, k, S), c =>
        runHyb E (fun _ => false) pk ek (i + 1) (S ++ [(m₀, m₁, c)]) (k c)

/-- **Definition** (hybrid experiment `H_i`). -/
noncomputable def hybExp (E : HEScheme PK SK EK M C G) (A : CPADAdversary PK EK M C G) (i : ℕ) :
    PMF Bool :=
  E.keyGen.bind fun k => (A k.1 k.2.2).bind fun Q => runHyb E (hybSel i) k.1 k.2.2 0 [] Q

/-- **Theorem.** The single-challenge experiment of `hybAdversary A i` with bit `b` is the hybrid
`H_{i + b}`. -/
theorem cpaExp_hybAdversary [Inhabited M] (E : HEScheme PK SK EK M C G)
    (A : CPADAdversary PK EK M C G) (i : ℕ) (b : Bool) :
    cpaExp E.toPKE (hybAdversary E A i) b = hybExp E A (if b then i + 1 else i) := by
  simp only [cpaExp, hybExp, HEScheme.toPKE, hybAdversary, PMF.bind_map]
  congr 1; funext k
  simp only [Function.comp_def, PMF.bind_bind, PMF.bind_map]
  congr 1; funext Q
  rw [← runPre_bind_postChal E i k.1 k.2.2 b Q 0 [] (Nat.zero_le _)]
  congr 1; funext r
  rcases r with p | ⟨m₀, m₁, kc, S⟩
  · simp [postChal, PMF.bind_const]
  · simp [postChal]

/-- **Theorem** (hybrid argument). If every strategy of `A` makes no `D` query and at most `n`
`E` queries, the IND-CPA^D advantage of `A` (i.e. its [LMSS22, Definition 13] IND-CPA
advantage) is at most `Σ_{i<n} cpaAdv(hybAdversary A i)`. -/
theorem indcpaDAdv_le_sum_cpaAdv [Inhabited M] (E : HEScheme PK SK EK M C G)
    (A : CPADAdversary PK EK M C G) (n : ℕ)
    (hA : ∀ pk ek, ∀ Q ∈ (A pk ek).support, EncBound n Q) :
    indcpaDAdv E A ≤ ∑ i ∈ Finset.range n, cpaAdv E.toPKE (hybAdversary E A i) := by
  have h0 : indcpaDExp E A false = hybExp E A 0 := by
    simp only [indcpaDExp, hybExp]
    congr 1; funext k
    refine pmf_bind_congr_support _ fun Q hQ => ?_
    rw [runOracles_eq_runHyb E false k.1 k.2.1 k.2.2 n Q 0 [] (hA _ _ Q hQ)]
    exact runHyb_congr E k.1 k.2.2 Q 0 [] fun j' _ => by simp [hybSel]
  have hn : indcpaDExp E A true = hybExp E A n := by
    simp only [indcpaDExp, hybExp]
    congr 1; funext k
    refine pmf_bind_congr_support _ fun Q hQ => ?_
    rw [runOracles_eq_runHyb E true k.1 k.2.1 k.2.2 n Q 0 [] (hA _ _ Q hQ)]
    exact (runHyb_lt_eq_true E k.1 k.2.2 n n Q 0 [] (hA _ _ Q hQ) (by omega)).symm
  have hstep : ∀ i, cpaAdv E.toPKE (hybAdversary E A i)
      = |probTrue (hybExp E A i) - probTrue (hybExp E A (i + 1))| := by
    intro i
    simp only [cpaAdv, cpaExp_hybAdversary]
    simp
  simp only [indcpaDAdv, h0, hn, hstep]
  exact abs_sub_le_sum_range (fun i => probTrue (hybExp E A i)) n

/-- **Corollary.** If every `hybAdversary A i` has single-challenge advantage at most `ε`, the
IND-CPA^D advantage of `A` is at most `n·ε`. -/
theorem indcpaDAdv_le_mul [Inhabited M] (E : HEScheme PK SK EK M C G)
    (A : CPADAdversary PK EK M C G) (n : ℕ)
    (hA : ∀ pk ek, ∀ Q ∈ (A pk ek).support, EncBound n Q) {ε : ℝ}
    (hε : ∀ i < n, cpaAdv E.toPKE (hybAdversary E A i) ≤ ε) :
    indcpaDAdv E A ≤ n * ε := by
  refine (indcpaDAdv_le_sum_cpaAdv E A n hA).trans ?_
  calc ∑ i ∈ Finset.range n, cpaAdv E.toPKE (hybAdversary E A i)
      ≤ ∑ _i ∈ Finset.range n, ε :=
        Finset.sum_le_sum fun i hi => hε i (Finset.mem_range.1 hi)
    _ = n * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end FheSchemes
