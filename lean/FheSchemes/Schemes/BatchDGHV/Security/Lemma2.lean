/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.GameB1

/-!
# Lemma 2 of [CLT13]: IND-CPA security from the decisional ℓ-AGCD problem

[CLT13, §3.4, Lemma 2]: the batch DGHV scheme is semantically secure under the error-free
decisional ℓ-AGCD assumption (Definition 3). For an IND-CPA adversary `A` the reductions
`B_β = advB ρ' α' A β` (encrypting `m_β`) satisfy

  `Adv^{CPA}(A) ⩽ Adv(B_0) + Adv(B_1) + 2·(ε_A + Pr[bad]) + 2·(ε_B + Pr[bad])`,

where `ε_A = epsG3 + epsB0` (Games₀ → ₃ and the extra smudging for `B` with `v = 0`),
`ε_B = eps1` (`B` with `v ← {0,1}^ℓ` hides `m`), and `bad` is the event that the sampled
`(q_0, p_1, …, p_ℓ)` are not pairwise coprime (then the CRT structure used by the games fails).

The paper's proof is a sketch of the same hybrid argument; the corrections made here
(Lemma 8/9 constants, the smudging of the oracle noise in Game₄, the carry in Game₆, the event
`bad`, and the roughness condition `2(2^α − 1) < 2^{λ²}` needed by Lemma 9) are recorded in the
docstrings of the files of this folder.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- The law of `(p⃗, q_0)` in KeyGen and in Definition 3. -/
noncomputable def pqDist (γ η lam ℓ : ℕ) : PMF ((Fin ℓ → ℕ) × ℕ) :=
  (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
    (unifFinset (roughSet γ lam (∏ j, p j)) 1).map fun q0 => (p, q0)

open Classical in
/-- `Pr_D[(q_0, p⃗)` are not pairwise coprime moduli`]`. -/
noncomputable def badD (D : PMF ((Fin ℓ → ℕ) × ℕ)) : ENNReal :=
  ∑' x, if CRTModuli (mods x.2 x.1) then 0 else D x

/-- `Pr[(q_0, p⃗)` are not pairwise coprime moduli`]` for KeyGen's `(p⃗, q_0)`. -/
noncomputable abbrev badPQ (γ η lam ℓ : ℕ) : ENNReal := badD (pqDist γ η lam ℓ)

/-- KeyGen with `(p⃗, q_0) ← D` (the rest as in [CLT13, §3.1]). -/
noncomputable def keyGenD (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ ρ' : ℕ) :
    PMF (PublicKey ℓ τ × (Fin ℓ → ℕ)) :=
  D.bind fun x => (keyCoinsDist x.2 ρ ρ' ℓ τ).map fun k => (keyOf ρ' x.1 x.2 k, x.1)

/-- The scheme with `(p⃗, q_0) ← D`. -/
noncomputable def pkeD (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ ρ' α α' : ℕ) :
    PKE (PublicKey ℓ τ) (Fin ℓ → ℕ) (Fin ℓ → ZMod 2) ℤ where
  keyGen := keyGenD D ρ ρ'
  enc := encDist α α'

/-- Definition 3 with `(p⃗, q_0) ← D`. -/
noncomputable def efDecExpD {N : ℕ} {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ)
    (B : EFDecAdversary ℓ N σ) (b : Bool) : PMF Bool :=
  D.bind fun x => (vSecret ℓ b).bind fun v => (oracleO ρ x.2 x.1 v).bind fun z =>
    B.queries.bind fun qs => (piDist fun k => oracleO ρ x.2 x.1 (qs.1 k)).bind fun ans =>
      B.guess qs.2 ((x.2 : ℤ) * ∏ j, (x.1 j : ℤ)) z ans

/-- The advantage in Definition 3 with `(p⃗, q_0) ← D`. -/
noncomputable def efDecAdvD {N : ℕ} {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ)
    (B : EFDecAdversary ℓ N σ) : ℝ :=
  |probTrue (efDecExpD D ρ B false) - probTrue (efDecExpD D ρ B true)|

lemma cpaExpD_eq {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ ρ' α α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    cpaExp (pkeD D ρ ρ' α α') A β = D.bind fun x => realExp ρ ρ' α α' x.2 x.1 A β := by
  simp only [cpaExp, pkeD, keyGenD, realExp, expK, PMF.bind_bind, PMF.bind_map, pick]
  rfl

lemma efDecExpD_eq (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ) {N : ℕ} (B : EFDecAdversary ℓ N Unit)
    (b : Bool) : efDecExpD D ρ B b = D.bind fun x => bExp ρ x.2 x.1 B b := rfl

lemma pke_eq_pkeD (γ η ρ ρ' lam α α' : ℕ) :
    pke γ η ρ ρ' lam α α' ℓ τ = pkeD (pqDist γ η lam ℓ) ρ ρ' α α' := by
  simp only [pke, pkeD, keyGenD, keyGen, pqDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]

lemma efDecExp_eq_D (ρ η γ lam : ℕ) {N : ℕ} {σ : Type*} (B : EFDecAdversary ℓ N σ) (b : Bool) :
    efDecExp ρ η γ lam ℓ B b = efDecExpD (pqDist γ η lam ℓ) ρ B b := by
  simp only [efDecExp, efDecExpD, pqDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]

lemma pq_support {γ η lam : ℕ} {x : (Fin ℓ → ℕ) × ℕ} (hx : x ∈ (pqDist γ η lam ℓ).support) :
    x.2 ≤ 2 ^ γ ∧ Rough (2 ^ (lam ^ 2)) x.2 := by
  rw [pqDist, PMF.mem_support_bind_iff] at hx
  obtain ⟨p, -, hx⟩ := hx
  rw [PMF.support_map] at hx
  obtain ⟨q0, hq, rfl⟩ := hx
  by_cases hs : (roughSet γ lam (∏ j, p j)).Nonempty
  · have := mem_support_unifFinset hs hq
    simp only [roughSet, mem_filter, mem_range] at this
    exact ⟨this.1.le, this.2.2.2⟩
  · unfold unifFinset at hq
    rw [dif_neg hs, PMF.support_pure] at hq
    rw [Set.mem_singleton_iff.1 hq]
    exact ⟨Nat.one_le_two_pow, fun r hr => by simp at hr⟩

lemma badD_le_one (D : PMF ((Fin ℓ → ℕ) × ℕ)) : badD D ≤ 1 := by
  unfold badD
  calc _ ≤ ∑' x, D x := ENNReal.tsum_le_tsum fun x => by split_ifs <;> simp
    _ = 1 := PMF.tsum_coe _

/-- Averaging a per-point bound that holds outside an event. -/
theorem tv_bind_good {X β : Type*} (P : PMF X) (F G : X → PMF β) (good : X → Prop)
    [DecidablePred good] (ε : ENNReal) (h : ∀ x ∈ P.support, good x → tv (F x) (G x) ≤ ε) :
    tv (P.bind F) (P.bind G) ≤ ε + ∑' x, if good x then 0 else P x := by
  refine (tv_bind_right_le P F G).trans ?_
  calc ∑' x, P x * tv (F x) (G x) ≤ ∑' x, (P x * ε + if good x then 0 else P x) :=
        ENNReal.tsum_le_tsum fun x => by
          by_cases hx : x ∈ P.support
          · by_cases hg : good x
            · rw [if_pos hg, add_zero]; gcongr; exact h x hx hg
            · rw [if_neg hg]
              refine le_add_left ?_
              calc P x * tv (F x) (G x) ≤ P x * 1 := by gcongr; exact tv_le_one _ _
                _ = P x := mul_one _
          · rw [(PMF.apply_eq_zero_iff P x).2 hx]; simp
    _ = ε + ∑' x, if good x then 0 else P x := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
/-- Averaging over `(p⃗, q_0)` a bound that holds when they are pairwise coprime. -/
theorem tv_bind_pq {β : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (F G : (Fin ℓ → ℕ) × ℕ → PMF β)
    (ε : ENNReal) (h : ∀ x ∈ D.support, CRTModuli (mods x.2 x.1) → tv (F x) (G x) ≤ ε) :
    tv (D.bind F) (D.bind G) ≤ ε + badD D :=
  tv_bind_good _ F G (fun x => CRTModuli (mods x.2 x.1)) ε h

lemma eps9_mono {Y Y' YK m A τ : ℕ} (h : Y ≤ Y') : eps9 Y YK m A τ ≤ eps9 Y' YK m A τ := by
  unfold eps9
  gcongr

lemma epsG3_mono {q0 q0' : ℕ} (ℓ τ ρ ρ' α α' : ℕ) (h : q0 ≤ q0') :
    epsG3 q0 ℓ τ ρ ρ' α α' ≤ epsG3 q0' ℓ τ ρ ρ' α α' := by
  unfold epsG3 epsClaim2
  gcongr
  exact eps9_mono (Nat.mul_le_mul_right _ h)

/-- The bound `ε_A` of Games₀ → ₅ (uniform in `q_0 ⩽ Q`). -/
noncomputable def epsAQ (Q ℓ τ ρ ρ' α α' : ℕ) : ENNReal :=
  epsG3 Q ℓ τ ρ ρ' α α' + epsB0 ℓ τ ρ ρ'

/-- The bound `ε_A` for KeyGen's `q_0 < 2^γ`. -/
noncomputable abbrev epsA (γ ℓ τ ρ ρ' α α' : ℕ) : ENNReal := epsAQ (2 ^ γ) ℓ τ ρ ρ' α α'

lemma neZero_of_crt {q0 : ℕ} {p : Fin ℓ → ℕ} (hm : CRTModuli (mods q0 p)) : NeZero q0 :=
  ⟨by simpa [mods] using (hm.1 0).ne'⟩

/-- **Games₀ → ₅** for fixed `(p⃗, q_0)`: Game₀ is close to `B_β` with `v = 0`. -/
theorem tv_real_bExp0 {σ : Type*} {q0 : ℕ} {p : Fin ℓ → ℕ} (hm : CRTModuli (mods q0 p))
    (Q lam ρ ρ' α α' : ℕ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ)
    (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2)) (hq : q0 ≤ Q) (hr : Rough (2 ^ (lam ^ 2)) q0)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    tv (realExp ρ ρ' α α' q0 p A β) (bExp ρ q0 p (advB ρ' α' A β) false) ≤
      epsAQ Q ℓ τ ρ ρ' α α' := by
  haveI := neZero_of_crt hm
  have hrough : ∀ r, r.Prime → r ∣ q0 → 2 * (2 ^ α - 1) < r := fun r hpr hd =>
    hα.trans_le (hr r (Nat.mem_primeFactors.2 ⟨hpr, hd, NeZero.ne q0⟩))
  rw [realExp_eq hm, bExp_eq]
  calc _ ≤ tv (realJ q0 p ρ ρ' α α') (bJ ρ ρ' α' q0 p (vSecret ℓ false)) := tv_expK_left _ _ _ _ _ _
    _ ≤ tv (realJ q0 p ρ ρ' α α') (game3J q0 p ρ ρ' α') +
          tv (game3J q0 p ρ ρ' α') (bJ ρ ρ' α' q0 p (vSecret ℓ false)) := tv_triangle _ _ _
    _ ≤ epsG3 q0 ℓ τ ρ ρ' α α' + epsB0 ℓ τ ρ ρ' := by
        gcongr
        · exact tv_realJ_game3 hm ρ ρ' α α' hℓ hρ hP hτ hrough
        · rw [tv_comm]; exact tv_bJ0_game3 hm ρ ρ' α'
    _ ≤ _ := by unfold epsAQ; gcongr; exact epsG3_mono ℓ τ ρ ρ' α α' hq

/-- The ideal game for `(p⃗, q_0)` (a dummy one if `q_0 = 0`). -/
noncomputable def idealPQ {σ : Type*} (ρ ρ' α' : ℕ) (x : (Fin ℓ → ℕ) × ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) : PMF Bool :=
  if h : x.2 = 0 then PMF.pure false else
    haveI : NeZero x.2 := ⟨h⟩
    idealExp x.2 x.1 ρ ρ' α' A β

lemma idealPQ_indep {σ : Type*} (ρ ρ' α' : ℕ) (x : (Fin ℓ → ℕ) × ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) :
    idealPQ ρ ρ' α' x A true = idealPQ ρ ρ' α' x A false := by
  unfold idealPQ
  split_ifs with h
  · rfl
  · haveI : NeZero x.2 := ⟨h⟩
    exact idealExp_indep ρ ρ' α' A

/-- `tv(P, Q) ⩽ ε` gives `|Pr_P[1] − Pr_Q[1]| ⩽ ε`. -/
lemma abs_probTrue_le_of_tv {P Q : PMF Bool} {ε : ENNReal} (hε : ε ≠ ⊤) (h : tv P Q ≤ ε) :
    |probTrue P - probTrue Q| ≤ ε.toReal :=
  (abs_probTrue_sub_le P Q).trans (ENNReal.toReal_mono hε h)

/-- **Lemma 2** ([CLT13, §3.4]) for any law `D` of `(p⃗, q_0)` with `q_0 ⩽ Q` and
`q_0` `2^{λ²}`-rough: IND-CPA security of batch DGHV with KeyGen on `D` from Definition 3 on the
same `D`, with the reductions `B_β = advB ρ' α' A β`. -/
theorem lemma_2_gen {σ : Type*} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (Q lam ρ ρ' α α' : ℕ)
    (hD : ∀ x ∈ D.support, x.2 ≤ Q ∧ Rough (2 ^ (lam ^ 2)) x.2)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ) (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2)) :
    cpaAdv (pkeD D ρ ρ' α α') A ≤
      efDecAdvD D ρ (advB ρ' α' A false) + efDecAdvD D ρ (advB ρ' α' A true) +
        2 * (epsAQ Q ℓ τ ρ ρ' α α' + badD D).toReal + 2 * (eps1 ℓ ρ ρ' + badD D).toReal := by
  classical
  have hbad := ne_top_of_le_ne_top ENNReal.one_ne_top (badD_le_one D)
  have hfA : epsAQ Q ℓ τ ρ ρ' α α' + badD D ≠ ⊤ := by
    unfold epsAQ epsG3 epsB0; finiteness
  have hfB : eps1 ℓ ρ ρ' + badD D ≠ ⊤ := by unfold eps1; finiteness
  -- `Game₀ ≈ B_β(v = 0)`
  have hA : ∀ β, |probTrue (cpaExp (pkeD D ρ ρ' α α') A β) -
      probTrue (efDecExpD D ρ (advB ρ' α' A β) false)| ≤
        (epsAQ Q ℓ τ ρ ρ' α α' + badD D).toReal := fun β => by
    refine abs_probTrue_le_of_tv hfA ?_
    rw [cpaExpD_eq, efDecExpD_eq]
    refine tv_bind_pq D _ _ _ fun x hx hm => ?_
    obtain ⟨hq, hr⟩ := hD x hx
    exact tv_real_bExp0 hm Q lam ρ ρ' α α' hℓ hρ hP hτ hα hq hr A β
  -- `B_β(v ← {0,1}^ℓ) ≈ ideal`
  have hB : ∀ β, |probTrue (efDecExpD D ρ (advB ρ' α' A β) true) -
      probTrue (D.bind fun x => idealPQ ρ ρ' α' x A β)| ≤ (eps1 ℓ ρ ρ' + badD D).toReal :=
    fun β => by
    refine abs_probTrue_le_of_tv hfB ?_
    rw [efDecExpD_eq]
    refine tv_bind_pq D _ _ _ fun x _ hm => ?_
    haveI := neZero_of_crt hm
    rw [idealPQ, dif_neg (NeZero.ne x.2)]
    exact tv_bExp1_ideal hm ρ ρ' α' A β
  have hI : (D.bind fun x => idealPQ ρ ρ' α' x A true) =
      D.bind fun x => idealPQ ρ ρ' α' x A false := by
    simp only [idealPQ_indep]
  have hA0 := hA false; have hA1 := hA true; have hB0 := hB false; have hB1 := hB true
  rw [hI] at hB1
  unfold cpaAdv efDecAdvD
  rw [abs_le] at hA0 hA1 hB0 hB1 ⊢
  have e0 := le_abs_self (probTrue (efDecExpD D ρ (advB ρ' α' A false) false) -
    probTrue (efDecExpD D ρ (advB ρ' α' A false) true))
  have e0' := neg_abs_le (probTrue (efDecExpD D ρ (advB ρ' α' A false) false) -
    probTrue (efDecExpD D ρ (advB ρ' α' A false) true))
  have e1 := le_abs_self (probTrue (efDecExpD D ρ (advB ρ' α' A true) false) -
    probTrue (efDecExpD D ρ (advB ρ' α' A true) true))
  have e1' := neg_abs_le (probTrue (efDecExpD D ρ (advB ρ' α' A true) false) -
    probTrue (efDecExpD D ρ (advB ρ' α' A true) true))
  constructor <;> linarith [hA0.1, hA0.2, hA1.1, hA1.2, hB0.1, hB0.2, hB1.1, hB1.2]

/-- **Lemma 2** ([CLT13, §3.4]): IND-CPA security of batch DGHV from the error-free decisional
ℓ-AGCD problem (Definition 3), with the reductions `B_β = advB ρ' α' A β`. -/
theorem lemma_2 {σ : Type*} (γ η ρ ρ' lam α α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (hτ : 1 ≤ τ) (hα : 2 * (2 ^ α - 1) < 2 ^ (lam ^ 2)) :
    cpaAdv (pke γ η ρ ρ' lam α α' ℓ τ) A ≤
      efDecAdv ρ η γ lam ℓ (advB ρ' α' A false) + efDecAdv ρ η γ lam ℓ (advB ρ' α' A true) +
        2 * (epsA γ ℓ τ ρ ρ' α α' + badPQ γ η lam ℓ).toReal +
        2 * (eps1 ℓ ρ ρ' + badPQ γ η lam ℓ).toReal := by
  have h := lemma_2_gen (pqDist γ η lam ℓ) (2 ^ γ) lam ρ ρ' α α' (fun x hx => pq_support hx) A
    hℓ hρ hP hτ hα
  rw [← pke_eq_pkeD] at h
  simpa only [efDecAdvD, efDecAdv, ← efDecExp_eq_D] using h

end FheSchemes.BatchDGHV
