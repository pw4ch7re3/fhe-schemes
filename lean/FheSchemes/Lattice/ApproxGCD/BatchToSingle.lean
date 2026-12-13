/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ApproxGCD.BatchDecisional

/-!
# From the `ℓ`-decisional to the `1`-decisional problem ([CLT13, App. C, Lemma 11])

[CLT13, Lemma 11]: "The `ℓ`-decisional-Approximate-GCD problem is hard if the
`1`-decisional-Approximate-GCD problem is hard." The reduction `A_1` puts the prime `p` of its
instance at a random position `i_0` among `ℓ − 1` primes it draws itself, simulates the
`ℓ`-oracle through the identity (eq. (20))

  `CRT_{q_0,(p_i)}(q, u_0, …, u_{ℓ−1}) = CRT_{q_0·p_{i_0},(p_i)_{i≠i_0}}(CRT_{q_0,p_{i_0}}(q, u_{i_0}), (u_i)_{i≠i_0})`

and turns its challenge into a hybrid one.

As stated in [CLT13], KeyGen draws `q_0 ← [0, 2^γ/∏ p_i)`, a range that depends on all the
primes; `A_1` does not know `p` and cannot produce `q_0` with this law given the other primes.
Following [KLYC13, Lemma 3] (cited for this step by [CLT14, Lemma 4]) we take `q_0` independent
of the primes: a `2^{λ²}`-rough `q_0 ← (0, Q)` (`pqDistQ`). This file proves the CRT identity
(`crt_insertNth`) and the oracle splitting it gives (`oracleO_insertNth`).
-/

namespace FheSchemes.ApproxGCD

open PMF Finset

/-- `2^{λ²}`-rough `q_0 ∈ (0, Q)`, independent of the primes ([KLYC13, §3.2]). -/
def roughQ (Q lam : ℕ) : Finset ℕ :=
  (range Q).filter fun q => 0 < q ∧ Rough (2 ^ (lam ^ 2)) q

/-- The law of `(p⃗, q_0)` with `q_0` independent of `p⃗`. -/
noncomputable def pqDistQ (η ℓ Q lam : ℕ) : PMF ((Fin ℓ → ℕ) × ℕ) :=
  (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
    (unifFinset (roughQ Q lam) 1).map fun q0 => (p, q0)

section CRT
variable {n : ℕ} {q0 p : ℕ} {others : Fin n → ℕ} {i0 : Fin (n + 1)}

lemma crtModuli_pair (hm : CRTModuli (Fin.cons q0 (Fin.insertNth i0 p others) :
    Fin (n + 2) → ℕ)) : CRTModuli (Fin.cons q0 (fun _ : Fin 1 => p) : Fin 2 → ℕ) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hm.1 0
    · simpa using hm.1 i0.succ
  · have h := hm.2 (show (0 : Fin (n + 2)) ≠ i0.succ from (Fin.succ_ne_zero _).symm)
    simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_same] at h
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simpa [Function.onFun] using h
    · simpa [Function.onFun] using h.symm
    · exact absurd (by rw [Subsingleton.elim k k']) hij

lemma crtModuli_rest (hm : CRTModuli (Fin.cons q0 (Fin.insertNth i0 p others) :
    Fin (n + 2) → ℕ)) : CRTModuli (Fin.cons (q0 * p) others : Fin (n + 1) → ℕ) := by
  have hcop : ∀ a b : Fin (n + 2), a ≠ b → Nat.Coprime
      ((Fin.cons q0 (Fin.insertNth i0 p others) : Fin (n + 2) → ℕ) a)
      ((Fin.cons q0 (Fin.insertNth i0 p others) : Fin (n + 2) → ℕ) b) := fun a b h => hm.2 h
  have hne : ∀ j, (i0.succAbove j).succ ≠ 0 := fun j => Fin.succ_ne_zero _
  have hne' : ∀ j, (i0.succAbove j).succ ≠ i0.succ := fun j h =>
    Fin.succAbove_ne i0 j (Fin.succ_injective _ h)
  have hq0 : 0 < q0 := by simpa using hm.1 0
  have hp0 : 0 < p := by simpa using hm.1 i0.succ
  have ho0 : ∀ j, 0 < others j := fun j => by simpa using hm.1 (i0.succAbove j).succ
  have hcq : ∀ j, Nat.Coprime q0 (others j) := fun j => by
    simpa using hcop 0 _ (hne j).symm
  have hcp : ∀ j, Nat.Coprime p (others j) := fun j => by
    simpa using hcop i0.succ _ (hne' j).symm
  have hco : ∀ j j', j ≠ j' → Nat.Coprime (others j) (others j') := fun j j' h => by
    simpa using hcop (i0.succAbove j).succ (i0.succAbove j').succ fun h' =>
      h (Fin.succAbove_right_injective (Fin.succ_injective _ h'))
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using Nat.mul_pos hq0 hp0
    · simpa using ho0 k
  · revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simpa [Function.onFun] using Nat.Coprime.mul_left (hcq k') (hcp k')
    · simpa [Function.onFun] using (Nat.Coprime.mul_left (hcq k) (hcp k)).symm
    · simpa [Function.onFun] using hco k k' fun h => hij (by rw [h])

/-- **Eq. (20)** of [CLT13]: the CRT over `(q_0, p_0, …, p_{ℓ−1})` through the CRT over
`(q_0, p_{i_0})`. -/
theorem crt_insertNth (hm : CRTModuli (Fin.cons q0 (Fin.insertNth i0 p others) :
    Fin (n + 2) → ℕ)) (a0 : ℤ) (a : Fin (n + 1) → ℤ) :
    crt (Fin.cons q0 (Fin.insertNth i0 p others)) (Fin.cons a0 a) =
      crt (Fin.cons (q0 * p) others) (Fin.cons
        (crt (Fin.cons q0 (fun _ : Fin 1 => p)) (Fin.cons a0 fun _ => a i0))
        fun j => a (i0.succAbove j)) := by
  have h1 := crtModuli_pair hm
  have h2 := crtModuli_rest hm
  set y := crt (Fin.cons q0 (fun _ : Fin 1 => p)) (Fin.cons a0 fun _ => a i0)
  set u := crt (Fin.cons (q0 * p) others) (Fin.cons y fun j => a (i0.succAbove j))
  obtain ⟨u0, u1, hu⟩ := crt_spec h2 (Fin.cons y fun j => a (i0.succAbove j))
  have hy0 : y ≡ a0 [ZMOD q0] := by simpa using crt_modEq h1 (Fin.cons a0 fun _ => a i0) 0
  have hy1 : y ≡ a i0 [ZMOD p] := by simpa using crt_modEq h1 (Fin.cons a0 fun _ => a i0) 1
  have huy : u ≡ y [ZMOD (q0 * p : ℕ)] := by simpa using hu 0
  refine crt_unique hm (a := Fin.cons a0 a) u0 ?_ fun i => ?_
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove _ i0]
    rw [Fin.prod_univ_succ] at u1
    simpa [mul_assoc] using u1
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
      exact (Int.ModEq.of_mul_right (p : ℤ) (by exact_mod_cast huy)).trans hy0
    · simp only [Fin.cons_succ]
      rcases Fin.eq_self_or_eq_succAbove i0 k with rfl | ⟨j, rfl⟩
      · simp only [Fin.insertNth_apply_same]
        exact (Int.ModEq.of_mul_left (q0 : ℤ) (by exact_mod_cast huy)).trans hy1
      · simp only [Fin.insertNth_apply_succAbove]
        simpa using hu j.succ

/-- **The simulated oracle** ([CLT13, App. C]): an answer of `O_{q_0,(p_i)}(v)` is an answer
`y` of `O_{q_0,p_{i_0}}(v_{i_0})` completed by CRT with fresh noises for the other primes. -/
theorem oracleO_insertNth (hm : CRTModuli (Fin.cons q0 (Fin.insertNth i0 p others) :
    Fin (n + 2) → ℕ)) (ρ : ℕ) (v : Fin (n + 1) → ℤ) :
    oracleO ρ q0 (Fin.insertNth i0 p others) v =
      (oracleO ρ q0 (fun _ : Fin 1 => p) fun _ => v i0).bind fun y =>
        (uniform (Fin n → Fin (rCount ρ))).map fun r =>
          crt (Fin.cons (q0 * p) others)
            (Fin.cons y fun j => v (i0.succAbove j) + 2 * noiseOf ρ (r j)) := by
  have hq0 : q0 ≠ 0 := by have := hm.1 0; simp at this; omega
  haveI : NeZero q0 := ⟨hq0⟩
  unfold oracleO
  rw [dif_neg hq0, dif_neg hq0]
  rw [uniform_prod (α := Fin q0) (β := Fin (n + 1) → Fin (rCount ρ)),
    uniform_prod (α := Fin q0) (β := Fin 1 → Fin (rCount ρ)),
    ← uniform_map_equiv (Fin.insertNthEquiv (fun _ => Fin (rCount ρ)) i0),
    ← uniform_map_equiv (Equiv.funUnique (Fin 1) (Fin (rCount ρ))).symm,
    uniform_prod (α := Fin (rCount ρ)) (β := Fin n → Fin (rCount ρ))]
  simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def]
  congr 1; funext q; congr 1; funext r0
  congr 1; funext r
  rw [crt_insertNth hm]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

end CRT

/-! ### Hybrid secrets -/

/-- The hybrid secret with `v_i = 0` for `i < j` and `v_i ← {0,1}` for `i ⩾ j`. -/
noncomputable def vHybM (m j : ℕ) : PMF (Fin m → ℤ) :=
  (uniform (Fin m → Fin 2)).map fun u i => if (i : ℕ) < j then 0 else ((u i : ℕ) : ℤ)

lemma vHybM_zero (m : ℕ) : vHybM m 0 = vSecret m true := by
  simp [vHybM, vSecret]

lemma vHybM_all (m : ℕ) : vHybM m m = vSecret m false := by
  have h : (fun (u : Fin m → Fin 2) (i : Fin m) => if (i : ℕ) < m then (0 : ℤ) else ((u i : ℕ) : ℤ))
      = fun _ => 0 := by
    funext u i; simp [i.isLt]
  simp only [vHybM, vSecret, h, Bool.false_eq_true, ↓reduceIte]
  exact PMF.map_const _ _

/-- The bits of `A_1`'s hybrid challenge at the positions `i ≠ i_0`: `0` below `i_0`, random
above. -/
def maskW {n : ℕ} (i0 : Fin (n + 1)) (u : Fin n → Fin 2) : Fin n → ℤ :=
  fun k => if ((i0.succAbove k : ℕ) < i0) then 0 else ((u k : ℕ) : ℤ)

/-- The hybrid challenge of `A_1`: `v_{i_0} = v_b` of the `1`-instance. `b = 0` gives the hybrid
with threshold `i_0 + 1`, `b = 1` the one with threshold `i_0` ([CLT13, App. C]). -/
theorem vHybM_split {n : ℕ} (i0 : Fin (n + 1)) (b : Bool) :
    ((vSecret 1 b).bind fun v1 => (uniform (Fin n → Fin 2)).map fun u =>
      Fin.insertNth i0 (v1 0) (maskW i0 u)) =
      vHybM (n + 1) (if b then (i0 : ℕ) else i0 + 1) := by
  have hR : ∀ j : ℕ, vHybM (n + 1) j = (uniform (Fin 2)).bind fun a =>
      (uniform (Fin n → Fin 2)).map fun (u : Fin n → Fin 2) (i : Fin (n + 1)) =>
        if (i : ℕ) < j then (0 : ℤ) else
          ((Fin.insertNth (α := fun _ => Fin 2) i0 a u i : ℕ) : ℤ) := fun j => by
    rw [vHybM, ← uniform_map_equiv (Fin.insertNthEquiv (fun _ => Fin 2) i0), uniform_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.insertNthEquiv_apply]
  have hpt : ∀ (j : ℕ) (a : Fin 2) (c : ℤ) (u : Fin n → Fin 2),
      (j = i0 + 1 ∧ c = 0 ∨ j = i0 ∧ c = ((a : ℕ) : ℤ)) →
      (fun i : Fin (n + 1) => if (i : ℕ) < j then (0 : ℤ) else
        ((Fin.insertNth (α := fun _ => Fin 2) i0 a u i : ℕ) : ℤ)) =
        Fin.insertNth i0 c (maskW i0 u) := by
    intro j a c u hj
    funext i
    rcases Fin.eq_self_or_eq_succAbove i0 i with rfl | ⟨k, rfl⟩
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hne : (i0.succAbove k : ℕ) ≠ i0 := fun h => Fin.succAbove_ne i0 k (Fin.ext h)
      simp only [Fin.insertNth_apply_succAbove, maskW]
      rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · by_cases h : (i0.succAbove k : ℕ) < i0
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      · rfl
  cases b
  · simp only [vSecret, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    rw [hR]
    refine (PMF.bind_const (uniform (Fin 2)) _).symm.trans ?_
    congr 1; funext a; congr 1; funext u
    exact (hpt _ a 0 u (Or.inl ⟨rfl, rfl⟩)).symm
  · simp only [vSecret, ↓reduceIte, PMF.bind_map]
    rw [hR, ← uniform_map_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    simp only [Function.comp_apply, Equiv.funUnique_symm_apply, uniqueElim_const]
    refine congrArg (fun f => PMF.map f _) (funext fun u => ?_)
    exact (hpt _ a _ u (Or.inr ⟨rfl, rfl⟩)).symm

end FheSchemes.ApproxGCD
