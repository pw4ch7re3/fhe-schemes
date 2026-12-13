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

/-! ### The reduction `A_1` -/

section Reduction
variable {n N : ℕ} {σ : Type*}

/-- `CRT_{M}(y, w_0 + 2r_0, …, w_{n−1} + 2r_{n−1})`: an answer `y` of the `1`-oracle completed with
the coordinates `w` and fresh noises `r` ([CLT13, App. C]). -/
noncomputable def liftAns (ρ : ℕ) (M : Fin (n + 1) → ℕ) (y : ℤ) (w : Fin n → ℤ)
    (r : Fin n → Fin (rCount ρ)) : ℤ :=
  crt M (Fin.cons y fun j => w j + 2 * noiseOf ρ (r j))

/-- **The reduction `A_1`** of [CLT13, App. C, Lemma 11]: from an `ℓ`-adversary `B`
(`ℓ = n + 1`), an adversary against the `1`-decisional problem. It draws `i_0 ← [0, ℓ)` and
`B`'s queries, asks its oracle the `i_0`-th coordinates, then draws the other primes
`(p_i)_{i ≠ i_0}`, hybrid bits and noises and runs `B` on
`x_0 = x_0'·∏_{i≠i_0} p_i`, `z = CRT(z', (v_i + 2r_i)_{i≠i_0})` and the CRT-completed answers. -/
noncomputable def redA1 (η ρ : ℕ) (B : EFDecAdversary (n + 1) N σ) :
    EFDecAdversary 1 N (σ × Fin (n + 1) × (Fin N → Fin (n + 1) → ℤ)) where
  queries := (uniform (Fin (n + 1))).bind fun i0 => B.queries.map fun qs =>
    (fun k _ => qs.1 k i0, qs.2, i0, qs.1)
  guess st x0' z' ans' :=
    (unifFinset (primeTuples η n) fun _ => 2).bind fun others =>
    (uniform (Fin n → Fin 2)).bind fun u =>
    (uniform (Fin n → Fin (rCount ρ))).bind fun rz =>
    (uniform (Fin N → Fin n → Fin (rCount ρ))).bind fun ra =>
      B.guess st.1 (x0' * ∏ j, (others j : ℤ))
        (liftAns ρ (Fin.cons x0'.toNat others) z' (maskW st.2.1 u) rz)
        (fun k => liftAns ρ (Fin.cons x0'.toNat others) (ans' k)
          (fun j => st.2.2 k (st.2.1.succAbove j)) (ra k))

/-- The body of the experiment of Definition 3 for fixed `(p⃗, q_0)` and secret law `V`. -/
noncomputable def expBody {ℓ : ℕ} (ρ : ℕ) (B : EFDecAdversary ℓ N σ) (V : PMF (Fin ℓ → ℤ))
    (x : (Fin ℓ → ℕ) × ℕ) : PMF Bool :=
  V.bind fun v => (oracleO ρ x.2 x.1 v).bind fun z =>
    B.queries.bind fun qs => (piDist fun k => oracleO ρ x.2 x.1 (qs.1 k)).bind fun ans =>
      B.guess qs.2 ((x.2 : ℤ) * ∏ j, (x.1 j : ℤ)) z ans

lemma efDecExpV_eq {ℓ : ℕ} (D : PMF ((Fin ℓ → ℕ) × ℕ)) (ρ : ℕ) (B : EFDecAdversary ℓ N σ)
    (V : PMF (Fin ℓ → ℤ)) : efDecExpV D ρ B V = D.bind (expBody ρ B V) := rfl

/-- The run of `A_1` for fixed `i_0`, `(p, q_0)` and other primes. -/
noncomputable def runA1 (ρ : ℕ) (B : EFDecAdversary (n + 1) N σ) (b : Bool) (i0 : Fin (n + 1))
    (p q0 : ℕ) (others : Fin n → ℕ) : PMF Bool :=
  (vSecret 1 b).bind fun v => (oracleO ρ q0 (fun _ : Fin 1 => p) v).bind fun z' =>
    B.queries.bind fun qs =>
      (piDist fun k => oracleO ρ q0 (fun _ : Fin 1 => p) fun _ => qs.1 k i0).bind fun ans' =>
    (uniform (Fin n → Fin 2)).bind fun u =>
    (uniform (Fin n → Fin (rCount ρ))).bind fun rz =>
    (uniform (Fin N → Fin n → Fin (rCount ρ))).bind fun ra =>
      B.guess qs.2 ((q0 : ℤ) * p * ∏ j, (others j : ℤ))
        (liftAns ρ (Fin.cons (q0 * p) others) z' (maskW i0 u) rz)
        (fun k => liftAns ρ (Fin.cons (q0 * p) others) (ans' k)
          (fun j => qs.1 k (i0.succAbove j)) (ra k))

/-- **Hybrid step** ([CLT13, App. C]): for valid moduli, `A_1`'s run is the `ℓ`-experiment with
primes `p⃗ = (…, p, …)` (`p` at `i_0`) and the hybrid secret of threshold `i_0` (`b = 1`) or
`i_0 + 1` (`b = 0`). -/
theorem runA1_eq (ρ : ℕ) (B : EFDecAdversary (n + 1) N σ) (b : Bool) (i0 : Fin (n + 1))
    {p q0 : ℕ} {others : Fin n → ℕ}
    (hm : CRTModuli (Fin.cons q0 (Fin.insertNth i0 p others) : Fin (n + 2) → ℕ)) :
    runA1 ρ B b i0 p q0 others =
      expBody ρ B (vHybM (n + 1) (if b then (i0 : ℕ) else i0 + 1))
        (Fin.insertNth i0 p others, q0) := by
  rw [expBody, ← vHybM_split]
  simp only [oracleO_insertNth hm, piDist_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp only [← uniform_map_pi, PMF.bind_map, Function.comp_def, Fin.prod_univ_succAbove _ i0,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [runA1]
  simp only [liftAns, mul_assoc]
  simp only [PMF.bind_comm (uniform (Fin n → Fin 2))]
  simp only [PMF.bind_comm (uniform (Fin n → Fin (rCount ρ)))]
  have hv : ∀ v : Fin 1 → ℤ, (fun _ : Fin 1 => v 0) = v := fun v => funext fun i => by
    rw [Subsingleton.elim i 0]
  simp only [hv]

/-- `A_1`'s experiment as a mixture of its runs over `i_0`, `(p, q_0)` and the other primes. -/
theorem efDecExpD_redA1 (η ρ : ℕ) (D : PMF ((Fin 1 → ℕ) × ℕ)) (B : EFDecAdversary (n + 1) N σ)
    (b : Bool) :
    efDecExpD D ρ (redA1 η ρ B) b = (uniform (Fin (n + 1))).bind fun i0 => D.bind fun x =>
      (unifFinset (primeTuples η n) fun _ => 2).bind fun others =>
        runA1 ρ B b i0 (x.1 0) x.2 others := by
  have hp : ∀ p : Fin 1 → ℕ, (fun _ : Fin 1 => p 0) = p := fun p => funext fun i => by
    rw [Subsingleton.elim i 0]
  simp only [efDecExpD, efDecExpV, redA1, runA1, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    Fin.prod_univ_one, hp]
  simp only [← Nat.cast_mul, Int.toNat_natCast]
  simp only [PMF.bind_comm _ (uniform (Fin (n + 1)))]
  simp only [PMF.bind_comm _ (unifFinset (primeTuples η n) fun _ => 2)]

end Reduction

/-! ### Prime tuples and collisions -/

section Collision
variable {η n : ℕ}

lemma mem_primeTuples {ℓ : ℕ} {P : Fin ℓ → ℕ} :
    P ∈ primeTuples η ℓ ↔ (∀ i, P i ∈ etaPrimes η) ∧ Function.Injective P := by
  simp [primeTuples, Fintype.mem_piFinset]

lemma card_primeTuples_one : #(primeTuples η 1) = #(etaPrimes η) := by
  refine card_bij (fun p _ => p 0) (fun p hp => (mem_primeTuples.1 hp).1 0)
    (fun p _ p' _ h => funext fun i => by rw [Subsingleton.elim i 0]; exact h) fun e he => ?_
  exact ⟨fun _ => e, mem_primeTuples.2 ⟨fun _ => he, fun i j _ => Subsingleton.elim i j⟩, rfl⟩

lemma card_filter_coll_le (o : Fin n → ℕ) [DecidablePred fun p : Fin 1 → ℕ => p 0 ∈ Set.range o] :
    #((primeTuples η 1).filter fun p => p 0 ∈ Set.range o) ≤ n := by
  classical
  calc _ ≤ #(univ.image o) := card_le_card_of_injOn (fun p : Fin 1 → ℕ => p 0) (fun p hp => by
          obtain ⟨j, hj⟩ := (mem_filter.1 hp).2
          exact mem_image.2 ⟨j, mem_univ _, hj⟩)
        (fun p _ p' _ h => funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    _ ≤ #(univ : Finset (Fin n)) := card_image_le
    _ = n := by simp

/-- A fixed `n`-tuple catches a uniform `η`-bit prime with probability `⩽ n/|P_η|`. -/
lemma prob_coll_le (o : Fin n → ℕ) (hE : (etaPrimes η).Nonempty) :
    (unifFinset (primeTuples η 1) fun _ => 2).toOuterMeasure {p | p 0 ∈ Set.range o} ≤
      n / #(etaPrimes η) := by
  classical
  have hne : (primeTuples η 1).Nonempty := by
    obtain ⟨e, he⟩ := hE
    exact ⟨fun _ => e, mem_primeTuples.2 ⟨fun _ => he, fun i j _ => Subsingleton.elim i j⟩⟩
  have h := prob_unifFinset (primeTuples η 1) (fun _ => 2) hne {p | p 0 ∈ Set.range o}
  unfold prob at h
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _), h, card_primeTuples_one,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hE.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  gcongr
  exact_mod_cast card_filter_coll_le (η := η) o

/-- Inserting a fresh prime into a tuple of distinct primes. -/
lemma insertNth_mem_primeTuples {p : ℕ} {o : Fin n → ℕ} (i0 : Fin (n + 1))
    (hp : p ∈ etaPrimes η) (ho : o ∈ primeTuples η n) (hc : p ∉ Set.range o) :
    Fin.insertNth i0 p o ∈ primeTuples η (n + 1) := by
  obtain ⟨hoE, hoI⟩ := mem_primeTuples.1 ho
  refine mem_primeTuples.2 ⟨fun i => ?_, fun a b h => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i0 i with rfl | ⟨k, rfl⟩
    · simpa using hp
    · simpa using hoE k
  · rcases Fin.eq_self_or_eq_succAbove i0 a with ha | ⟨ka, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove i0 b with hb | ⟨kb, rfl⟩
    · rw [ha, hb]
    · rw [ha] at h; simp at h; exact absurd ⟨kb, h.symm⟩ hc
    · rw [hb] at h; simp at h; exact absurd ⟨ka, h⟩ hc
    · simp at h; rw [hoI h]

/-- Distinct `η`-bit primes and a `2^{λ²}`-rough `q_0` (with `η ⩽ λ²`) are valid CRT moduli. -/
lemma crtModuli_of_primeTuples {lam q0 : ℕ} {P : Fin n → ℕ} (hη : η ≤ lam ^ 2)
    (hq : 0 < q0 ∧ Rough (2 ^ (lam ^ 2)) q0) (hP : P ∈ primeTuples η n) :
    CRTModuli (Fin.cons q0 P : Fin (n + 1) → ℕ) := by
  obtain ⟨hPE, hPI⟩ := mem_primeTuples.1 hP
  have hpr : ∀ i, (P i).Prime := fun i => (mem_filter.1 (hPE i)).2
  have hlt : ∀ i, P i < 2 ^ (lam ^ 2) := fun i =>
    (mem_Ico.1 (mem_filter.1 (hPE i)).1).2.trans_le (Nat.pow_le_pow_right two_pos hη)
  have hcq : ∀ i, Nat.Coprime q0 (P i) := fun i => by
    refine ((Nat.Prime.coprime_iff_not_dvd (hpr i)).2 fun hd => ?_).symm
    have := hq.2 (P i) (Nat.mem_primeFactors.2 ⟨hpr i, hd, hq.1.ne'⟩)
    exact absurd (hlt i) (not_lt.2 this)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hq.1
    · simpa using (hpr k).pos
  · revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simpa [Function.onFun] using hcq k'
    · simpa [Function.onFun] using (hcq k).symm
    · simpa [Function.onFun] using (Nat.coprime_primes (hpr k) (hpr k')).2
        fun h => hij (by rw [hPI h])

lemma support_pqDistQ {ℓ Q lam : ℕ} (hne : (primeTuples η ℓ).Nonempty)
    {x : (Fin ℓ → ℕ) × ℕ} (hx : x ∈ (pqDistQ η ℓ Q lam).support) :
    x.1 ∈ primeTuples η ℓ ∧ 0 < x.2 ∧ Rough (2 ^ (lam ^ 2)) x.2 := by
  rw [pqDistQ, PMF.mem_support_bind_iff] at hx
  obtain ⟨p, hp, hx⟩ := hx
  rw [PMF.support_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨mem_support_unifFinset hne hp, ?_⟩
  by_cases hR : (roughQ Q lam).Nonempty
  · exact (mem_filter.1 (mem_support_unifFinset hR hq)).2
  · rw [unifFinset, dite_eq_right (fun h => absurd h hR), PMF.support_pure] at hq
    rw [Set.mem_singleton_iff.1 hq]
    exact ⟨one_pos, fun r hr => by simp at hr⟩

lemma pqDistQ_fst {ℓ Q lam : ℕ} :
    (pqDistQ η ℓ Q lam).map Prod.fst = unifFinset (primeTuples η ℓ) fun _ => 2 := by
  have h : ∀ a : Fin ℓ → ℕ, (unifFinset (roughQ Q lam) 1).map (fun _ => a) = PMF.pure a :=
    fun a => PMF.map_const _ a
  simp only [pqDistQ, PMF.map_bind, PMF.map_comp, Function.comp_def, h, PMF.bind_pure]

end Collision

end FheSchemes.ApproxGCD
