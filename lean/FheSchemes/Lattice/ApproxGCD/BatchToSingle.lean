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
of the primes: a `2^{λ²}`-rough `q_0 ← (0, Q)` (`pqDistQ`).

* `crt_insertNth` (eq. (20)), `oracleO_insertNth`: the simulated oracle.
* `vHybM`, `vHybM_split`: the hybrid secrets `(0, …, 0, v_{j}, …, v_{ℓ−1})`.
* `redA1`, `runA1_eq`: the reduction and the hybrid step for valid moduli.
* `tv_insLaw`, `tv_runA1_hyb`: `A_1`'s primes collide with `p` with probability `⩽ (ℓ−1)/|P_η|`.
* `lemma_11`: `Adv_ℓ(B) ⩽ ℓ·(Adv_1(A_1) + 4(ℓ−1)/|P_η|)`.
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

/-! ### The distance to the hybrid experiments -/

section Hybrid
variable {η n : ℕ}

/-- The law of `A_1`'s primes: `p` at `i_0`, its own `n` distinct primes elsewhere. -/
noncomputable def insLaw (η : ℕ) (i0 : Fin (n + 1)) : PMF (Fin (n + 1) → ℕ) :=
  (unifFinset (primeTuples η 1) fun _ => 2).bind fun p =>
    (unifFinset (primeTuples η n) fun _ => 2).map fun o => Fin.insertNth i0 (p 0) o

lemma removeNth_mem_primeTuples {P : Fin (n + 1) → ℕ} (i0 : Fin (n + 1))
    (hP : P ∈ primeTuples η (n + 1)) : (fun j => P (i0.succAbove j)) ∈ primeTuples η n := by
  obtain ⟨hE, hI⟩ := mem_primeTuples.1 hP
  exact mem_primeTuples.2 ⟨fun j => hE _, fun j j' h => Fin.succAbove_right_injective (hI h)⟩

lemma single_mem_primeTuples {P : Fin (n + 1) → ℕ} (i0 : Fin (n + 1))
    (hP : P ∈ primeTuples η (n + 1)) : (fun _ : Fin 1 => P i0) ∈ primeTuples η 1 :=
  mem_primeTuples.2 ⟨fun _ => (mem_primeTuples.1 hP).1 i0, fun i j _ => Subsingleton.elim i j⟩

lemma card_primeTuples_succ_le (i0 : Fin (n + 1)) :
    #(primeTuples η (n + 1)) ≤ #(primeTuples η 1) * #(primeTuples η n) := by
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun P => ((fun _ => P i0 : Fin 1 → ℕ), fun j => P (i0.succAbove j)))
    (fun P hP => mem_product.2 ⟨single_mem_primeTuples i0 hP, removeNth_mem_primeTuples i0 hP⟩)
    (fun P _ P' _ h => ?_)
  simp only [Prod.mk.injEq] at h
  rw [← Fin.insertNth_self_removeNth i0 P, ← Fin.insertNth_self_removeNth i0 P',
    congrFun h.1 0]
  exact congrArg _ h.2

lemma insLaw_apply_le (i0 : Fin (n + 1)) {P : Fin (n + 1) → ℕ}
    (hP : P ∈ primeTuples η (n + 1)) :
    insLaw η i0 P ≤ unifFinset (primeTuples η (n + 1)) (fun _ => 2) P := by
  rw [unifFinset_apply_of_mem _ hP, insLaw, PMF.bind_apply, tsum_eq_single (fun _ => P i0)]
  · rw [PMF.map_apply, tsum_eq_single (fun j => P (i0.succAbove j))]
    · have hPeq : P = Fin.insertNth i0 ((fun _ : Fin 1 => P i0) 0) fun j => P (i0.succAbove j) :=
        (Fin.insertNth_self_removeNth i0 P).symm
      rw [if_pos hPeq, unifFinset_apply_of_mem _ (single_mem_primeTuples i0 hP),
        unifFinset_apply_of_mem _ (removeNth_mem_primeTuples i0 hP),
        ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      refine ENNReal.inv_le_inv.2 ?_
      exact_mod_cast card_primeTuples_succ_le i0
    · intro o ho
      rw [if_neg]
      intro h; apply ho; funext j; rw [h]; simp
  · intro p hp
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun o => if_neg ?_)
    intro h; exact hp (funext fun i => by rw [Subsingleton.elim i 0, h]; simp)

/-- `Δ(insLaw, U(distinct primes)) ⩽ n/|P_η|`. -/
lemma primeTuples_nonempty (hne : (primeTuples η (n + 1)).Nonempty) :
    (primeTuples η n).Nonempty ∧ (primeTuples η 1).Nonempty ∧ (etaPrimes η).Nonempty := by
  obtain ⟨P, hP⟩ := hne
  exact ⟨⟨_, removeNth_mem_primeTuples 0 hP⟩, ⟨_, single_mem_primeTuples 0 hP⟩,
    ⟨_, (mem_primeTuples.1 hP).1 0⟩⟩

theorem tv_insLaw (i0 : Fin (n + 1)) (hne : (primeTuples η (n + 1)).Nonempty) :
    tv (insLaw η i0) (unifFinset (primeTuples η (n + 1)) fun _ => 2) ≤ n / #(etaPrimes η) := by
  classical
  obtain ⟨hn, h1, hE⟩ := primeTuples_nonempty hne
  refine (tv_le_of_le_on _ _ (· ∈ primeTuples η (n + 1)) fun P hP =>
    insLaw_apply_le i0 hP).trans ?_
  rw [tsum_ite_eq_toOuterMeasure]
  have h : insLaw η i0 = (unifFinset (primeTuples η n) fun _ => 2).bind fun o =>
      (unifFinset (primeTuples η 1) fun _ => 2).map fun p => Fin.insertNth i0 (p 0) o := by
    simp only [insLaw, ← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  rw [h]
  refine toOuterMeasure_bind_le _ _ _ fun o ho => ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ ?_).trans (prob_coll_le o hE)
  rintro p ⟨hp, hps⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hp ⊢
  by_contra hc
  exact hp (insertNth_mem_primeTuples i0 ((mem_primeTuples.1 (mem_support_unifFinset h1 hps)).1 0)
    (mem_support_unifFinset hn ho) hc)

/-- The `ℓ`-experiment on `A_1`'s primes `(…, p, …)` is close to the one on distinct primes. -/
lemma tv_insLaw_exp {N : ℕ} {σ : Type*} (Q lam ρ : ℕ) (i0 : Fin (n + 1))
    (hne : (primeTuples η (n + 1)).Nonempty) (B : EFDecAdversary (n + 1) N σ)
    (V : PMF (Fin (n + 1) → ℤ)) :
    tv ((pqDistQ η 1 Q lam).bind fun x => (unifFinset (primeTuples η n) fun _ => 2).bind
        fun o => expBody ρ B V (Fin.insertNth i0 (x.1 0) o, x.2))
      (efDecExpV (pqDistQ η (n + 1) Q lam) ρ B V) ≤ n / #(etaPrimes η) := by
  have hL : ((pqDistQ η 1 Q lam).bind fun x => (unifFinset (primeTuples η n) fun _ => 2).bind
        fun o => expBody ρ B V (Fin.insertNth i0 (x.1 0) o, x.2)) =
      ((insLaw η i0).bind fun P => (unifFinset (roughQ Q lam) 1).map fun q0 => (P, q0)).bind
        (expBody ρ B V) := by
    simp only [pqDistQ, insLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    congr 1; funext p
    exact PMF.bind_comm _ _ _
  rw [hL, efDecExpV_eq]
  refine (tv_bind_left _ _ _).trans ((tv_bind_left _ _ _).trans (tv_insLaw i0 hne))

/-- **`A_1` versus the hybrid** ([CLT13, App. C]) for a fixed `i_0`: distance `⩽ 2n/|P_η|`. -/
theorem tv_runA1_hyb {N : ℕ} {σ : Type*} (Q lam ρ : ℕ) (hη : η ≤ lam ^ 2)
    (hne : (primeTuples η (n + 1)).Nonempty) (B : EFDecAdversary (n + 1) N σ) (b : Bool)
    (i0 : Fin (n + 1)) :
    tv ((pqDistQ η 1 Q lam).bind fun x => (unifFinset (primeTuples η n) fun _ => 2).bind
        fun o => runA1 ρ B b i0 (x.1 0) x.2 o)
      (efDecExpV (pqDistQ η (n + 1) Q lam) ρ B (vHybM (n + 1) (if b then (i0 : ℕ) else i0 + 1)))
      ≤ n / #(etaPrimes η) + n / #(etaPrimes η) := by
  classical
  obtain ⟨hn, h1, hE⟩ := primeTuples_nonempty hne
  refine (tv_triangle _ _ _).trans (add_le_add ?_ (tv_insLaw_exp Q lam ρ i0 hne B _))
  rw [PMF.bind_comm (pqDistQ η 1 Q lam), PMF.bind_comm (pqDistQ η 1 Q lam)]
  refine tv_bind_right _ _ _ fun o ho => ?_
  have ho' := mem_support_unifFinset hn ho
  refine (tv_bind_good _ _ _ (fun x => x.1 0 ∉ Set.range o) 0 fun x hx hg => ?_).trans ?_
  · obtain ⟨hx1, hq⟩ := support_pqDistQ h1 hx
    rw [runA1_eq ρ B b i0 (crtModuli_of_primeTuples hη hq (insertNth_mem_primeTuples i0
      ((mem_primeTuples.1 hx1).1 0) ho' hg)), tv_self]
  · rw [zero_add, tsum_ite_eq_toOuterMeasure]
    simp only [not_not]
    rw [show {x : (Fin 1 → ℕ) × ℕ | x.1 0 ∈ Set.range o} =
      Prod.fst ⁻¹' {p | p 0 ∈ Set.range o} from rfl, ← PMF.toOuterMeasure_map_apply, pqDistQ_fst]
    exact prob_coll_le o hE

end Hybrid

/-! ### Lemma 11 -/

/-- **Lemma 11** ([CLT13, App. C]), for `q_0` independent of the primes ([KLYC13, Lemma 3]):
an adversary `B` against the `ℓ`-decisional problem (`ℓ = n + 1`) gives the adversary
`A_1 = redA1 η ρ B` against the `1`-decisional problem with
`Adv_ℓ(B) ⩽ ℓ·(Adv_1(A_1) + 4(ℓ−1)/|P_η|)`, `|P_η|` the number of `η`-bit primes. The
`4(ℓ−1)/|P_η|` accounts for `A_1`'s own primes colliding with the secret one, which the paper
leaves implicit. `η ⩽ λ²` makes a `2^{λ²}`-rough `q_0` coprime to the primes. -/
theorem lemma_11 {η n N : ℕ} {σ : Type*} (Q lam ρ : ℕ) (hη : η ≤ lam ^ 2)
    (hne : (primeTuples η (n + 1)).Nonempty) (B : EFDecAdversary (n + 1) N σ) :
    efDecAdvD (pqDistQ η (n + 1) Q lam) ρ B ≤
      (n + 1) * (efDecAdvD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) + 4 * n / #(etaPrimes η)) := by
  obtain ⟨-, -, hE⟩ := primeTuples_nonempty hne
  have hE0 : (#(etaPrimes η) : ENNReal) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  set δ : ENNReal := n / #(etaPrimes η) + n / #(etaPrimes η) with hδ
  have hδt : δ ≠ ⊤ := by
    rw [hδ]; exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hE0,
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hE0⟩
  have hδr : δ.toReal = 2 * n / #(etaPrimes η) := by
    rw [hδ, ENNReal.toReal_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hE0)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hE0), ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    ring
  set H : ℕ → ℝ := fun j => probTrue (efDecExpV (pqDistQ η (n + 1) Q lam) ρ B (vHybM (n + 1) j))
  have hmix : ∀ b : Bool, |probTrue (efDecExpD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) b) -
      (∑ i0 : Fin (n + 1), H (if b then (i0 : ℕ) else i0 + 1)) / (n + 1)| ≤ δ.toReal := by
    intro b
    have h := abs_probTrue_le_of_tv hδt (tv_bind_right (uniform (Fin (n + 1))) _ _
      fun i0 _ => tv_runA1_hyb (η := η) Q lam ρ hη hne B b i0)
    rw [← efDecExpD_redA1, probTrue_bind_uniform, Fintype.card_fin] at h
    simpa [H] using h
  have hf := hmix false
  have ht := hmix true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  have htel : (∑ i0 : Fin (n + 1), H (i0 + 1)) - ∑ i0 : Fin (n + 1), H i0 = H (n + 1) - H 0 := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => H (i + 1) - H i),
      Finset.sum_range_sub]
  have hadv : efDecAdvD (pqDistQ η (n + 1) Q lam) ρ B = |H (n + 1) - H 0| := by
    simp only [efDecAdvD, efDecExpD, H, ← vHybM_all, ← vHybM_zero]
  rw [hadv, ← htel]
  have hn : (0 : ℝ) < n + 1 := by positivity
  set a := probTrue (efDecExpD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) false)
  set c := probTrue (efDecExpD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) true)
  set Sf := ∑ i0 : Fin (n + 1), H (i0 + 1)
  set St := ∑ i0 : Fin (n + 1), H i0
  have hadv1 : efDecAdvD (pqDistQ η 1 Q lam) ρ (redA1 η ρ B) = |a - c| := rfl
  rw [hadv1]
  have key : |Sf / (n + 1) - St / (n + 1)| ≤ |a - c| + 2 * δ.toReal := by
    calc |Sf / (n + 1) - St / (n + 1)| ≤ |Sf / (n + 1) - a| + |a - c| + |c - St / (n + 1)| :=
          (abs_sub_le _ c _).trans (add_le_add_left (abs_sub_le _ a _) _)
      _ ≤ _ := by rw [abs_sub_comm (Sf / _)]; linarith
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, hδr] at key
  have : 2 * (2 * (n : ℝ) / #(etaPrimes η)) = 4 * n / #(etaPrimes η) := by ring
  rw [this] at key
  linarith

end FheSchemes.ApproxGCD
