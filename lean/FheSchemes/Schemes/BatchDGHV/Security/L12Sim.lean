/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.ApproxGCD.BatchToSingle
import FheSchemes.Schemes.BatchDGHV.Security.Simulation
import FheSchemes.Schemes.DGHV.Security.LearnLSB

/-!
# Simulating the `1`-oracle from approximate multiples ([CLT13, App. C, Lemma 12])

[CLT13, Lemma 12]: "The 1-decisional-Approximate-GCD problem is hard if the error-free
Approximate-GCD problem is hard. Proof (sketch). The proof is essentially the same as the proof of
semantic security of the original DGHV scheme in [DGHV10]. Namely from an algorithm `A_1` solving
the 1-decisional-Approximate-GCD problem one can build a similar 'high-accuracy LSB predictor'
..."

The predictor runs `A_1` on inputs it builds from a target `w = Q·p + r` and samples
`x_j = q_j·p + r_j` of `D_{ρ_s}(p, q_0)`: every oracle answer and the challenge are
`[a + 2r' + 2Σ_{j∈S} x_j]_{x_0}` with a fresh subset `S` and a fresh noise `r'` of the
decisional size `ρ` ([DGHV10, Learn-LSB line 3]). For an error-free `x_0 = q_0·p` this is
`(b·p + (a mod p + 2(r' + Σ_S r_j))) mod x_0` with `b = Σ_S 2q_j + …`, so it is within
`d(Σ_S q_j mod q_0, U) + 4T/(2^{ρ+1} − 1)` of the true answer `O_{q_0,p}(a)` (`tv_simO`),
`T` bounding the noise shift. The decisional noise must therefore exceed the search noise by
about `log τ + λ`, the gap [CLT14, §6, footnote 6] adds to the paper's sketch.

* `oracle1_eq`: `O_{q_0,p}(v) = (b·p + v + 2r) mod x_0` with `b ← [0, q_0)`, `r ← (−2^ρ, 2^ρ)`.
* `simO`, `tv_simO`.
-/

namespace FheSchemes.BatchDGHV.L12

open PMF Finset ApproxGCD
open FheSchemes.DGHV (tv_noise_shift tv_quot_le sigmaDist noise_eq_icoU)

variable {q0 p : ℕ}

lemma prod_mods_one (q0 p : ℕ) : ∏ i, (mods q0 (fun _ : Fin 1 => p) i : ℤ) = ((q0 * p : ℕ) : ℤ) := by
  rw [prod_mods, x0Nat]; simp

/-- `(b·p + e) mod x_0` is the CRT value of `((b·p + e) mod q_0, e)`. -/
lemma crt_one_eq (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) (b e : ℤ) :
    crt (mods q0 (fun _ : Fin 1 => p)) (Fin.cons ((b * p + e) % q0) fun _ => e) =
      (b * p + e) % ((q0 * p : ℕ) : ℤ) := by
  have hx : (0 : ℤ) < ((q0 * p : ℕ) : ℤ) := by
    have := hm.prod_pos; simp only [mods] at this
    rw [Fin.prod_univ_succ] at this; simp at this; exact_mod_cast Nat.mul_pos this.1 this.2
  refine crt_unique hm (Int.emod_nonneg _ hx.ne') (by
    rw [prod_mods_one]; exact Int.emod_lt_of_pos _ hx) fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [mods, Fin.cons_zero]
    unfold Int.ModEq
    rw [Int.emod_emod_of_dvd _ (by push_cast; exact dvd_mul_right _ _), Int.emod_emod]
  · simp only [mods, Fin.cons_succ]
    unfold Int.ModEq
    rw [Int.emod_emod_of_dvd _ (by push_cast; exact dvd_mul_left _ _)]
    simp

/-- **The `1`-oracle as a reduction mod `x_0`**: `O_{q_0,p}(v) = (b·p + v + 2r) mod x_0` with
`b ← [0, q_0)` and `r ← (−2^ρ, 2^ρ)` (`b ↦ (b·p + e) mod q_0` is a bijection). -/
theorem oracle1_eq (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) [NeZero q0] (ρ : ℕ) (v : ℤ) :
    oracleO ρ q0 (fun _ : Fin 1 => p) (fun _ => v) = (icoU 0 q0).bind fun b =>
      (noise ρ).map fun r => (b * p + (v + 2 * r)) % ((q0 * p : ℕ) : ℤ) := by
  have hcop : Nat.Coprime q0 p := by
    have := hm.2 (show (0 : Fin 2) ≠ 1 by decide)
    simpa [mods, Function.onFun] using this
  rw [oracleO, dif_neg (NeZero.ne q0), uniform_prod,
    ← uniform_map_equiv (Equiv.funUnique (Fin 1) (Fin (rCount ρ))).symm]
  simp only [icoU, noise, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (uniform (Fin q0)), PMF.bind_comm (uniform (Fin q0))]
  congr 1; funext r
  have hmap : ∀ {α β : Type} (P : PMF α) (f : α → β), P.bind (fun a => PMF.pure (f a)) = P.map f :=
    fun P f => PMF.bind_pure_comp f P
  simp only [Function.comp_apply, Equiv.funUnique_symm_apply, zero_add]
  rw [hmap, hmap]
  set e : ℤ := v + 2 * noiseOf ρ r
  have hb : Function.Bijective (shiftQ q0 p e) :=
    ⟨shiftQ_injective q0 hcop e, Finite.surjective_of_injective (shiftQ_injective q0 hcop e)⟩
  conv_lhs => rw [← uniform_map_equiv (Equiv.ofBijective _ hb), PMF.map_comp]
  congr 1; funext b
  simp only [Function.comp_apply, Equiv.ofBijective_apply, Equiv.funUnique_symm_apply]
  rw [show (((shiftQ q0 p e b : ℕ)) : ℤ) = (((b : ℕ) : ℤ) * p + e) % q0 from shiftQ_val q0 p e b]
  exact crt_one_eq hm _ _

/-! ### The simulated oracle -/

variable {τ : ℕ}

/-- **The simulated oracle** ([DGHV10, Learn-LSB line 3]): `[a + 2r + 2Σ_{j∈S} x_j]_{x_0}` with
`S ⊆_R [0, τ)` and `r ← (−2^ρ, 2^ρ)`. -/
noncomputable def simO (ρ : ℕ) (x0 : ℤ) (xs : Fin τ → ℤ) (a : ℤ) : PMF ℤ :=
  (uniform (Finset (Fin τ))).bind fun S => (noise ρ).map fun r =>
    (a + 2 * r + 2 * ∑ j ∈ S, xs j) % x0

lemma emod_mul_add (q0 p : ℕ) (A e : ℤ) :
    (A * p + e) % ((q0 * p : ℕ) : ℤ) = ((A % q0) * p + e) % ((q0 * p : ℕ) : ℤ) := by
  have h := Int.emod_add_mul_ediv A q0
  conv_lhs => rw [← h]
  rw [show ((A % q0 + q0 * (A / q0)) * p + e) = ((A % q0) * p + e) + (A / q0) * ((q0 * p : ℕ) : ℤ) by
    push_cast; ring, Int.add_mul_emod_self_right]

lemma icoU_toNat (q0 : ℕ) [NeZero q0] : icoU 0 ((q0 : ℤ).toNat) = icoU 0 q0 := by
  have h : (q0 : ℤ).toNat = q0 := Int.toNat_natCast q0
  unfold icoU
  rw [← uniform_map_equiv (finCongr h.symm), PMF.map_comp]
  rfl

/-- **The simulated answer is close to the true one**: for samples `x_j = q_j·p + r_j`
(`|r_j| ≤ 2^{ρ_s}`) and a target `a = Q·p + (v + 2s)`,
`d([a + 2r + 2Σ_S x_j]_{x_0}, O_{q_0,p}(v)) ≤ d(Σ_S q_j mod q_0, U) + 4(|s| + τ2^{ρ_s})/(2^{ρ+1} − 1)`. -/
theorem tv_simO (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) [NeZero q0] (hodd : Odd q0)
    {ρ ρs : ℕ} {xs q rr : Fin τ → ℤ} (hx : ∀ j, xs j = q j * p + rr j) (hr : ∀ j, |rr j| ≤ 2 ^ ρs)
    (Q v s : ℤ) :
    tv (simO ρ ((q0 * p : ℕ) : ℤ) xs (Q * p + (v + 2 * s)))
        (oracleO ρ q0 (fun _ : Fin 1 => p) (fun _ => v)) ≤
      tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) +
        ((4 * (s.natAbs + τ * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ) := by
  have hq0 : (0 : ℤ) < q0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q0)
  set Φ : ℤ → ℤ → ℤ := fun b r => (b * p + (v + 2 * r)) % ((q0 * p : ℕ) : ℤ) with hΦ
  set K : ℤ → PMF ℤ := fun b => (noise ρ).map (Φ b)
  set A : Finset (Fin τ) → ℤ := fun S => Q + 2 * ∑ j ∈ S, q j
  set t : Finset (Fin τ) → ℤ := fun S => s + ∑ j ∈ S, rr j
  have hsim : simO ρ ((q0 * p : ℕ) : ℤ) xs (Q * p + (v + 2 * s)) =
      (uniform (Finset (Fin τ))).bind fun S => (noise ρ).map fun r => Φ (A S % q0) (r + t S) := by
    unfold simO
    congr 1; funext S; congr 1; funext r
    simp only [hΦ, A, t]
    rw [← emod_mul_add]
    congr 1
    rw [sum_congr rfl fun j _ => hx j, sum_add_distrib, ← sum_mul]
    ring
  have hT : ∀ S, (t S).natAbs ≤ s.natAbs + τ * 2 ^ ρs := fun S => by
    have h1 := FheSchemes.DGHV.abs_sum_le_card rr S hr
    have h2 : |t S| ≤ |s| + τ * 2 ^ ρs := by
      simp only [t]; refine (abs_add_le _ _).trans ?_; linarith
    have h3 : ((t S).natAbs : ℤ) ≤ (s.natAbs : ℤ) + τ * 2 ^ ρs := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact h2
    exact_mod_cast h3
  have s1 := tv_noise_shift ρ (uniform (Finset (Fin τ))) (fun S => A S % q0) t _ hT Φ
  have hunit : IsUnit ((2 : ℤ) : ZMod (q0 : ℤ).toNat) := by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, ZMod.isUnit_iff_coprime, Int.toNat_natCast]
    exact Nat.coprime_two_left.mpr hodd
  have hB : tv ((uniform (Finset (Fin τ))).map fun S => A S % q0) (icoU 0 (q0 : ℤ).toNat) ≤
      tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) :=
    tv_quot_le (q0 : ℤ) q hq0 Q hunit.unit 2 (by simp)
  rw [icoU_toNat] at hB
  rw [hsim, oracle1_eq hm]
  calc _ ≤ tv _ (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind K) +
        tv (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind K) ((icoU 0 q0).bind K) :=
        tv_triangle _ _ _
    _ ≤ ((4 * (s.natAbs + τ * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ) +
        tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) :=
        add_le_add s1 ((tv_bind_left _ _ _).trans hB)
    _ = _ := add_comm _ _

/-! ### What `A_1` sees -/

section View
variable {N : ℕ} {σ : Type*}

/-- `A_1`'s view besides `x_0`: its queries and state, the challenge and the answers. -/
abbrev View (N : ℕ) (σ : Type*) := ((Fin N → Fin 1 → ℤ) × σ) × ℤ × (Fin N → ℤ)

/-- The real view for a fixed `(p, q_0)` and challenge secret `v = m`. -/
noncomputable def realView (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) (m : ZMod 2) :
    PMF (View N σ) :=
  A.queries.bind fun qs => (oracleO ρ q0 (fun _ : Fin 1 => p) (fun _ => (m.val : ℤ))).bind
    fun z => (piDist fun k => oracleO ρ q0 (fun _ : Fin 1 => p) (qs.1 k)).map fun ans => (qs, z, ans)

/-- The simulated view built from a target `w` and samples `x_j`. -/
noncomputable def simView (ρ : ℕ) (x0 : ℤ) (xs : Fin τ → ℤ) (A : EFDecAdversary 1 N σ) (w : ℤ) :
    PMF (View N σ) :=
  A.queries.bind fun qs => (simO ρ x0 xs w).bind fun z =>
    (piDist fun k => simO ρ x0 xs (qs.1 k 0)).map fun ans => (qs, z, ans)

/-- `A_1`'s guess as a bit, possibly flipped. -/
noncomputable def guessBit (A : EFDecAdversary 1 N σ) (flip : Bool) (x0 : ℤ) (c : View N σ) :
    PMF (ZMod 2) :=
  (A.guess c.1.2 x0 c.2.1 c.2.2).map fun b => if xor b flip then 1 else 0

lemma tv_bind_map_le {X Y W : Type*} (Z1 Z2 : PMF X) (P1 P2 : PMF Y) (g : X → Y → W) :
    tv (Z1.bind fun z => P1.map (g z)) (Z2.bind fun z => P2.map (g z)) ≤ tv Z1 Z2 + tv P1 P2 :=
  (tv_triangle _ (Z2.bind fun z => P1.map (g z)) _).trans (add_le_add (tv_bind_left _ _ _)
    (tv_bind_right _ _ _ fun z _ => tv_map _ _ _))

/-- **The simulated view is close to the real one**: for samples `x_j = q_j·p + r_j`
(`|r_j| ≤ 2^{ρ_s}`) and a target `w = Q·p + (m + 2s)`, the distance is at most
`(N + 1)·(d(Σ_S q_j mod q_0, U) + 4(|s| + τ2^{ρ_s})/(2^{ρ+1} − 1))`. -/
theorem tv_view (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) [NeZero q0] (hodd : Odd q0)
    {ρ ρs : ℕ} {xs q rr : Fin τ → ℤ} (hx : ∀ j, xs j = q j * p + rr j) (hr : ∀ j, |rr j| ≤ 2 ^ ρs)
    (A : EFDecAdversary 1 N σ) (Q s : ℤ) (m : ZMod 2) :
    tv (simView ρ ((q0 * p : ℕ) : ℤ) xs A (Q * p + ((m.val : ℤ) + 2 * s))) (realView ρ q0 p A m) ≤
      (N + 1) * (tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) +
        ((4 * (s.natAbs + τ * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ)) := by
  set E := tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) +
    ((4 * (s.natAbs + τ * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ)
  have hans : ∀ a : ℤ, tv (simO ρ ((q0 * p : ℕ) : ℤ) xs a) (oracleO ρ q0 (fun _ : Fin 1 => p)
      (fun _ => a)) ≤ E := fun a => by
    have h := tv_simO hm hodd hx hr 0 a 0 (ρ := ρ)
    simp only [zero_mul, zero_add, mul_zero, add_zero, Int.natAbs_zero] at h
    refine h.trans (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _))
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
  refine tv_bind_right _ _ _ fun qs _ => ?_
  refine (tv_bind_map_le _ _ _ _ _).trans ?_
  have hq : ∀ k, qs.1 k = fun _ => qs.1 k 0 := fun k => funext fun i => by
    rw [Subsingleton.elim i 0]
  have hP : tv (piDist fun k => simO ρ ((q0 * p : ℕ) : ℤ) xs (qs.1 k 0))
      (piDist fun k => oracleO ρ q0 (fun _ : Fin 1 => p) (qs.1 k)) ≤ N * E := by
    refine (tv_piDist_le _ _).trans ?_
    calc ∑ k, tv (simO ρ ((q0 * p : ℕ) : ℤ) xs (qs.1 k 0)) (oracleO ρ q0 (fun _ : Fin 1 => p) (qs.1 k))
        ≤ ∑ _k : Fin N, E := Finset.sum_le_sum fun k _ => by rw [hq k]; exact hans _
      _ = N * E := by simp
  calc _ ≤ E + N * E := add_le_add (tv_simO hm hodd hx hr Q (m.val : ℤ) s) hP
    _ = (N + 1) * E := by ring

end View

/-! ### Guessing the bit -/

section Succ
variable {N : ℕ} {σ : Type*}

lemma probTrue_map_not (P : PMF Bool) : probTrue (P.map not) = 1 - probTrue P := by
  have h1 : (P.map not) true = P false := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  have h2 : P true + P false = 1 := by
    rw [← P.tsum_coe, tsum_fintype, Fintype.sum_bool]
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _), ENNReal.toReal_one] at h3
  unfold probTrue
  rw [h1]; linarith

/-- `Pr[A_1 → 1]` when the challenge secret is `v = m`, for fixed `(p, q_0)`. -/
noncomputable def gOut (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) (m : ZMod 2) : ℝ :=
  probTrue ((realView ρ q0 p A m).bind fun c => A.guess c.1.2 ((q0 : ℤ) * p) c.2.1 c.2.2)

lemma expBody_pure (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) (m : ZMod 2) :
    expBody ρ A (PMF.pure fun _ => (m.val : ℤ)) (fun _ => p, q0) =
      (realView ρ q0 p A m).bind fun c => A.guess c.1.2 ((q0 : ℤ) * p) c.2.1 c.2.2 := by
  simp only [expBody, realView, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Fin.prod_univ_one]
  exact PMF.bind_comm _ _ _

lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma expBody_bind {ℓ : ℕ} (ρ : ℕ) (B : EFDecAdversary ℓ N σ) (V : PMF (Fin ℓ → ℤ))
    (x : (Fin ℓ → ℕ) × ℕ) : expBody ρ B V x = V.bind fun v => expBody ρ B (PMF.pure v) x := by
  simp only [expBody, PMF.pure_bind]

lemma vSecret_one_true : vSecret 1 true = (uniform (ZMod 2)).map fun m => fun _ => (m.val : ℤ) := by
  rw [vSecret, if_pos rfl, ← uniform_map_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm,
    PMF.map_comp]
  rfl

/-- `Pr[A_1 → 1 | b = 1] = (g(0) + g(1))/2`. -/
lemma probTrue_expBody_true (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) :
    probTrue (expBody ρ A (vSecret 1 true) (fun _ => p, q0)) =
      (gOut ρ q0 p A 0 + gOut ρ q0 p A 1) / 2 := by
  rw [expBody_bind, vSecret_one_true, PMF.bind_map, probTrue_bind_uniform]
  simp only [Function.comp_def, expBody_pure, gOut]
  rw [ZMod.card, zmod2_univ, Finset.sum_pair (by decide)]; push_cast; rfl

/-- `Pr[A_1 → 1 | b = 0] = g(0)`. -/
lemma probTrue_expBody_false (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) :
    probTrue (expBody ρ A (vSecret 1 false) (fun _ => p, q0)) = gOut ρ q0 p A 0 := by
  have h : vSecret 1 false = PMF.pure fun _ => ((0 : ZMod 2).val : ℤ) := by
    rw [vSecret, if_neg (by decide)]; congr 1
  rw [h, expBody_pure, gOut]

/-- **The bit guess succeeds with probability `1/2 ± (g(1) − g(0))/2`**, the sign set by `flip`. -/
lemma succOf_guessBit (ρ q0 p : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) :
    DGHV.succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p)) =
      1 / 2 + (if flip then -1 else 1) * ((gOut ρ q0 p A 1 - gOut ρ q0 p A 0) / 2) := by
  unfold DGHV.succOf
  rw [probTrue_bind_uniform, ZMod.card, zmod2_univ, Finset.sum_pair (by decide)]
  simp only [guessBit, PMF.map_comp, ← PMF.map_bind, Function.comp_def]
  have e : ∀ (m : ZMod 2), (fun b : Bool => decide ((if xor b flip then (1 : ZMod 2) else 0) = m)) =
      if decide (m = 1) = !flip then id else not := by
    intro m; funext b
    fin_cases m <;> cases flip <;> cases b <;> decide
  have e0 := e 0; have e1 := e 1
  rw [e0, e1]
  have hid : ∀ P : PMF Bool, P.map id = P := fun P => PMF.map_id P
  cases flip <;> simp only [show decide ((0 : ZMod 2) = 1) = false from rfl,
    show decide ((1 : ZMod 2) = 1) = true from rfl, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, decide_true, hid, probTrue_map_not,
    gOut] <;> push_cast <;> ring

end Succ

end FheSchemes.BatchDGHV.L12
