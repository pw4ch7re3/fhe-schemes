/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWEtoAGCD.Defs

/-!
# From LWE to scale-invariant LWE ([CS15, §2.1, Lemma 1])

"We map each input sample `(a, b)` for `LWE_{n,q,D≤β}` to an input sample `(a', b')` for
`SILWE_{n,D≤α}`, as follows: Sample `f ← D_rⁿ` …; set `a' = a + f` and `b' = b`."

This file proves the one-dimensional case `n = 1`, which is the case used by
[CS15, Theorem 1], with explicit constants:

* `uniform`: `(a + f, b)` for `(a, b) ← U(𝕋_q × 𝕋)` is within `θ(qr)/2` of `U(𝕋 × 𝕋)`;
* `LWE`: for `(a, b) ← A^{LWE}_{q,D_σ}(s)` it is within `θ(q r')/2` of `A^{SILWE}_{D_{σ'}}(s)`
  with `σ' = √(σ² + r²s²)` and `r' = rσ/σ'` (`sdClose_smoothLaw`).

The paper's hypothesis "`(1/r² + ‖s‖²/β²)^{−1/2} ≥ Ω(√(ln(mn/ε₁))/q)`" is the condition that
`θ(q r')` be `O(ε₁/m)`; it involves the actual LWE noise parameter, so the reduction is stated for
LWE parameters `σ ∈ [β_lo, β]` with `β_lo > 0` (for `σ → 0` the smoothing fails: the second
coordinate `e − f s` then lives near a coset of `(s/q)ℤ`).
-/

namespace FheSchemes.LWEtoAGCD

open MeasureTheory

/-- **Definition** (the per-sample map of [CS15, Lemma 1]): `((a, b), f) ↦ (a + f mod 1, b)`. -/
def lemma1Map {n : ℕ} (p : ((Fin n → Torus) × Torus) × (Fin n → ℝ)) : (Fin n → Torus) × Torus :=
  (fun i => p.1.1 i + modOne (p.2 i), p.1.2)

lemma measurable_lemma1Map {n : ℕ} : Measurable (lemma1Map (n := n)) := by
  unfold lemma1Map
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_snd.comp measurable_fst)
  exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).add
    (measurable_modOne.comp ((measurable_pi_apply i).comp measurable_snd))

/-- **Definition** (the reduction of [CS15, Lemma 1]): run `A c` on the mapped samples, with fresh
`f ← D_rⁿ` for each sample. -/
noncomputable def lemma1Red {Γ : Type*} (n m : ℕ) (r : ℝ)
    (A : Γ → (Fin m → (Fin n → Torus) × Torus) → ℝ) (c : Γ) :
    (Fin m → (Fin n → Torus) × Torus) → ℝ :=
  postAvg m (Measure.pi fun _ : Fin n => gaussD r) lemma1Map (A c)

/-! ### The case `n = 1` -/

lemma dotT_const (y : Torus) (s : Fin 1 → ℤ) : dotT (fun _ => y) s = s 0 • y := by
  simp [dotT]

lemma measurable_modOne_div (q : ℕ) : Measurable fun x : ℝ => modOne (x / q) :=
  measurable_modOne.comp (measurable_id.div_const _)

lemma measurable_const_fin1 {β : Type*} [MeasurableSpace β] :
    Measurable fun x : β => fun _ : Fin 1 => x := measurable_pi_iff.2 fun _ => measurable_id

lemma lweDist_one (q : ℕ) (φ : Measure ℝ) [SFinite φ] (s : Fin 1 → ℤ) :
    lweDist 1 q φ s = ((unifRange q).prod φ).map
      fun p => (fun _ => modOne (p.1 / q), s 0 • modOne (p.1 / q) + modOne p.2) := by
  rw [lweDist, unifTq, pi_fin_one, Measure.map_map measurable_const_fin1 (measurable_modOne_div q)]
  conv_lhs => rw [← Measure.map_id (μ := φ)]
  rw [Measure.map_prod_map _ _ (measurable_const_fin1.comp (measurable_modOne_div q))
    measurable_id, Measure.map_map (measurable_lweMap s)
    ((measurable_const_fin1.comp (measurable_modOne_div q)).prodMap measurable_id)]
  congr 1; ext p : 1; simp [lweMap, dotT_const]

lemma map_prod_left {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure γ) [SFinite ν]
    {f : α → β} (hf : Measurable f) {g : β × γ → δ} (hg : Measurable g) :
    ((μ.map f).prod ν).map g = (μ.prod ν).map fun p => g (f p.1, p.2) := by
  conv_lhs => rw [← Measure.map_id (μ := ν)]
  rw [Measure.map_prod_map _ _ hf measurable_id, Measure.map_map hg (hf.prodMap measurable_id)]
  rfl

lemma silweDist_one (φ : Measure ℝ) [SFinite φ] (s : Fin 1 → ℤ) :
    silweDist 1 φ s = ((volume : Measure Torus).prod φ).map
      fun p => (fun _ => p.1, s 0 • p.1 + modOne p.2) := by
  rw [silweDist, pi_fin_one, map_prod_left _ _ measurable_const_fin1 (measurable_lweMap s)]
  congr 1; ext p : 1; simp [lweMap, dotT_const]

lemma lweUnif_one (q : ℕ) :
    lweUnif 1 q = ((unifRange q).prod (volume : Measure Torus)).map
      fun p => (fun _ => modOne (p.1 / q), p.2) := by
  rw [lweUnif, unifTq, pi_fin_one, Measure.map_map measurable_const_fin1 (measurable_modOne_div q)]
  conv_lhs => rw [← Measure.map_id (μ := (volume : Measure Torus))]
  rw [Measure.map_prod_map _ _ (measurable_const_fin1.comp (measurable_modOne_div q))
    measurable_id]
  rfl

lemma silweUnif_one :
    silweUnif 1 = ((volume : Measure Torus).prod (volume : Measure Torus)).map
      fun p => (fun _ => p.1, p.2) := by
  rw [silweUnif, pi_fin_one]
  conv_lhs => rw [← Measure.map_id (μ := (volume : Measure Torus))]
  rw [Measure.map_prod_map _ _ measurable_const_fin1 measurable_id]
  simp only [Measure.map_id]
  rfl

/-- `(y, w) ↦ (y, s·y + w mod 1)`, for `n = 1`. -/
def psiOne (s : Fin 1 → ℤ) (p : Torus × ℝ) : (Fin 1 → Torus) × Torus :=
  (fun _ => p.1, s 0 • p.1 + modOne p.2)

lemma measurable_psiOne (s : Fin 1 → ℤ) : Measurable (psiOne s) := by
  unfold psiOne
  exact (measurable_const_fin1.comp measurable_fst).prodMk
    ((continuous_zsmul (s 0)).measurable.comp measurable_fst |>.add
      (measurable_modOne.comp measurable_snd))

/-- **Theorem.** The mapped LWE samples are the image of the smoothed pair of
`sdClose_smoothLaw` under `psiOne s`. -/
theorem lemma1_lwe_eq (q : ℕ) (r σ : ℝ) (s : Fin 1 → ℤ) :
    ((lweDist 1 q (gaussD σ) s).prod (Measure.pi fun _ : Fin 1 => gaussD r)).map lemma1Map =
      (smoothLaw q r σ (s 0)).map (psiOne s) := by
  rw [lweDist_one, pi_fin_one, Measure.map_prod_map _ _ (by fun_prop) measurable_const_fin1,
    Measure.map_map measurable_lemma1Map (by fun_prop), smoothLaw,
    Measure.map_map (measurable_psiOne s) (measurable_smoothMap q (s 0)),
    ← map_swapInner (unifRange q) (gaussD σ) (gaussD r),
    Measure.map_map ((measurable_psiOne s).comp (measurable_smoothMap q (s 0)))
      measurable_swapInner]
  congr 1
  ext p : 1
  simp only [Function.comp, Prod.map, lemma1Map, psiOne, swapInner]
  refine Prod.ext ?_ ?_
  · funext i; simp [modOne]
  · simp only [modOne, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]
    congr 1; ring

/-- **Theorem** (uniform case). `(a + f mod 1, b)` for `(a, b) ← U(𝕋_q × 𝕋)`, `f ← D_r` is within
statistical distance `θ(qr)/2` of `U(𝕋 × 𝕋)`. -/
theorem lemma1_unif (q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r) :
    SDClose (((lweUnif 1 q).prod (Measure.pi fun _ : Fin 1 => gaussD r)).map lemma1Map)
      (silweUnif 1) (gTheta (q * r) / 2) := by
  have hg2 : Measurable fun p : ℝ × ℝ => modOne (p.1 / q + p.2) := by fun_prop
  have hk : Measurable fun p : Torus × Torus => ((fun _ => p.1 : Fin 1 → Torus), p.2) :=
    (measurable_const_fin1.comp measurable_fst).prodMk measurable_snd
  -- the first coordinate
  have h1 : SDClose (((unifRange q).prod (gaussD r)).map fun p => modOne (p.1 / q + p.2))
      (volume : Measure Torus) (gTheta (q * r) / 2) := by
    have := (sdClose_smoothLaw q hr one_pos 0).map measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at this
    have e1 : (smoothLaw q r 1 0).map Prod.fst =
        ((unifRange q).prod (gaussD r)).map fun p => modOne (p.1 / q + p.2) := by
      rw [smoothLaw, Measure.map_map measurable_fst (measurable_smoothMap q 0)]
      have : (Prod.fst ∘ fun p : (ℝ × ℝ) × ℝ => (modOne (p.1.1 / q + p.1.2), p.2 - p.1.2 * 0)) =
          (fun p : ℝ × ℝ => modOne (p.1 / q + p.2)) ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map hg2 measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    have e2 : rPrime r 1 0 = r := by simp [rPrime, bPrime]
    rwa [e1, e2] at this
  have h2 := (h1.prod_left (volume : Measure Torus)).map hk
  rw [← silweUnif_one] at h2
  convert h2 using 1
  rw [lweUnif_one, pi_fin_one, Measure.map_prod_map _ _ (by fun_prop) measurable_const_fin1,
    Measure.map_map measurable_lemma1Map (by fun_prop),
    map_prod_left _ _ hg2 hk, ← map_swapInner (unifRange q) (volume : Measure Torus) (gaussD r),
    Measure.map_map (by fun_prop) measurable_swapInner]
  congr 1

lemma rPrime_ge {r lo σ z B : ℝ} (hr : 0 < r) (hlo : 0 < lo) (hσ : lo ≤ σ) (hz : z ^ 2 ≤ B ^ 2) :
    r * lo / √(lo ^ 2 + r ^ 2 * B ^ 2) ≤ rPrime r σ z := by
  have hσ0 : 0 < σ := hlo.trans_le hσ
  unfold rPrime bPrime
  have hA : 0 < lo ^ 2 + r ^ 2 * B ^ 2 := by positivity
  have hB : 0 < σ ^ 2 + r ^ 2 * z ^ 2 := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), div_pow, div_pow,
    Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, div_le_div_iff₀ hA hB]
  have : lo ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hlo.le hσ 2
  have h3 : lo ^ 2 * z ^ 2 ≤ σ ^ 2 * B ^ 2 :=
    mul_le_mul this hz (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left h3 (sq_nonneg (r ^ 2))]

/-- **Theorem** ([CS15, Lemma 1], case `n = 1`). Let `A` be an `(ε₁, ε₂)`-distinguisher for
`SILWE^m_{1,D≤α}(D)` (possibly with persistent coins), `D` be `(B, ε₂/2)`-bounded, and
`β² + r²B² ≤ α²`. Then the reduction `lemma1Red` is an
`(ε₁ − m(θ(qr) + θ(q r_min))/2, ε₂/2)`-distinguisher for `LWE^m_{1,q,D_σ}(D)` for every LWE
noise parameter `σ ∈ [β_lo, β]`, where `r_min = rβ_lo/√(β_lo² + r²B²)`. In the paper's
asymptotic terms: `θ(t) ≤ 2e^{−πt²}/(1 − e^{−πt²})` (`gTheta_le`), so `qr, q r_min ≥
Ω(√(ln(m/ε₁)))` gives an `(Ω(ε₁), Ω(ε₂))`-distinguisher. -/
theorem lemma_1_one (q : ℕ) [NeZero q] {r α β βlo B : ℝ} (hr : 0 < r) (hlo : 0 < βlo)
    (hα0 : 0 ≤ α) (hα : β ^ 2 + r ^ 2 * B ^ 2 ≤ α ^ 2) {Γ : Type*} {D : PMF (Fin 1 → ℤ)}
    {C : PMF Γ} {m : ℕ} {A : Γ → (Fin m → (Fin 1 → Torus) × Torus) → ℝ} {ε₁ ε₂ : ℝ}
    (hA : IsDistC D C (fun s σ => silweDist 1 (gaussD σ) s) (silweUnif 1) 0 α m A ε₁ ε₂)
    (hD : IsBounded D B (ε₂ / 2)) :
    IsDistC D C (fun s σ => lweDist 1 q (gaussD σ) s) (lweUnif 1 q) βlo β m (lemma1Red 1 m r A)
      (ε₁ - m * (gTheta (q * r) / 2 + gTheta (q * (r * βlo / √(βlo ^ 2 + r ^ 2 * B ^ 2))) / 2))
      (ε₂ / 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨fun c => isTest_postAvg _ measurable_lemma1Map (hA.1 c), ?_⟩
  have := prob_joint_ge D C hA.2 hD (F := {sc | ∀ σ, 0 < σ → βlo ≤ σ → σ ≤ β →
      ε₁ - m * (gTheta (q * r) / 2 + gTheta (q * (r * βlo / √(βlo ^ 2 + r ^ 2 * B ^ 2))) / 2) ≤
        advM m (lemma1Red 1 m r A sc.2) (lweDist 1 q (gaussD σ) sc.1) (lweUnif 1 q)}) ?_
  · have e : ε₂ / 2 = ε₂ - ε₂ / 2 := by ring
    rw [e]; exact this
  rintro ⟨s, c⟩ hsc hT σ hσ hloσ hσβ
  simp only [Set.mem_ofPred_eq] at hsc hT ⊢
  set z : ℝ := (s 0 : ℝ)
  have hz : |z| ≤ B := by
    have : √(∑ i : Fin 1, ((s i : ℤ) : ℝ) ^ 2) = |z| := by
      simp [Real.sqrt_sq_eq_abs, z]
    rwa [this] at hT
  have hz2 : z ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  -- the SILWE parameter
  have hσ' : 0 < bPrime r σ z := bPrime_pos hσ z
  have hσ'α : bPrime r σ z ≤ α := by
    unfold bPrime
    rw [show α = √(α ^ 2) from (Real.sqrt_sq hα0).symm]
    refine Real.sqrt_le_sqrt ?_
    have : σ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hσ.le hσβ 2
    nlinarith [mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)]
  have hadvA := hsc (bPrime r σ z) hσ' hσ'.le hσ'α
  -- the two closeness statements
  have hL : SDClose (((lweDist 1 q (gaussD σ) s).prod (Measure.pi fun _ : Fin 1 => gaussD r)).map
      lemma1Map) (silweDist 1 (gaussD (bPrime r σ z)) s) (gTheta (q * rPrime r σ z) / 2) := by
    rw [lemma1_lwe_eq, silweDist_one]
    exact (sdClose_smoothLaw q hr hσ z).map (measurable_psiOne s)
  have hU := lemma1_unif q hr
  have hθ1 : 0 ≤ gTheta (q * rPrime r σ z) / 2 :=
    div_nonneg (gTheta_nonneg (mul_pos hq (rPrime_pos hr hσ z))) two_pos.le
  have hθ2 : 0 ≤ gTheta (q * r) / 2 := div_nonneg (gTheta_nonneg (mul_pos hq hr)) two_pos.le
  have hmono : gTheta (q * rPrime r σ z) ≤ gTheta (q * (r * βlo / √(βlo ^ 2 + r ^ 2 * B ^ 2))) :=
    gTheta_anti (mul_pos hq (by positivity)) (mul_le_mul_of_nonneg_left
      (rPrime_ge hr hlo hloσ hz2) hq.le)
  have key := advM_ge_of_sdClose (hA.1 c) hθ1 hθ2 hL hU
  rw [lemma1Red, advM_postAvg _ _ _ measurable_lemma1Map (hA.1 c)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left hmono hm]

end FheSchemes.LWEtoAGCD
