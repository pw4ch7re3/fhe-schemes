/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.LWEtoAGCD.Lemma3

/-!
# From LWE to AGCD ([CS15, §2, Theorem 1])

"Theorem 1 is obtained by combining Lemmas 1, 2 and 3." ([CS15, §2.3])

`theorem_1` composes the corrected Lemmas 3, 2 and 1 (`lemma_3`, `lemma_2`, `lemma_1_one`):
from an `(ε₁, ε₂)`-distinguisher `A` for `AGCD^m_{X,⌊D≤α⌉}(⌊X/|D|⌉)` it builds the reduction
`thm1Red` (map each LWE sample `(a, b)` to `(a + f, b)`, then to `a' − liftT(b + f')/s'`, then to
`⌊X·y⌉ mod X`) and proves that it is an
`(ε₁ − m(E₃ + κ/γ + θ(qr)/2 + θ(q r_lo)/2), q_G·ε₂/2)`-distinguisher for
`LWE^m_{1,q,D_σ}(D)`, `σ ∈ [β_lo, β]`, where `E₃ = B²/(2Xγ) + 3/(δB) + 2β₃²/π + B/X`.

The composition is done point by point: for each secret `s`, coins `c` and guess `g` in the event
"`A` distinguishes, `|s| ∈ [δB, B]` and `g` is a good guess for `s`", the three lemmas are applied
to the point masses at `s`, `c`, `g` (`isDistC_pure`, `point_of_isDistC`), so that the losses in
`ε₂` are paid only once: by the containment (`ε₂/2`) and by the guess (`q_G`). (Applying the three
lemmas as stated would charge the containment three times; the paper's `Ω(·)` hides this.)
-/

namespace FheSchemes.LWEtoAGCD

open MeasureTheory

/-! ### Point masses -/

lemma prob_pure_of_mem {α : Type*} {x : α} {E : Set α} (h : x ∈ E) : prob (PMF.pure x) E = 1 := by
  unfold prob; rw [PMF.toOuterMeasure_pure_apply, if_pos h]; simp

lemma mem_of_prob_pure_pos {α : Type*} {x : α} {E : Set α} (h : 0 < prob (PMF.pure x) E) :
    x ∈ E := by
  by_contra hx
  unfold prob at h; rw [PMF.toOuterMeasure_pure_apply, if_neg hx] at h; simp at h

lemma joint_pure {S Γ : Type*} (a : S) (b : Γ) : joint (PMF.pure a) (PMF.pure b) = PMF.pure (a, b) := by
  simp [joint, PMF.pure_map]

/-- A distinguisher at a single point `(s, c)` is a distinguisher for the point masses. -/
lemma isDistC_pure {S Γ Ω : Type*} [MeasurableSpace Ω] {P : S → ℝ → Measure Ω} {U : Measure Ω}
    {lo hi : ℝ} {m : ℕ} {A : Γ → (Fin m → Ω) → ℝ} {ε₁ : ℝ} (hA : ∀ c, IsTest (A c)) {s : S} {c : Γ}
    (h : ∀ σ, 0 < σ → lo ≤ σ → σ ≤ hi → ε₁ ≤ advM m (A c) (P s σ) U) :
    IsDistC (PMF.pure s) (PMF.pure c) P U lo hi m A ε₁ 1 := by
  unfold IsDistC
  refine ⟨hA, ?_⟩
  rw [joint_pure]
  have hm : (s, c) ∈ {sc : S × Γ | ∀ σ, 0 < σ → lo ≤ σ → σ ≤ hi →
      ε₁ ≤ advM m (A sc.2) (P sc.1 σ) U} := h
  exact (prob_pure_of_mem hm).ge

lemma point_of_isDistC {S Γ Ω : Type*} [MeasurableSpace Ω] {P : S → ℝ → Measure Ω}
    {U : Measure Ω} {lo hi : ℝ} {m : ℕ} {A : Γ → (Fin m → Ω) → ℝ} {ε₁ ε₂ : ℝ} {s : S} {c : Γ}
    (h : IsDistC (PMF.pure s) (PMF.pure c) P U lo hi m A ε₁ ε₂) (hε : 0 < ε₂) :
    ∀ σ, 0 < σ → lo ≤ σ → σ ≤ hi → ε₁ ≤ advM m (A c) (P s σ) U := by
  unfold IsDistC at h
  obtain ⟨-, h2⟩ := h
  rw [joint_pure] at h2
  have hm := mem_of_prob_pure_pos (hε.trans_le h2)
  exact hm

lemma contained_pure {s : ℤ} {B δ : ℝ} (h1 : δ * B ≤ |(s : ℝ)|) (h2 : |(s : ℝ)| ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) : IsContained (PMF.pure s) B δ ε := by
  unfold IsContained
  rw [PMF.toOuterMeasure_pure_apply, if_pos ⟨h1, h2⟩]; simp; linarith

lemma bounded_pure {s : ℤ} {B : ℝ} (h2 : |(s : ℝ)| ≤ B) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBounded (PMF.pure (fun _ : Fin 1 => s)) B ε := by
  unfold IsBounded
  have hm : (fun _ : Fin 1 => s) ∈ {x : Fin 1 → ℤ | √(∑ i, ((x i : ℤ) : ℝ) ^ 2) ≤ B} := by
    simpa [Real.sqrt_sq_eq_abs] using h2
  rw [PMF.toOuterMeasure_pure_apply, if_pos hm]
  simp; linarith

/-! ### The composed reduction -/

/-- **Definition** (the reduction of [CS15, Theorem 1]). Coins: `(c, s')` (the AGCD
distinguisher's coins and the guess). Per sample: `f ← D_r` (Lemma 1), `f' ← D_γ` (Lemma 2), then
`x = ⌊X·(a + f − liftT(b + f')/s')⌉ mod X` (Lemmas 2 and 3). -/
noncomputable def thm1Red {Γ : Type*} (X m : ℕ) (r γ : ℝ) (A : Γ → (Fin m → ℤ) → ℝ) :
    Γ × ℝ → (Fin m → (Fin 1 → Torus) × Torus) → ℝ :=
  lemma1Red 1 m r (lemma2Red m γ fun c ys => A c fun i => lemma3Map X (ys i))

/-- **Theorem** ([CS15, Theorem 1], corrected). Parameters: AGCD `X, α`; ZDLWE `γ ≤ σ₃ ≤ β₃`;
SILWE `σ₂ ≤ β₂`; LWE `σ ∈ [β_lo, β]`, modulus `q`, smoothing `r`; guess `G` with
`Pr[s' ≠ 0 ∧ |1 − s/s'| ≤ κ] ≥ q_G` for `|s| ∈ [δB, B]`, `D(s) > 0`. Conditions:
`B² ≤ X`, `2B ≤ X`, `Xβ₃/(δB) ≤ α` (Lemma 3), `β₂² + γ² ≤ β₃²` (Lemma 2),
`β² + r²B² ≤ β₂²` (Lemma 1). -/
theorem theorem_1 {X : ℕ} [NeZero X] (qL : ℕ) [NeZero qL] {α β₃ β₂ β βlo γ r B δ κ qG : ℝ}
    (hγ : 0 < γ) (hr : 0 < r) (hlo : 0 < βlo) (hδB : 0 < δ * B) (hBB : B * B ≤ X)
    (h2B : 2 * B ≤ X) (hα : X * β₃ / (δ * B) ≤ α) (hβ₃ : 0 ≤ β₃) (hβ₂0 : 0 ≤ β₂)
    (h32 : β₂ ^ 2 + γ ^ 2 ≤ β₃ ^ 2) (h21 : β ^ 2 + r ^ 2 * B ^ 2 ≤ β₂ ^ 2) (hqG : 0 ≤ qG)
    {Γ : Type*} {D : PMF ℤ} {C : PMF Γ} {G : PMF ℝ} {m : ℕ} {A : Γ → (Fin m → ℤ) → ℝ}
    {ε₁ ε₂ : ℝ}
    (hA : IsDistC D C (fun s a => agcdM X (pOf X s.natAbs) (roundG a)) (unifZ X) 0 α m A ε₁ ε₂)
    (hD : IsContained D B δ (ε₂ / 2))
    (hG : ∀ s : ℤ, D s ≠ 0 → δ * B ≤ |(s : ℝ)| → |(s : ℝ)| ≤ B →
      qG ≤ prob G {s' | s' ≠ 0 ∧ |1 - s / s'| ≤ κ}) :
    IsDistC D (joint C G) (fun s σ => lweDist 1 qL (gaussD σ) (fun _ => s)) (lweUnif 1 qL)
      βlo β m (thm1Red X m r γ A)
      (ε₁ - m * (B ^ 2 / (2 * X * γ) + 3 / (δ * B) + 2 * β₃ ^ 2 / Real.pi + B / X)
        - m * (κ / γ)
        - m * (gTheta (qL * r) / 2 + gTheta (qL * (r * βlo / √(βlo ^ 2 + r ^ 2 * B ^ 2))) / 2))
      (qG * (ε₂ / 2)) := by
  set A3 : Γ → (Fin m → Torus) → ℝ := fun c ys => A c fun i => lemma3Map X (ys i)
  have hA3 : ∀ c, IsTest (A3 c) := fun c => (hA.1 c).comp
    (measurable_pi_iff.2 fun i => (measurable_lemma3Map X).comp (measurable_pi_apply i))
  set A2 := lemma2Red m γ A3
  have hA2 : ∀ cg, IsTest (A2 cg) := fun cg =>
    isTest_postAvg _ (measurable_lemma2Full cg.2) (hA3 cg.1)
  refine ⟨fun cg => isTest_postAvg _ measurable_lemma1Map (hA2 cg), ?_⟩
  set T : Set ℤ := {x | δ * B ≤ |(x : ℝ)| ∧ |(x : ℝ)| ≤ B}
  set E₀ : Set (ℤ × Γ) := {sc | ∀ σ, 0 < σ → 0 ≤ σ → σ ≤ α →
    ε₁ ≤ advM m (A sc.2) (agcdM X (pOf X sc.1.natAbs) (roundG σ)) (unifZ X)}
  have hE : ε₂ - ε₂ / 2 ≤ prob (joint D C) (E₀ ∩ {sc | sc.1 ∈ T}) :=
    prob_joint_ge D C hA.2 hD fun sc h1 h2 => ⟨h1, h2⟩
  have hguess := prob_joint_guess D C G (E₀ ∩ {sc | sc.1 ∈ T})
    (fun s => {s' : ℝ | s' ≠ 0 ∧ |1 - s / s'| ≤ κ}) hqG
    fun sc hsc hD0 => hG sc.1 hD0 hsc.2.1 hsc.2.2
  refine le_trans ?_ (hguess.trans (prob_mono _ ?_))
  · have : ε₂ - ε₂ / 2 = ε₂ / 2 := by ring
    rw [this] at hE
    exact mul_le_mul_of_nonneg_left hE hqG
  rintro ⟨s, c, g⟩ ⟨⟨hsc, hsT⟩, hg0, hw⟩
  obtain ⟨hT1, hT2⟩ := hsT
  -- Lemma 3 at `(s, c)`
  have h3 := point_of_isDistC (lemma_3 (D := PMF.pure s) (C := PMF.pure c) (β := β₃) (βlo := γ)
    hγ hδB hBB h2B hα (isDistC_pure (A := A) hA.1 hsc) (contained_pure hT1 hT2 (by norm_num)))
    (by norm_num)
  -- Lemma 2 at `(s, (c, g))`
  have h2 := lemma_2 (D := PMF.pure s) (C := PMF.pure c) (G := PMF.pure g) (q := 1) (κ := κ)
    (β := β₂) hβ₃ hγ h32 hδB (isDistC_pure (A := A3) hA3 h3)
    (contained_pure hT1 hT2 (by norm_num)) zero_le_one (fun s' hs' _ _ => by
      rw [PMF.pure_apply] at hs'
      have : s' = s := by by_contra h; exact hs' (if_neg h)
      rw [this]
      exact (prob_pure_of_mem (E := {s'' : ℝ | s'' ≠ 0 ∧ |1 - s / s''| ≤ κ}) ⟨hg0, hw⟩).ge)
  rw [joint_pure] at h2
  have h2' := point_of_isDistC h2 (by norm_num)
  -- Lemma 1 at `((fun _ => s), (c, g))`
  have h1 := point_of_isDistC (lemma_1_one qL (D := PMF.pure (fun _ : Fin 1 => s))
    (C := PMF.pure (c, g)) hr hlo hβ₂0 h21 (isDistC_pure (A := A2) hA2 h2')
    (bounded_pure hT2 (by norm_num))) (by norm_num)
  intro σ hσ hloσ hσβ
  have := h1 σ hσ hloσ hσβ
  simp only [thm1Red]
  linarith

end FheSchemes.LWEtoAGCD
