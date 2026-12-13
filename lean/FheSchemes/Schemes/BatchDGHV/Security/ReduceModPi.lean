/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Simulation

/-!
# Reducing modulo the lattice `Π'` ([CLT13, §3.4, Game₁, App. B.3])

"We pre-reduce the term `X'·m + X·b` modulo the lattice `Π'` formed by the column vectors of
`x_0` and `Π`":
`Π' = [[q_0, q_{Π_0}, …], [0, Π'']]`, `Π''` with columns `ϖ_{i,·} + δ_{i,·}·2^{ρ'}`.

* `secY`: a section of `Y = ℤ^{ℓ+1}/(Π')` with first coordinate in `[0, q_0)` and the others in
  the box of `exists_rep_mem_ibox`;
* `vecRep_blockMat_mulVec`: `f⁻¹(Π'·y) = Σ_j y_{j+1}·Π_j` (the column `(q_0, 0, …, 0)` is `x_0`);
* `vecRep_eq_sec_add`: `f⁻¹(v) = f⁻¹(s([v])) + Σ_j y_j·Π_j` with `2^{ρ'−1}·|y_j| ⩽ V + 2^{ρ'}`
  when `|v_{j+1}| ⩽ V` — eq. (17) of App. B.3 in integer form.
-/

namespace FheSchemes.BatchDGHV

open Finset Matrix ApproxGCD

variable {ℓ : ℕ}

/-- Eq. (17) over `ℤ`: `ε·|t_k| ⩽ C` when `|(Bt)_i| ⩽ C` and `ε ⩽ |B_{ii}| − Λ_i`. -/
theorem abs_le_of_mulVec_le_int (B : Matrix (Fin ℓ) (Fin ℓ) ℤ) {ε : ℤ}
    (hε : ∀ i, ε ≤ |B i i| - offDiag B i) (t : Fin ℓ → ℤ) {C : ℤ}
    (hC : ∀ i, |(B *ᵥ t) i| ≤ C) (k : Fin ℓ) : ε * |t k| ≤ C := by
  have h := abs_le_of_mulVec_le (B.map (Int.cast : ℤ → ℚ)) (ε := ε) (fun i => by
      rw [offDiag_cast]; simp only [map_apply]; exact_mod_cast hε i)
    (fun i => (t i : ℚ)) (C := C) (fun i => by
      have : ((B.map (Int.cast : ℤ → ℚ)) *ᵥ fun i => (t i : ℚ)) i = ((B *ᵥ t) i : ℚ) := by
        simp [mulVec, dotProduct]
      rw [this]; exact_mod_cast hC i) k
  exact_mod_cast h

section
variable (q0 : ℕ) (cq : Fin ℓ → ℤ) (ρ' : ℕ) (w : Fin ℓ → Fin ℓ → ℤ)

/-- The column `j` of `Π'`, i.e. the vector of `Π_j`. -/
def piCol (j : Fin ℓ) : Fin (ℓ + 1) → ℤ := Fin.cons (cq j) fun k => w j k + δ j k * 2 ^ ρ'

lemma piMat_eq (j k : Fin ℓ) : piMat ρ' w k j = w j k + δ j k * 2 ^ ρ' := by
  simp only [piMat, δ]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

lemma vecRep_blockMat_mulVec {p : Fin ℓ → ℕ} (hm : CRTModuli (mods q0 p))
    (y : Fin (ℓ + 1) → ℤ) :
    vecRep q0 p (piMat' q0 cq ρ' w *ᵥ y) = ∑ j, y j.succ • vecRep q0 p (piCol cq ρ' w j) := by
  have hv : piMat' q0 cq ρ' w *ᵥ y =
      y 0 • (Fin.cons (q0 : ℤ) 0 : Fin (ℓ + 1) → ℤ) + ∑ j, y j.succ • piCol cq ρ' w j := by
    rw [piMat', blockMat_mulVec]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [piCol, mul_comm]
    · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        piCol, mulVec, dotProduct, Fin.tail, Pi.zero_apply, mul_zero, zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [piMat_eq]; ring
  have h0 : vecRep q0 p (Fin.cons (q0 : ℤ) 0) = 0 := by
    rw [← vecRep_cons_emod hm, Int.emod_self]
    have : (Fin.cons (0 : ℤ) 0 : Fin (ℓ + 1) → ℤ) = 0 := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this]; exact (vecHom hm).map_zero
  rw [hv, vecRep_add hm, vecRep_zsmul hm, h0, smul_zero, zero_add, vecRep_sum hm]
  simp only [vecRep_zsmul hm]

variable {q0}

theorem exists_sec (hq : 0 < q0) (hB : DiagDom (piMat ρ' w)) (y : ZQuot (piMat' q0 cq ρ' w)) :
    ∃ v : Fin (ℓ + 1) → ℤ, modB (piMat' q0 cq ρ' w) v = y ∧ 0 ≤ v 0 ∧ v 0 < q0 ∧
      Fin.tail v ∈ ibox (repWidth (piMat ρ' w)) := by
  induction y using QuotientAddGroup.induction_on with
  | H v =>
    obtain ⟨a, t, ht, h⟩ := exists_rep q0 cq (piMat ρ' w) hB v
    have hq' : (0 : ℤ) < q0 := by exact_mod_cast hq
    refine ⟨Fin.cons (a % q0) t, ?_, by simpa using Int.emod_nonneg a hq'.ne',
      by simpa using Int.emod_lt_of_pos a hq', by simpa using ht⟩
    change _ = modB (piMat' q0 cq ρ' w) v
    rw [piMat', h, modB_cons]
    congr 1
    conv_rhs => rw [← Int.emod_add_ediv_mul a q0]
    rw [add_zsmul, mul_zsmul, q0_smul_gen, zsmul_zero, add_zero]

/-- **The section** `s : Y → ℤ^{ℓ+1}`. -/
noncomputable def secY (y : ZQuot (piMat' q0 cq ρ' w)) : Fin (ℓ + 1) → ℤ :=
  open Classical in
  if h : 0 < q0 ∧ DiagDom (piMat ρ' w) then (exists_sec cq ρ' w h.1 h.2 y).choose else 0

lemma secY_spec (hq : 0 < q0) (hB : DiagDom (piMat ρ' w)) (y : ZQuot (piMat' q0 cq ρ' w)) :
    modB (piMat' q0 cq ρ' w) (secY cq ρ' w y) = y ∧ 0 ≤ secY cq ρ' w y 0 ∧
      secY cq ρ' w y 0 < q0 ∧ Fin.tail (secY cq ρ' w y) ∈ ibox (repWidth (piMat ρ' w)) := by
  rw [secY, dif_pos ⟨hq, hB⟩]
  exact (exists_sec cq ρ' w hq hB y).choose_spec

/-- Diagonal margin and box width of `Π''`. -/
lemma piMat_margin {ρ : ℕ} (hw : ∀ i j, |w i j| < 2 ^ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    (i : Fin ℓ) :
    (2 : ℤ) ^ (ρ' - 1) ≤ |piMat ρ' w i i| - offDiag (piMat ρ' w) i ∧
      |piMat ρ' w i i| + offDiag (piMat ρ' w) i ≤ 2 * 2 ^ ρ' := by
  have h1 := offDiag_piMat_add (ρ' := ρ') (w := w) i
  have h2 := sum_abs_w_le hw i
  have h3 := abs_add_le ((2 : ℤ) ^ ρ') (w i i)
  have h3' := abs_sub_abs_le_abs_add ((2 : ℤ) ^ ρ') (w i i)
  have h4 : (ℓ : ℤ) * 2 ^ (ρ + 2) ≤ 2 ^ ρ' := by exact_mod_cast hP
  have h5 : (2 : ℤ) ^ (ρ + 2) = 4 * 2 ^ ρ := by rw [pow_add]; ring
  have hρ' : 1 ≤ ρ' := by
    by_contra h0
    have : ρ' = 0 := by omega
    have hℓ : (1 : ℤ) ≤ ℓ := by exact_mod_cast Fin.pos i
    subst this
    have : (1 : ℤ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    simp at h4; nlinarith
  have h6 : (2 : ℤ) ^ ρ' = 2 * 2 ^ (ρ' - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) ≤ 2 ^ ρ' := by positivity
  rw [piMat_diag]
  rw [abs_of_nonneg hpos] at h3 h3'
  have hℓ : (1 : ℤ) ≤ ℓ := by exact_mod_cast Fin.pos i
  have h7 : (ℓ : ℤ) * (2 ^ ρ - 1) ≤ ℓ * 2 ^ ρ := by nlinarith
  constructor <;> nlinarith [abs_nonneg (w i i)]

end

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ} (cq : Fin ℓ → ℤ) {ρ ρ' : ℕ} (w : Fin ℓ → Fin ℓ → ℤ)

/-- **Reduction modulo `Π'`**: `f⁻¹(v) = f⁻¹(s([v])) + Σ_j y_j·Π_j` with
`2^{ρ'−1}·|y_j| ⩽ V + 2^{ρ'}` when `|v_{j+1}| ⩽ V`. -/
theorem vecRep_eq_sec_add (hm : CRTModuli (mods q0 p)) (hw : ∀ i j, |w i j| < 2 ^ ρ)
    (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ') (v : Fin (ℓ + 1) → ℤ) {V : ℤ} (hv : ∀ k : Fin ℓ, |v k.succ| ≤ V) :
    ∃ y : Fin ℓ → ℤ, (∀ k, 2 ^ (ρ' - 1) * |y k| ≤ V + 2 ^ ρ') ∧
      vecRep q0 p v = vecRep q0 p (secY cq ρ' w (modB (piMat' q0 cq ρ' w) v)) +
        ∑ j, y j • vecRep q0 p (piCol cq ρ' w j) := by
  have hB : DiagDom (piMat ρ' w) := fun i => by
    have := (piMat_margin ρ' w hw hP i).1
    have : (0 : ℤ) < 2 ^ (ρ' - 1) := by positivity
    linarith
  obtain ⟨hs, -, -, hbox⟩ := secY_spec cq ρ' w (q0_pos hm) hB (modB (piMat' q0 cq ρ' w) v)
  set s := secY cq ρ' w (modB (piMat' q0 cq ρ' w) v)
  obtain ⟨yy, hyy⟩ := modB_eq_iff.1 hs
  refine ⟨Fin.tail yy, fun k => ?_, ?_⟩
  · have htail : piMat ρ' w *ᵥ Fin.tail yy = Fin.tail (v - s) := by
      have := congrArg Fin.tail hyy
      rw [piMat', blockMat_mulVec] at this
      simpa using this
    refine abs_le_of_mulVec_le_int _ (fun i => (piMat_margin ρ' w hw hP i).1) _ (fun i => ?_) k
    rw [htail]
    simp only [ibox, Fintype.mem_piFinset, mem_Icc] at hbox
    have hb : -repWidth (piMat ρ' w) i ≤ s i.succ ∧ s i.succ ≤ repWidth (piMat ρ' w) i := hbox i
    have hwid : repWidth (piMat ρ' w) i ≤ 2 ^ ρ' := by
      have := (piMat_margin ρ' w hw hP i).2
      unfold repWidth; omega
    have := abs_le.1 (hv i)
    show |v i.succ - s i.succ| ≤ V + 2 ^ ρ'
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · have : v = s + piMat' q0 cq ρ' w *ᵥ yy := by rw [hyy]; abel
    conv_lhs => rw [this]
    rw [vecRep_add hm, vecRep_blockMat_mulVec q0 cq ρ' w hm]
    rfl

end

end FheSchemes.BatchDGHV
