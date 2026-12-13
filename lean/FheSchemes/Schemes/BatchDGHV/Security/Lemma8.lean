/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.BlockLattice
import FheSchemes.Schemes.BatchDGHV.Algorithms

/-!
# Lemma 8 of [CLT13] (App. B.4–B.5)

"**Lemma 8.** The distribution of `X` is `ε`-statistically close to uniform over `Y^τ`, where
`ε = ℓ²·τ·2^{ρ−ρ'+2}`."

As in [CLT13, App. B.5] ("it suffices to show that the distribution of the vectors
`r_i = (r_{i,0}, …, r_{i,ℓ−1})` is statistically close to uniform modulo `Π''`"), we prove the
statement for the residue part: the `τ` vectors `r_i`, with coordinates uniform in
`(−2^{ρ'−1}, 2^{ρ'−1})` as in KeyGen ([CLT13, §3.1]), are, modulo the lattice spanned by the
columns of
`Π'' = (ϖ_{j,i} + δ_{i,j}·2^{ρ'})_{i,j}`, `ε`-close to `τ` independent uniform classes of
`ℤ^ℓ/(Π'')`. (The quotient coordinate, uniform modulo `q_0` and independent, is treated where
the full lattice `Π'` is used.)

Differences from the paper's proof, all in the paper's favour of rigour:
* `|U_0| = (2^{ρ'} − 1)^ℓ`, not `2^{ρ'·ℓ}` (the interval `(−2^{ρ'−1}, 2^{ρ'−1})` is open);
* `|ℤ^ℓ/(Π'')|` is bounded above by exhibiting representatives in a box
  (`card_zQuot_le`) instead of Hadamard's inequality;
* the hypotheses `ρ ⩾ 1`, `ℓ ⩾ 1` and `ℓ·2^{ρ+2} ⩽ 2^{ρ'}` (implicit in the paper's
  `ρ' ≫ ρ + log ℓ`) are stated.
-/

namespace FheSchemes.BatchDGHV

open Finset Matrix PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- **Definition** (`Π''`, [CLT13, eq. (6), App. B.3]): column `i` holds the residues
`ϖ_{i,j} + δ_{i,j}·2^{ρ'}` of `Π_i/2` modulo `p_j`. -/
def piMat (ρ' : ℕ) (w : Fin ℓ → Fin ℓ → ℤ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  fun j i => w i j + if j = i then 2 ^ ρ' else 0

section
variable {ρ ρ' : ℕ} {w : Fin ℓ → Fin ℓ → ℤ}

lemma offDiag_piMat_add (i : Fin ℓ) :
    offDiag (piMat ρ' w) i + |w i i| = ∑ k, |w k i| := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), add_comm, offDiag]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp [piMat, Ne.symm (ne_of_mem_erase hk)]

lemma sum_abs_w_le (hw : ∀ i j, |w i j| < 2 ^ ρ) (i : Fin ℓ) :
    ∑ k, |w k i| ≤ ℓ * (2 ^ ρ - 1) := by
  calc ∑ k, |w k i| ≤ ∑ _k : Fin ℓ, ((2 : ℤ) ^ ρ - 1) :=
        sum_le_sum fun k _ => by have := hw k i; omega
    _ = ℓ * (2 ^ ρ - 1) := by simp; ring

lemma piMat_diag (i : Fin ℓ) : piMat ρ' w i i = 2 ^ ρ' + w i i := by
  simp [piMat, add_comm]

/-- `Π''` is diagonally dominant (Definition 5) when `ℓ·2^ρ ⩽ 2^{ρ'}`. -/
theorem diagDom_piMat (hw : ∀ i j, |w i j| < 2 ^ ρ) (hP : (ℓ : ℤ) * 2 ^ ρ ≤ 2 ^ ρ') :
    DiagDom (piMat ρ' w) := fun i => by
  have h1 := offDiag_piMat_add (ρ' := ρ') (w := w) i
  have h2 := sum_abs_w_le hw i
  have h3 := le_abs_self (piMat ρ' w i i)
  have h4 := neg_abs_le (w i i)
  have h5 : (1 : ℤ) ≤ ℓ := by exact_mod_cast Fin.pos i
  rw [piMat_diag] at h3 ⊢
  nlinarith
end

/-- The arithmetic of [CLT13, eqs. (18)–(19)]: with `A ⩾ P − ℓR − 1` and `4ℓR ⩽ P`,
`ℓ(P − 1 − A)/(P − 1) + ℓ(P + ℓR − A)/(P + ℓR) ⩽ 4ℓ²R/P`. -/
lemma lemma8_real {L R P A : ℝ} (hL : 1 ≤ L) (hR : 2 ≤ R) (hP4 : 4 * (L * R) ≤ P)
    (hA1 : P - L * R ≤ A + 1) (hAs : A ≤ P - 1) :
    L * ((P - 1) - A) / (P - 1) + L * ((P + L * R) - A) / (P + L * R) ≤ L ^ 2 * R * 4 / P := by
  have hLR : 2 ≤ L * R := by nlinarith
  have hPpos : 0 < P - 1 := by linarith
  have e1 : L * ((P - 1) - A) / (P - 1) ≤ (L ^ 2 * R + L) / P := by
    rw [div_le_div_iff₀ hPpos (by linarith)]
    have h1 : (P - 1) - A ≤ L * R := by linarith
    have h2 : L * ((P - 1) - A) ≤ L * (L * R) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ L * ((P - 1) - A) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have e2 : L * ((P + L * R) - A) / (P + L * R) ≤ (2 * L ^ 2 * R + L) / P := by
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    have h1 : (P + L * R) - A ≤ 2 * (L * R) + 1 := by linarith
    have h2 : L * ((P + L * R) - A) ≤ L * (2 * (L * R) + 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ L * ((P + L * R) - A) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  calc _ ≤ (L ^ 2 * R + L) / P + (2 * L ^ 2 * R + L) / P := add_le_add e1 e2
    _ = (3 * L ^ 2 * R + 2 * L) / P := by ring
    _ ≤ L ^ 2 * R * 4 / P := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith

/-- The residue part of `X` modulo `Π''`: the class of `r_i` for each `1 ⩽ i ⩽ τ`. -/
noncomputable def resModPi (ρ' : ℕ) (w : Fin ℓ → Fin ℓ → ℤ)
    (rx : Fin τ → Fin ℓ → Fin (rCount (ρ' - 1))) : Fin τ → ZQuot (piMat ρ' w) :=
  fun i => modB (piMat ρ' w) fun j => noiseOf (ρ' - 1) (rx i j)

/-- The bound `ε = ℓ²·τ·2^{ρ−ρ'+2}` of Lemma 8. -/
noncomputable def eps8 (ℓ τ ρ ρ' : ℕ) : ℝ := ℓ ^ 2 * τ * 2 ^ ρ * 4 / 2 ^ ρ'

/-- One vector of Lemma 8: `r ← (−2^{ρ'−1}, 2^{ρ'−1})^ℓ` (written `[−H, H]`, `2H + 1 = 2^{ρ'} − 1`)
is `4ℓ²·2^{ρ−ρ'}`-close to uniform modulo `Π''` ([CLT13, eqs. (18)–(19)]). -/
theorem lemma8_single {ρ ρ' : ℕ} (w : Fin ℓ → Fin ℓ → ℤ) (hw : ∀ i j, |w i j| < 2 ^ ρ)
    (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    [Fintype (ZQuot (piMat ρ' w))] (H : ℕ) (hH0 : 2 * H + 1 = 2 ^ ρ' - 1) :
    tv ((uniform (Fin ℓ → Fin (2 * H + 1))).map fun r => modB (piMat ρ' w) fun i => cen H (r i))
      (uniform (ZQuot (piMat ρ' w))) ≤ ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') := by
  set P : ℕ := 2 ^ ρ'
  set R : ℕ := 2 ^ ρ
  have hR2 : 2 ≤ R := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ R := Nat.pow_le_pow_right (by norm_num) hρ
  have hP4 : 4 * (ℓ * R) ≤ P := by
    have : 2 ^ (ρ + 2) = 4 * R := by rw [pow_add]; ring
    rw [this] at hP; nlinarith
  have hH : 2 * H + 1 = P - 1 := hH0
  set h : ℕ := (P - ℓ * R) / 2
  have hwℓ : ∀ i, ∑ j, |w j i| ≤ ℓ * ((R : ℤ) - 1) := fun i => by
    have := sum_abs_w_le hw i; simpa [R] using this
  -- the box `U_0'` of [CLT13, App. (piMat ρ' w).5]
  have hΔ : ∀ i, 2 * (h : ℤ) < (piMat ρ' w) i i - offDiag (piMat ρ' w) i := fun i => by
    have h1 := offDiag_piMat_add (ρ' := ρ') (w := w) i
    have h2 := hwℓ i
    have h4 := neg_abs_le (w i i)
    have h5 : 2 * h ≤ P - ℓ * R := Nat.mul_div_le _ _
    have h6 : 2 * (h : ℤ) ≤ (P : ℤ) - ℓ * R := by
      zify [show ℓ * R ≤ P by omega] at h5; linarith
    rw [show (piMat ρ' w) i i = 2 ^ ρ' + w i i from piMat_diag i]
    have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
    have : ((P : ℕ) : ℤ) = 2 ^ ρ' := by simp [P]
    nlinarith
  have hhH : ∀ _ : Fin ℓ, h ≤ H := fun _ => by
    have : 2 * h ≤ P - ℓ * R := Nat.mul_div_le _ _
    have : 2 ≤ ℓ * R := by nlinarith
    omega
  have htv := tv_mod_uniform (piMat ρ' w) H (fun _ => h) hhH hΔ
  -- `|ℤ^ℓ/(Π'')| ⩽ (2^{ρ'} + ℓ·2^ρ)^ℓ`
  have hdom : DiagDom (piMat ρ' w) := diagDom_piMat hw (by
    have : (4 : ℤ) * (ℓ * R) ≤ P := by exact_mod_cast hP4
    simp only [P, R] at this; push_cast at this; nlinarith [pow_pos (two_pos : (0:ℤ) < 2) ρ])
  have hcard : Fintype.card (ZQuot (piMat ρ' w)) ≤ (P + ℓ * R) ^ ℓ := by
    refine (card_zQuot_le (piMat ρ' w) hdom).trans ?_
    have := Finset.prod_le_pow_card (univ : Finset (Fin ℓ))
      (fun i => (2 * repWidth (piMat ρ' w) i + 1).toNat) (P + ℓ * R) fun i _ => by
        have h1 := offDiag_piMat_add (ρ' := ρ') (w := w) i
        have h2 := hwℓ i
        have h3 : |(piMat ρ' w) i i| ≤ 2 ^ ρ' + |w i i| := by
          rw [show (piMat ρ' w) i i = 2 ^ ρ' + w i i from piMat_diag i]
          exact (abs_add_le _ _).trans (by simp)
        have h5 : 2 * repWidth (piMat ρ' w) i ≤ |(piMat ρ' w) i i| + offDiag (piMat ρ' w) i := Int.mul_ediv_self_le (by norm_num)
        have : ((P : ℕ) : ℤ) = 2 ^ ρ' := by simp [P]
        have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
        have : 2 * repWidth (piMat ρ' w) i + 1 ≤ ((P + ℓ * R : ℕ) : ℤ) := by push_cast; nlinarith
        omega
    simpa using this
  -- numeric bounds
  set A : ℕ := 2 * h + 1
  have hAP : P - ℓ * R ≤ A + 1 := by
    have := Nat.div_add_mod (P - ℓ * R) 2; have := Nat.mod_lt (P - ℓ * R) (show 2 > 0 by norm_num)
    simp only [A, h]; omega
  have hAs : A ≤ P - 1 := by
    have : 2 * h ≤ P - ℓ * R := Nat.mul_div_le _ _
    have : 2 ≤ ℓ * R := by nlinarith
    omega
  have hprod : (∏ _i : Fin ℓ, (2 * h + 1) : ℕ) = A ^ ℓ := by simp [A]
  rw [hprod] at htv
  have hs0 : 0 < 2 * H + 1 := by omega
  have t1 := one_sub_pow_div_le hs0 (show A ≤ 2 * H + 1 by omega) ℓ
  have t2 := one_sub_pow_div_le (A := A) (s := P + ℓ * R) (by omega) (by omega) ℓ
  have t2' : 1 - ((A ^ ℓ : ℕ) : ENNReal) / Fintype.card (ZQuot (piMat ρ' w)) ≤
      1 - ((A ^ ℓ : ℕ) : ENNReal) / (((P + ℓ * R) ^ ℓ : ℕ) : ENNReal) := by
    gcongr
  -- single vector
  · refine htv.trans ((add_le_add t1 (t2'.trans t2)).trans ?_)
    have hAr1 : (A : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ 2 * H + 1 by omega)
    have hAr2 : (A : ℝ) ≤ ((P + ℓ * R : ℕ) : ℝ) := by exact_mod_cast (show A ≤ P + ℓ * R by omega)
    rw [← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hAr1)) (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hAr2)) (Nat.cast_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hc1 : ((2 * H + 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
      rw [hH, Nat.cast_sub (by omega)]; simp
    have hc2 : ((P + ℓ * R : ℕ) : ℝ) = (P : ℝ) + ℓ * R := by push_cast; ring
    have hPr : (2 : ℝ) ^ ρ' = P := by simp [P]
    have hRr : (2 : ℝ) ^ ρ = R := by simp [R]
    rw [hc1, hc2, hPr, hRr]
    have hA1 : (P : ℝ) - ℓ * R ≤ A + 1 := by
      have : ((P - ℓ * R : ℕ) : ℝ) ≤ A + 1 := by exact_mod_cast hAP
      rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
    rw [hc1] at hAr1
    exact lemma8_real (by exact_mod_cast hℓ) (by exact_mod_cast hR2) (by exact_mod_cast hP4) hA1 hAr1

/-- **Lemma 8** ([CLT13, App. B.4–B.5]). -/
theorem lemma_8 {ρ ρ' : ℕ} (w : Fin ℓ → Fin ℓ → ℤ) (hw : ∀ i j, |w i j| < 2 ^ ρ)
    (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    [Fintype (ZQuot (piMat ρ' w))] :
    tv ((uniform (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1)))).map (resModPi ρ' w))
      (uniform (Fin τ → ZQuot (piMat ρ' w))) ≤ ENNReal.ofReal (eps8 ℓ τ ρ ρ') := by
  have hρ' : 1 ≤ ρ' := by
    by_contra h0
    have : ρ' = 0 := by omega
    subst this
    have : 2 ^ 2 ≤ 2 ^ (ρ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at hP; nlinarith
  have hH0 : 2 * (2 ^ (ρ' - 1) - 1) + 1 = 2 ^ ρ' - 1 := by
    have h2 : 2 ^ ρ' = 2 * 2 ^ (ρ' - 1) := by
      rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := ρ' - 1)
    omega
  have hsingle := lemma8_single w hw hℓ hρ hP (2 ^ (ρ' - 1) - 1) hH0
  have hcen : ∀ r : Fin ℓ → Fin (rCount (ρ' - 1)),
      (fun j => noiseOf (ρ' - 1) (r j)) = fun j => cen (2 ^ (ρ' - 1) - 1) (r j) := fun r => by
    funext j
    simp only [noiseOf, cen]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
    ring
  have hmap : (uniform (Fin τ → Fin ℓ → Fin (rCount (ρ' - 1)))).map (resModPi ρ' w) =
      iid ((uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun r =>
        modB (piMat ρ' w) fun j => cen (2 ^ (ρ' - 1) - 1) (r j)) τ := by
    have e := iid_bind_pure_comp (uniform (Fin ℓ → Fin (rCount (ρ' - 1))))
      (fun r => modB (piMat ρ' w) fun j => cen (2 ^ (ρ' - 1) - 1) (r j)) τ
    rw [← iid_uniform, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp,
      show (PMF.pure ∘ fun r : Fin ℓ → Fin (rCount (ρ' - 1)) =>
        modB (piMat ρ' w) fun j => cen (2 ^ (ρ' - 1) - 1) (r j)) =
        fun r => PMF.pure (modB (piMat ρ' w) fun j => cen (2 ^ (ρ' - 1) - 1) (r j)) from rfl, ← e]
    congr 1; funext c
    show PMF.pure (resModPi ρ' w c) = _
    congr 1; funext i
    exact congrArg _ (hcen (c i))
  rw [hmap, ← iid_uniform (α := ZQuot (piMat ρ' w)) τ]
  have hτ : (τ : ENNReal) * ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') =
      ENNReal.ofReal (eps8 ℓ τ ρ ρ') := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), eps8]
    congr 1; ring
  rw [← hτ]
  exact (tv_iid_le _ _ τ).trans (by gcongr)

/-! ### Lemma 8 over `Y = ℤ^{ℓ+1}/(Π')` -/

/-- **Definition** (`Π'`, [CLT13, §3.4]): first row `(q_0, q_{Π_0}, …, q_{Π_{ℓ−1}})`, then `Π''`. -/
abbrev piMat' (q0 : ℕ) (cq : Fin ℓ → ℤ) (ρ' : ℕ) (w : Fin ℓ → Fin ℓ → ℤ) :
    Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℤ :=
  blockMat q0 cq (piMat ρ' w)

/-- The distribution of one column `(q_i mod q_0, r_{i,0}, …, r_{i,ℓ−1})` of `X` modulo `Π'`. -/
noncomputable def colDist (q0 : ℕ) [NeZero q0] (cq : Fin ℓ → ℤ) (ρ' : ℕ)
    (w : Fin ℓ → Fin ℓ → ℤ) : PMF (ZQuot (piMat' q0 cq ρ' w)) :=
  (uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).bind fun r =>
    (uniform (Fin q0)).map fun a : Fin q0 =>
      modB (piMat' q0 cq ρ' w) (Fin.cons ((a : ℕ) : ℤ) fun j => noiseOf (ρ' - 1) (r j))

/-- One column of `X` modulo `Π'` is `4ℓ²·2^{ρ−ρ'}`-close to uniform on `Y` ([CLT13, App. B.4]). -/
theorem tv_colDist_le {ρ ρ' q0 : ℕ} [NeZero q0] (cq : Fin ℓ → ℤ) (w : Fin ℓ → Fin ℓ → ℤ)
    (hw : ∀ i j, |w i j| < 2 ^ ρ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    [Fintype (ZQuot (piMat ρ' w))] [Fintype (ZQuot (piMat' q0 cq ρ' w))]
    [Fintype (genK q0 cq (piMat ρ' w))]
    [Fintype (ZQuot (piMat' q0 cq ρ' w) ⧸ genK q0 cq (piMat ρ' w))] :
    tv (colDist q0 cq ρ' w) (uniform (ZQuot (piMat' q0 cq ρ' w))) ≤
      ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') := by
  have hdom : DiagDom (piMat ρ' w) := diagDom_piMat hw (by
    have h4 : (ℓ : ℤ) * 2 ^ (ρ + 2) ≤ 2 ^ ρ' := by exact_mod_cast hP
    have : (2 : ℤ) ^ (ρ + 2) = 4 * 2 ^ ρ := by rw [pow_add]; ring
    rw [this] at h4
    have : (0 : ℤ) ≤ ℓ * 2 ^ ρ := by positivity
    linarith)
  have h1 := tv_cons_uniform q0 cq (piMat ρ' w) hdom (Nat.pos_of_ne_zero (NeZero.ne q0))
    ((uniform (Fin ℓ → Fin (rCount (ρ' - 1)))).map fun r j => noiseOf (ρ' - 1) (r j))
  rw [PMF.bind_map] at h1
  refine h1.trans ?_
  rw [map_comp]
  have hρ' : 1 ≤ ρ' := by
    by_contra h0
    have : ρ' = 0 := by omega
    subst this
    have : 2 ^ 2 ≤ 2 ^ (ρ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at hP; nlinarith
  have hH0 : 2 * (2 ^ (ρ' - 1) - 1) + 1 = 2 ^ ρ' - 1 := by
    have h2 : 2 ^ ρ' = 2 * 2 ^ (ρ' - 1) := by
      rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := ρ' - 1)
    omega
  have hs := lemma8_single w hw hℓ hρ hP (2 ^ (ρ' - 1) - 1) hH0
  have hcen : ∀ r : Fin ℓ → Fin (rCount (ρ' - 1)),
      (fun j => noiseOf (ρ' - 1) (r j)) = fun j => cen (2 ^ (ρ' - 1) - 1) (r j) := fun r => by
    funext j
    simp only [noiseOf, cen]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
    ring
  have : (modB (piMat ρ' w) ∘ fun (r : Fin ℓ → Fin (rCount (ρ' - 1))) j => noiseOf (ρ' - 1) (r j)) =
      fun r => modB (piMat ρ' w) fun j => cen (2 ^ (ρ' - 1) - 1) (r j) := by
    funext r; simp only [Function.comp]; rw [hcen]
  rw [this]
  exact hs

/-- **Lemma 8** ([CLT13, App. B.4]) as stated: the `τ` columns of `X`, with first coordinates
uniform modulo `q_0` and independent of the residues, are `ε`-close to uniform over `Y^τ`,
`ε = ℓ²·τ·2^{ρ−ρ'+2}`. -/
theorem lemma_8' {ρ ρ' q0 : ℕ} [NeZero q0] (cq : Fin ℓ → ℤ) (w : Fin ℓ → Fin ℓ → ℤ)
    (hw : ∀ i j, |w i j| < 2 ^ ρ) (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hP : ℓ * 2 ^ (ρ + 2) ≤ 2 ^ ρ')
    [Fintype (ZQuot (piMat ρ' w))] [Fintype (ZQuot (piMat' q0 cq ρ' w))]
    [Fintype (genK q0 cq (piMat ρ' w))]
    [Fintype (ZQuot (piMat' q0 cq ρ' w) ⧸ genK q0 cq (piMat ρ' w))] :
    tv (iid (colDist q0 cq ρ' w) τ) (uniform (Fin τ → ZQuot (piMat' q0 cq ρ' w))) ≤
      ENNReal.ofReal (eps8 ℓ τ ρ ρ') := by
  have hcol := tv_colDist_le (q0 := q0) cq w hw hℓ hρ hP
  rw [← iid_uniform]
  have hτ : (τ : ENNReal) * ENNReal.ofReal (ℓ ^ 2 * 2 ^ ρ * 4 / 2 ^ ρ') =
      ENNReal.ofReal (eps8 ℓ τ ρ ρ') := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), eps8]
    congr 1; ring
  rw [← hτ]
  exact (tv_iid_le _ _ τ).trans (by gcongr)

end FheSchemes.BatchDGHV
