/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Correctness
import FheSchemes.Lattice.Decomp.Correctness
import FheSchemes.Common.CanonicalEmbeddingInverse

/-!
# CKKS key switching with a special modulus `P` ([BTH22, §2])

[BTH22, §2]: "A CKKS switching key `swk^{s→s'}_{QP}` is a vector of R-LWE samples
`(−a^{(i)}·s' + w_i·P·s + e^{(i)}, a^{(i)}) ∈ R²_{QP}` for `1 ≤ i ≤ β`, `w = (w_1, …, w_β)` an
integer basis decomposition and `P` a secondary modulus … `KeySwitch` … re-encrypt[s] a ciphertext
`ct^s = (c₀, c₁)` to a ciphertext `ct^{s'} = (c'₀, c'₁)` by computing
`(c'₀, c'₁) = (c₀, 0) + ⌊P⁻¹·⟨w⁻¹(c₁), swk^{s→s'}⟩⌉`. … the error … is `⟨w⁻¹(c₁), e⟩`."

We take the base-`ω` basis `w_i = ω^i` (`0 ≤ i < β`, `Q ≤ ω^β`) and the unsigned digits of
`Lattice.Decomp` (`digitNat`), lifted to integer polynomials (`digitsZ`). With `β = 1`, `ω ≥ Q`
this is the relinearization key of [CKKS17, §3.4] (`evkGen`, with `s²` replaced by `s`).

* `swkGen`, `keySwitch` : the algorithms of [BTH22, §2];
* `keySwitch_phase` : `⟨KeySwitch(c), (1, S')⟩ = ⟨c, (1, S)⟩ + e (mod Q)` where the integer
  polynomial `e = P⁻¹·⟨w⁻¹(c₁), e⃗⟩ + τ` (`τ` the rounding of `⌊P⁻¹·⌉` evaluated at `(1, S')`)
  has every coefficient bounded by `ksBound = P⁻¹·β·N(ω−1)·B_e + N/2·(1 + h')` (worst case;
  `‖S'‖^can ≤ h'`, `‖e^{(i)}‖^can ≤ B_e`).

*Deviation.* Unsigned digits give `ω − 1` where balanced digits would give `ω/2`.
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical IntLift Decomp

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- `(r : S)` for `r : ℝ`. -/
local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

/-- **Algorithm** (`w⁻¹(c)`, base-`ω` digits as integer polynomials). The `j`-th digit of the
representative `c_i ∈ [0, Q)` of every coefficient. -/
noncomputable def digitsZ {Q : ℕ} (ω β : ℕ) (x : Rq Q N) : Fin β → NegacyclicRing ℤ N :=
  fun j => ofCoeffs fun i => ((digitNat ω (coeff x i).val j : ℕ) : ℤ)

/-- **Algorithm** (switching key `swk^{s→s'}_{M}`, [BTH22, §2]) over `R_M`, `M = P·Q`:
`swk_j = (−a_j·s' + e_j + ω^j·P·s, a_j)`. -/
noncomputable def swkGen {M : ℕ} (P ω β : ℕ) (s s' : Rq M N) (a e : Fin β → Rq M N) :
    Fin β → Ct M N :=
  fun j => ⟨-a j * s' + e j + ((ω ^ (j : ℕ) * P : ℕ) : Rq M N) * s, a j⟩

/-- **Algorithm** (`KeySwitch`, [BTH22, §2]).
`(c₀, c₁) ↦ (c₀, 0) + ⌊P⁻¹·⟨w⁻¹(c₁), swk⟩⌉ (mod Q)`; `⌊P⁻¹·⌉` is the rescaling
`RS_{P·Q → Q}` of [CKKS17, §3.3]. -/
noncomputable def keySwitch {Q : ℕ} (P ω β : ℕ) (swk : Fin β → Ct (P * Q) N) (c : Ct Q N) :
    Ct Q N :=
  let D : Fin β → Rq (P * Q) N := fun j => (π (P * Q)) (digitsZ ω β c.c1 j)
  let u := rescale (P * Q) Q ⟨∑ j, D j * (swk j).c0, ∑ j, D j * (swk j).c1⟩
  ⟨c.c0 + u.c0, u.c1⟩

/-- The worst-case bound of the key-switching error: `P⁻¹·β·N(ω−1)·B_e + N/2·(1 + h')`. -/
noncomputable def ksBound (N P ω β : ℕ) (Be h : ℝ) : ℝ :=
  (P : ℝ)⁻¹ * (β * (N * ((ω : ℝ) - 1)) * Be) + N * (1 / 2) * (1 + h)

/-- The value lift `x ↦ (val x_i)_i` of `x ∈ R_Q`. -/
noncomputable def valLift {Q : ℕ} (x : Rq Q N) : NegacyclicRing ℤ N :=
  ofCoeffs fun i => ((coeff x i).val : ℤ)

/-- **Lemma.** `Σ_j ω^j·w⁻¹(x)_j = (val x_i)_i` when `Q ≤ ω^β`. -/
theorem sum_pow_mul_digitsZ {Q ω β : ℕ} [NeZero Q] (hω : Q ≤ ω ^ β) (x : Rq Q N) :
    ∑ j : Fin β, ((ω ^ (j : ℕ) : ℕ) : NegacyclicRing ℤ N) * digitsZ ω β x j = valLift x := by
  refine ext_coeff fun i => ?_
  simp only [map_sum, Finset.sum_apply, NegacyclicRing.coeff_natCast_mul, digitsZ, valLift,
    coeff_ofCoeffs]
  have h := sum_digitNat_mul_pow ω (coeff x i).val β
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hω)] at h
  have h' : ((∑ j : Fin β, digitNat ω (coeff x i).val j * ω ^ (j : ℕ) : ℕ) : ℤ)
      = ((coeff x i).val : ℤ) := by rw [h]
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Lemma.** `(val x_i)_i ≡ [x]_Q (mod Q)`. -/
theorem valLift_eq {Q : ℕ} [Fact (1 < Q)] (x : Rq Q N) :
    ∃ k, valLift x = liftZ x + (Q : NegacyclicRing ℤ N) * k := by
  obtain ⟨k, hk⟩ := exists_eq_natCast_mul (q := Q) (valLift x - liftZ x) (by
    rw [map_sub, map_liftZ, sub_eq_zero]
    refine ext_coeff fun i => ?_
    simp [valLift, coeff_map, coeff_ofCoeffs])
  exact ⟨k, by linear_combination hk⟩

/-- **Lemma.** `‖w⁻¹(x)_j‖^can ≤ N(ω − 1)`. -/
theorem canNorm_digitsZ_le {Q ω β : ℕ} (hω : 0 < ω) (x : Rq Q N) (j : Fin β) :
    canNorm (digitsZ ω β x j) ≤ N * ((ω : ℝ) - 1) := by
  refine (canNorm_ofCoeffs_le _).trans ?_
  have : ∀ i : Fin N, |(((digitNat ω (coeff x i).val j : ℕ) : ℤ) : ℝ)| ≤ (ω : ℝ) - 1 := by
    intro i
    have hlt := digitNat_lt hω (coeff x i).val j
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have : ((digitNat ω (coeff x i).val j : ℕ) : ℝ) + 1 ≤ ω := by exact_mod_cast hlt
    linarith
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem** (phase of a switching key). `⟨swk_j, (1, S')⟩ = e_j + ω^j·P·S (mod M)`. -/
theorem phaseZ_swkGen {M : ℕ} [Fact (1 < M)] (P ω β : ℕ) {S S' : NegacyclicRing ℤ N}
    (a : Fin β → Rq M N) (E : Fin β → NegacyclicRing ℤ N) (j : Fin β) :
    ∃ k, phaseZ S' (swkGen P ω β ((π M) S) ((π M) S') a (fun j => (π M) (E j)) j)
      = E j + ((ω ^ (j : ℕ) * P : ℕ) : NegacyclicRing ℤ N) * S + (M : NegacyclicRing ℤ N) * k := by
  have ha : a j = (π M) (liftZ (a j)) := (map_liftZ (a j)).symm
  have hc0 : (swkGen P ω β ((π M) S) ((π M) S') a (fun j => (π M) (E j)) j).c0
      = (π M) (-liftZ (a j) * S' + E j + ((ω ^ (j : ℕ) * P : ℕ) : NegacyclicRing ℤ N) * S) := by
    simp only [swkGen, map_add, map_mul, map_neg, map_natCast]; rw [← ha]
  obtain ⟨k₀, hk₀⟩ := liftZ_map (q := M)
    (-liftZ (a j) * S' + E j + ((ω ^ (j : ℕ) * P : ℕ) : NegacyclicRing ℤ N) * S)
  refine ⟨k₀, ?_⟩
  simp only [phaseZ]
  rw [hc0, hk₀]
  simp only [swkGen]
  ring

/-- **Theorem** (correctness of `KeySwitch`, [BTH22, §2], worst case). If `swk` switches from `S`
to `S'` over `R_{P·Q}` (errors `‖e_j‖^can ≤ B_e`, `‖S'‖^can ≤ h'`), then for every `c`,
`⟨KeySwitch(c), (1, S')⟩ = ⟨c, (1, S)⟩ + e + Q·k` with an integer polynomial `e` whose
coefficients are bounded by `ksBound`. -/
theorem keySwitch_phase {Q P ω β : ℕ} [NeZero Q] [NeZero P] [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hω : Q ≤ ω ^ β) (hω0 : 0 < ω) {S S' : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N}
    {h Be : ℝ} (hS' : canNorm S' ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * Q) N)
    (c : Ct Q N) :
    ∃ e k : NegacyclicRing ℤ N, (∀ i, |((coeff e i : ℤ) : ℝ)| ≤ ksBound N P ω β Be h) ∧
      phaseZ S' (keySwitch P ω β (swkGen P ω β ((π (P * Q)) S) ((π (P * Q)) S') a
          (fun j => (π (P * Q)) (E j))) c)
        = phaseZ S c + e + (Q : NegacyclicRing ℤ N) * k := by
  set swk := swkGen P ω β ((π (P * Q)) S) ((π (P * Q)) S') a (fun j => (π (P * Q)) (E j))
    with hswk
  set D := digitsZ ω β c.c1 with hD
  set U : Ct (P * Q) N := ⟨∑ j, (π (P * Q)) (D j) * (swk j).c0,
    ∑ j, (π (P * Q)) (D j) * (swk j).c1⟩ with hU
  -- phase of `U` over `ℤ`
  have hUc0 : U.c0 = (π (P * Q)) (∑ j, D j * liftZ (swk j).c0) := by
    simp only [hU, map_sum, map_mul, map_liftZ]
  have hUc1 : U.c1 = (π (P * Q)) (∑ j, D j * liftZ (swk j).c1) := by
    simp only [hU, map_sum, map_mul, map_liftZ]
  obtain ⟨k₀, hk₀⟩ := liftZ_map (q := P * Q) (∑ j, D j * liftZ (swk j).c0)
  obtain ⟨k₁, hk₁⟩ := liftZ_map (q := P * Q) (∑ j, D j * liftZ (swk j).c1)
  choose ks hks using fun j => phaseZ_swkGen (M := P * Q) P ω β (S := S) (S' := S') a E j
  obtain ⟨kv, hkv⟩ := valLift_eq c.c1
  have hsum := sum_pow_mul_digitsZ (N := N) hω c.c1
  have hphU : phaseZ S' U = (P : NegacyclicRing ℤ N) * S * liftZ c.c1 + ∑ j, D j * E j
      + ((P * Q : ℕ) : NegacyclicRing ℤ N) * (k₀ + k₁ * S' + ∑ j, D j * ks j + S * kv) := by
    have hph : phaseZ S' U = ∑ j, D j * phaseZ S' (swk j)
        + ((P * Q : ℕ) : NegacyclicRing ℤ N) * (k₀ + k₁ * S') := by
      simp only [phaseZ]
      rw [hUc0, hUc1, hk₀, hk₁]
      have : ∑ j, D j * (liftZ (swk j).c0 + liftZ (swk j).c1 * S')
          = ∑ j, D j * liftZ (swk j).c0 + (∑ j, D j * liftZ (swk j).c1) * S' := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      rw [this]; ring
    rw [hph]
    have hj : ∀ j, D j * phaseZ S' (swk j) = D j * E j
        + (P : NegacyclicRing ℤ N) * S * (((ω ^ (j : ℕ) : ℕ) : NegacyclicRing ℤ N) * D j)
        + ((P * Q : ℕ) : NegacyclicRing ℤ N) * (D j * ks j) := by
      intro j; rw [hks j]; push_cast; ring
    simp only [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, hkv]
    push_cast
    ring
  -- rescaling `U` to `Q`
  obtain ⟨τ, kr, hτ, hτb⟩ := phaseZ_rescale (q := P * Q) (q' := Q) hS' U
  set u := rescale (P * Q) Q U with hu
  obtain ⟨a₀, ha₀⟩ := liftZ_add c.c0 u.c0
  have hks : keySwitch P ω β swk c = ⟨c.c0 + u.c0, u.c1⟩ := rfl
  set K : NegacyclicRing ℤ N := a₀ + kr + (k₀ + k₁ * S' + ∑ j, D j * ks j + S * kv) with hK
  set e : NegacyclicRing ℤ N := phaseZ S' (keySwitch P ω β swk c) - phaseZ S c
    - (Q : NegacyclicRing ℤ N) * K with he
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have Hc : ⟪(Q : ℝ) / ((P * Q : ℕ) : ℝ)⟫ = ⟪(P : ℝ)⁻¹⟫ := by
    congr 1; push_cast; field_simp
  have HP : ⟪(P : ℝ)⁻¹⟫ * (P : NegacyclicRing ℝ N) = 1 := by
    rw [← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)), ← map_mul, inv_mul_cancel₀ hP0,
      map_one]
  rw [Hc] at hτ
  -- the error, read in `ℝ`
  have hιe : ι e = ⟪(P : ℝ)⁻¹⟫ * ι (∑ j, D j * E j) + τ := by
    have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have g₀ := I ha₀; have g₁ := I hphU
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul] at g₀ g₁ hτ
    rw [he, hK, hks]
    simp only [phaseZ, map_sub, map_add, map_mul, map_natCast]
    simp only [phaseZ, map_add, map_mul] at hτ g₁
    linear_combination g₀ + hτ + ⟪(P : ℝ)⁻¹⟫ * g₁
      + (ι S * ι (liftZ c.c1) + Q * (ι k₀ + ι k₁ * ι S' + ι (∑ j, D j * ks j) + ι S * ι kv)) * HP
  refine ⟨e, K, fun i => ?_, by rw [he]; ring⟩
  have hc : ((coeff e i : ℤ) : ℝ) = coeff (ι e) i := by rw [coeff_map]; rfl
  rw [hc]
  refine (abs_coeff_le_canNormR _ i).trans ?_
  rw [hιe]
  refine (canNormR_add_le _ _).trans (add_le_add ?_ hτb)
  have hPi : 0 ≤ (P : ℝ)⁻¹ := by positivity
  rw [canNormR_smul, abs_of_nonneg hPi, canNormR_map]
  refine mul_le_mul_of_nonneg_left ?_ hPi
  calc canNorm (∑ j, D j * E j) ≤ ∑ j, canNorm (D j * E j) := by
        induction (Finset.univ : Finset (Fin β)) using Finset.induction_on with
        | empty => simp [canNorm]
        | insert j F hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact (canNorm_add_le _ _).trans (add_le_add le_rfl ih)
    _ ≤ ∑ _j : Fin β, N * ((ω : ℝ) - 1) * Be := by
        refine Finset.sum_le_sum fun j _ => (canNorm_mul_le _ _).trans ?_
        exact mul_le_mul (canNorm_digitsZ_le hω0 _ j) (hE j) (canNorm_nonneg _)
          (by have : (1 : ℝ) ≤ ω := by exact_mod_cast hω0
              nlinarith [Nat.cast_nonneg (α := ℝ) N])
    _ = β * (N * ((ω : ℝ) - 1)) * Be := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FheSchemes.CKKS
