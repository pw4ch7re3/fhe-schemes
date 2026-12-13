/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.RNS.HybridKeySwitch

/-!
# Generalized key switching below the top level: zero-padding ([HK20, §3.1, steps 2–5])

At level `ℓ < L` a ciphertext lives in `R_{Q_ℓ}`, `Q_ℓ = q₀⋯q_ℓ`, while the switching keys
`swk_j` of `KSGen(s₁, s₂, dnum)` were generated over `R_{P·Q_L}` with
`Q̂_j = ∏_{j' ≠ j} Q_{j'}` over all `dnum` blocks. [HK20, §3.1] then runs, with
`β = ⌈(ℓ+1)/α⌉` and `Q' = ∏_{i=ℓ+1}^{αβ−1} q_i` (the primes of the first `β` blocks above
`q_ℓ`):

* 2-1 (zero-padding): `d'^{(i)}_{2,j} = d₂^{(jα+i)}·[Q']_{q_{jα+i}}` for `jα + i ≤ ℓ`, `0` otherwise;
* 2-2: `d'^{(i)}_{2,j} ← d'^{(i)}_{2,j}·[Q̂_j⁻¹]_{q_{jα+i}}`;
* 3: `d̃_{2,j} = ModUp_{C'_j → D_β}(d'_{2,j})`, `D_β = C'_0 ∪ ⋯ ∪ C'_{β−1} ∪ {p_i}`;
* 4: the inner product `Σ_{j<β} d̃_{2,j}·evk_j` modulo the primes of `D_β`;
* 5: `ModDown_{D_β → C_ℓ}`, i.e. division by `P·Q'` ([CHKKS19, Alg. 2] with the dropped primes
  `{p_i} ∪ {q_{ℓ+1}, …, q_{αβ−1}}`).

Here the blocks `q` are the first `β` blocks `C'_0, …, C'_{β−1}` (`topMod q = Q_ℓ·Q'`), `R` is
the product of the remaining `dnum − β` blocks (so the key's `Q̂_j` is `qHat j · R`), the keys
are taken modulo `P·Q_ℓ·Q'` (the primes of `D_β`), and `r` lists the primes of `Q'`. On a
padded prime `q_i ∣ Q'` the residue `d₂·Q'·Q̂_j⁻¹` is `0` (`digitResL_eq_zero`), which is the
paper's zero-padding.

## Main results

* `sum_digitUpL` : `Σ_{j<β} Q̂_j·d̃_{2,j} ≡ Q'·d₂ (mod Q_ℓ·Q')`.
* `keySwitchL_spec` (worst case): `⟨KS_ℓ(d), (1, s)⟩ = d·s₁ + ε (mod Q_ℓ)` with
  `‖ε‖^can ≤ (P·Q')⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·((k + k')/2)·(1 + h)`, `k'` the number of
  padded primes.
* `multHybridL_valid` : `Mult_evk` at level `ℓ` maps valid encryptions of `m, m'` to a valid
  encryption of `m·m'`.

For `ℓ = L` (`Q' = 1`, `R = 1`, no padded primes) this is `Hybrid.keySwitch`.
-/

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function

variable {N : ℕ} [NeZero N]

local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

section Digits

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) (R Q' : ℕ)

/-- **Algorithm** (zero-padding and RNS-Decompose at level `ℓ`, [HK20, §3.1] steps 2-1, 2-2).
The residues `([c·Q'·Q̂_j⁻¹]_{q_i})_{i ∈ C'_j}` with the key's `Q̂_j = qHat j · R`. -/
def digitResL (j : Fin β) (c : ℤ) : ∀ i, ZMod (q j i) :=
  fun i => (c : ZMod (q j i)) * (Q' : ZMod (q j i)) *
    ((qHat (blockMod q) j * R : ℕ) : ZMod (q j i))⁻¹

/-- **Theorem** (zero-padding). On a padded prime `q_i ∣ Q'` the digit residue is `0`. -/
theorem digitResL_eq_zero (j : Fin β) (c : ℤ) (i : Fin (α j)) (hi : q j i ∣ Q') :
    digitResL q R Q' j c i = 0 := by
  rw [digitResL, (ZMod.natCast_eq_zero_iff _ _).2 hi, mul_zero, zero_mul]

/-- **Algorithm** (`ModUp_{C'_j → D_β}` of the digit, [HK20, §3.1] step 3). -/
def digitUpL (j : Fin β) (c : ℤ) : ℤ := convZ (q j) (digitResL q R Q' j c)

variable {q R Q'}

lemma dvd_topMod (j : Fin β) (i : Fin (α j)) : q j i ∣ topMod q :=
  (Finset.dvd_prod_of_mem _ (mem_univ i)).trans (Finset.dvd_prod_of_mem (blockMod q) (mem_univ j))

/-- **Theorem** ([HK20, Eq. (A.4)] at level `ℓ`). `d̃_j ≡ c·Q'·Q̂_j⁻¹ (mod Q_j)` and
`|d̃_j| ≤ (α_j/2)·Q_j`. -/
theorem digitUpL_spec (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hR : Nat.Coprime R (topMod q))
    (j : Fin β) (c : ℤ) :
    (blockMod q j : ℤ) ∣ ((qHat (blockMod q) j * R : ℕ) : ℤ) * digitUpL q R Q' j c - c * Q' ∧
      2 * |digitUpL q R Q' j c| ≤ α j * (blockMod q j : ℤ) := by
  refine ⟨?_, two_mul_abs_convZ_le (hq j) _⟩
  rw [blockMod, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime
    (fun i _ i' _ h => Nat.isCoprime_iff_coprime.2 (hcopq j h)) fun i _ => ?_
  have hc : Nat.Coprime (qHat (blockMod q) j * R) (q j i) :=
    Nat.Coprime.mul_left
      ((coprime_qHat hQcop j).coprime_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ i)))
      (hR.coprime_dvd_right (dvd_topMod j i))
  have hu := ZMod.coe_mul_inv_eq_one _ hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [digitUpL, convZ_cast (hcopq j), digitResL]
  push_cast at hu ⊢
  linear_combination (c : ZMod (q j i)) * (Q' : ZMod (q j i)) * hu

/-- **Theorem** (recombination at level `ℓ`). `Σ_{j<β} Q̂_j·d̃_j ≡ c·Q' (mod Q_ℓ·Q')`. -/
theorem sum_digitUpL (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hR : Nat.Coprime R (topMod q)) (c : ℤ) :
    (topMod q : ℤ) ∣ ∑ j, ((qHat (blockMod q) j * R : ℕ) : ℤ) * digitUpL q R Q' j c - c * Q' := by
  rw [topMod, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime
    (fun j _ j' _ h => Nat.isCoprime_iff_coprime.2 (hQcop h)) fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ j), add_sub_right_comm]
  refine dvd_add (digitUpL_spec hq hcopq hQcop hR j c).1 (Finset.dvd_sum fun j' hj' => ?_)
  refine Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 ?_) _
  exact (Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨(mem_erase.1 hj').1.symm, mem_univ _⟩)).mul_right _

end Digits

section Poly

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) (R Q' : ℕ) {k k' : ℕ} (p : Fin k → ℕ)
  (r : Fin k' → ℕ)

/-- **Algorithm** (the polynomial `d̃_{2,j}` of steps 2–3 at level `ℓ`). -/
noncomputable def decompUpL {Q : ℕ} (j : Fin β) (d : Rq Q N) : NegacyclicRing ℤ N :=
  ofCoeffs fun n => digitUpL q R Q' j (centered (coeff d n))

/-- **Algorithm** (step 4: `Σ_{j<β} d̃_{2,j}·swk_j` modulo the primes of `D_β`). -/
noncomputable def innerProdL {Q M : ℕ} (swk : Fin β → Ct M N) (d : Rq Q N) : Ct M N :=
  ⟨∑ j, (π M) (decompUpL q R Q' j d) * (swk j).c0, ∑ j, (π M) (decompUpL q R Q' j d) * (swk j).c1⟩

/-- **Algorithm** (key switching at level `ℓ`, [HK20, §3.1] steps 2–5): step 5 is
`ModDown_{D_β → C_ℓ}`, dropping the special primes `p` and the padded primes `r`. -/
noncomputable def keySwitchL {Q M : ℕ} (swk : Fin β → Ct M N) (d : Rq Q N) : Ct Q N :=
  ⟨(π Q) (modDownPoly (Fin.append p r) (innerProdL q R Q' swk d).c0),
    (π Q) (modDownPoly (Fin.append p r) (innerProdL q R Q' swk d).c1)⟩

/-- **Algorithm** (`Mult_evk` at level `ℓ`, [HK20, §3.1]). -/
noncomputable def multHybridL {Q M : ℕ} (evk : Fin β → Ct M N) (c c' : Ct Q N) : Ct Q N :=
  let u := keySwitchL q R Q' p r evk (c.c1 * c'.c1)
  ⟨c.c0 * c'.c0 + u.c0, c.c1 * c'.c0 + c'.c1 * c.c0 + u.c1⟩

variable {q R Q'}

theorem sum_decompUpL (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hR : Nat.Coprime R (topMod q)) {Q : ℕ}
    (d : Rq Q N) :
    ∃ K, ∑ j, ((qHat (blockMod q) j * R : ℕ) : NegacyclicRing ℤ N) * decompUpL q R Q' j d
      = (Q' : NegacyclicRing ℤ N) * liftZ d + (topMod q : NegacyclicRing ℤ N) * K := by
  refine ⟨ofCoeffs fun n => (∑ j, ((qHat (blockMod q) j * R : ℕ) : ℤ) *
    digitUpL q R Q' j (centered (coeff d n)) - centered (coeff d n) * Q') / topMod q,
    ext_coeff fun n => ?_⟩
  have hd := sum_digitUpL (Q' := Q') hq hcopq hQcop hR (centered (coeff d n))
  rw [map_sum, Finset.sum_apply, map_add, Pi.add_apply, coeff_natCast_mul, coeff_natCast_mul,
    coeff_ofCoeffs, coeff_liftZ, Int.mul_ediv_cancel' hd]
  simp only [coeff_natCast_mul, decompUpL, coeff_ofCoeffs]
  ring

theorem phaseZ_innerProdL {Q M : ℕ} [Fact (1 < M)] (S : NegacyclicRing ℤ N)
    (swk : Fin β → Ct M N) (d : Rq Q N) :
    ∃ K, liftZ (innerProdL q R Q' swk d).c0 + liftZ (innerProdL q R Q' swk d).c1 * S
      = ∑ j, decompUpL q R Q' j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)
        + (M : NegacyclicRing ℤ N) * K := by
  obtain ⟨K, hK⟩ := IntLift.exists_eq_natCast_mul (q := M)
    (liftZ (innerProdL q R Q' swk d).c0 + liftZ (innerProdL q R Q' swk d).c1 * S
      - ∑ j, decompUpL q R Q' j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)) (by
    simp only [map_sub, map_add, map_mul, map_sum, map_liftZ, innerProdL]
    rw [sub_eq_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring)
  exact ⟨K, by linear_combination hK⟩

theorem canNorm_decompUpL_le (hq : ∀ j i, 0 < q j i) {Q : ℕ} (j : Fin β) (d : Rq Q N) :
    canNorm (decompUpL q R Q' j d) ≤ N * (α j * (blockMod q j : ℝ) / 2) :=
  canNorm_ofCoeffs_le_of fun n => by exact_mod_cast two_mul_abs_convZ_le (hq j) _

end Poly

section Spec

variable {β : ℕ} {α : Fin β → ℕ} {q : ∀ j, Fin (α j) → ℕ} {R Q' : ℕ} {k k' : ℕ}
  {p : Fin k → ℕ} {r : Fin k' → ℕ}

/-- **Theorem** (key switching at level `ℓ < L`, [HK20, §3.1] steps 2–5, worst case). With
`swk_j = KSGen(s₁, s)` (the key's `Q̂_j` is `qHat j · R`), reduced to the primes of `D_β`
(modulus `P·Q_ℓ·Q'`), and `‖e'_j‖^can ≤ B_e`: `⟨KS_ℓ(d), (1, S)⟩ ≡ [d]_{Q_ℓ}·S₁ + ε (mod Q_ℓ)`
with `‖ε‖^can ≤ (P·Q')⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·((k + k')/2)·(1 + h)`. -/
theorem keySwitchL_spec {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * (Q * Q'))]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q * Q')
    (hR : Nat.Coprime R (topMod q))
    (hp : ∀ i, 0 < Fin.append p r i) (hcopp : Pairwise (Nat.Coprime on Fin.append p r))
    (hP : ∏ i, p i = P) (hQ' : ∏ i, r i = Q')
    {S S₁ : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * (Q * Q')) N)
    (d : Rq Q N) :
    ∃ ε K, ι (phaseZ S (keySwitchL q R Q' p r (fun j => ksGen P (qHat (blockMod q) j * R)
          ((π (P * (Q * Q'))) S₁) ((π (P * (Q * Q'))) S) (a j) ((π (P * (Q * Q'))) (E j))) d))
        = ι (liftZ d) * ι S₁ + ε + (Q : NegacyclicRing ℝ N) * ι K ∧
      canNormR ε ≤ ((P * Q' : ℕ) : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be
        + N * ((k + k' : ℕ) / 2) * (1 + h) := by
  set swk : Fin β → Ct (P * (Q * Q')) N := fun j => ksGen P (qHat (blockMod q) j * R)
    ((π (P * (Q * Q'))) S₁) ((π (P * (Q * Q'))) S) (a j) ((π (P * (Q * Q'))) (E j)) with hswk
  have hφ := fun j => phaseZ_ksGen (M := P * (Q * Q')) P (qHat (blockMod q) j * R) (S := S) (S₁ := S₁)
    (E := E j) (a j)
  choose Kφ hKφ using hφ
  set u := fun j => decompUpL q R Q' j d with hu
  set X := innerProdL q R Q' swk d with hX
  obtain ⟨K5, hK5⟩ := phaseZ_innerProdL (q := q) (R := R) (Q' := Q') S swk d
  obtain ⟨K2, hK2⟩ := sum_decompUpL (Q' := Q') hq hcopq hQcop hR d
  rw [hQ] at hK2
  have hbig : liftZ X.c0 + liftZ X.c1 * S
      = ((P * Q' : ℕ) : NegacyclicRing ℤ N) * (S₁ * liftZ d
          + (Q : NegacyclicRing ℤ N) * (S₁ * K2 + K5 + ∑ j, u j * Kφ j))
        + ∑ j, u j * E j := by
    rw [hK5]
    have hs : ∑ j, decompUpL q R Q' j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)
        = ∑ j, ((P : NegacyclicRing ℤ N) * S₁ *
            (((qHat (blockMod q) j * R : ℕ) : NegacyclicRing ℤ N) * u j)
          + u j * E j + ((P * (Q * Q') : ℕ) : NegacyclicRing ℤ N) * (u j * Kφ j)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hKφ j]; simp only [hu]; push_cast; ring
    rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hK2]
    push_cast
    ring
  have hPQ : ∏ i, Fin.append p r i = P * Q' := by rw [Fin.prod_univ_add]; simp [hP, hQ']
  set M0 := modDownPoly (Fin.append p r) X.c0 with hM0d
  set M1 := modDownPoly (Fin.append p r) X.c1 with hM1d
  set A0 := modDownErr (Fin.append p r) X.c0 with hA0d
  set A1 := modDownErr (Fin.append p r) X.c1 with hA1d
  have hM0 := modDownPoly_spec hcopp hp X.c0
  have hM1 := modDownPoly_spec hcopp hp X.c1
  rw [hPQ] at hM0 hM1
  obtain ⟨k0, hk0⟩ := liftZ_map (q := Q) M0
  obtain ⟨k1, hk1⟩ := liftZ_map (q := Q) M1
  have hP0 : ((P * Q' : ℕ) : ℝ) ≠ 0 := by
    have : 0 < P * Q' := hPQ ▸ Finset.prod_pos fun i _ => hp i
    exact_mod_cast this.ne'
  have HP : ⟪((P * Q' : ℕ) : ℝ)⁻¹⟫ * ((P * Q' : ℕ) : NegacyclicRing ℝ N) = 1 := by
    rw [← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)), ← map_mul, inv_mul_cancel₀ hP0,
      map_one]
  refine ⟨⟪((P * Q' : ℕ) : ℝ)⁻¹⟫ * (ι (∑ j, u j * E j) - ι A0 - ι A1 * ι S),
    k0 + k1 * S + (S₁ * K2 + K5 + ∑ j, u j * Kφ j), ?_, ?_⟩
  · have hks : keySwitchL q R Q' p r swk d = ⟨(π Q) M0, (π Q) M1⟩ := rfl
    rw [hks]
    simp only [phaseZ]
    rw [hk0, hk1]
    have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have e0 := I hM0; have e1 := I hM1; have eb := I hbig
    simp only [map_add, map_mul, map_sub, map_natCast, map_sum] at e0 e1 eb ⊢
    linear_combination ⟪((P * Q' : ℕ) : ℝ)⁻¹⟫ * (e0 + ι S * e1 + eb)
      - (ι M0 + ι M1 * ι S - ι S₁ * ι (liftZ d)
        - (Q : NegacyclicRing ℝ N) * (ι S₁ * ι K2 + ι K5 + ∑ j, ι (u j) * ι (Kφ j))) * HP
  · have hPi : 0 ≤ ((P * Q' : ℕ) : ℝ)⁻¹ := by positivity
    have hE' : canNorm (∑ j, u j * E j) ≤ ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be :=
      (canNorm_sum_mul_le _ _ _).trans (Finset.sum_le_sum fun j _ =>
        mul_le_mul (canNorm_decompUpL_le hq j d) (hE j) (canNorm_nonneg _) (by positivity))
    have hPc : ((∏ i, Fin.append p r i : ℕ) : ℝ) = ((P * Q' : ℕ) : ℝ) := by rw [hPQ]
    have hA0 := canNorm_modDownErr_le hcopp hp X.c0
    have hA1 := canNorm_modDownErr_le hcopp hp X.c1
    rw [hPc] at hA0 hA1
    have hS' : canNormR (ι S) ≤ h := by rwa [canNormR_ι]
    have hA1S : canNormR (ι A1 * ι S)
        ≤ N * ((k + k' : ℕ) * ((P * Q' : ℕ) : ℝ) / 2) * h := by
      refine (canNormR_mul_le _ _).trans ?_
      rw [canNormR_ι]
      exact mul_le_mul hA1 hS' (canNormR_nonneg _) (by positivity)
    have hZ : canNormR (ι (∑ j, u j * E j) - ι A0 - ι A1 * ι S)
        ≤ ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be
          + N * ((k + k' : ℕ) * ((P * Q' : ℕ) : ℝ) / 2)
          + N * ((k + k' : ℕ) * ((P * Q' : ℕ) : ℝ) / 2) * h := by
      refine (canNormR_sub_le _ _).trans (add_le_add ((canNormR_sub_le _ _).trans
        (add_le_add ?_ ?_)) hA1S)
      · rw [canNormR_ι]; exact hE'
      · rw [canNormR_ι]; exact hA0
    rw [canNormR_smul, abs_of_nonneg hPi]
    refine (mul_le_mul_of_nonneg_left hZ hPi).trans (le_of_eq ?_)
    generalize ∑ j, (N : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be = T
    field_simp
    ring

theorem multHybridL_eq {Q M : ℕ} (evk : Fin β → Ct M N) (c c' : Ct Q N) :
    multHybridL q R Q' p r evk c c'
      = ⟨c.c0 * c'.c0 + (keySwitchL q R Q' p r evk (c.c1 * c'.c1)).c0,
        c.c1 * c'.c0 + c'.c1 * c.c0 + (keySwitchL q R Q' p r evk (c.c1 * c'.c1)).c1⟩ := rfl

/-- **Theorem** (homomorphic multiplication at level `ℓ`, [HK20, §3.1], worst case). With
`evk_j = KSGen(s², s)` reduced to the primes of `D_β`, `Mult_evk(c, c')` at level `ℓ` is a
valid encryption of `m·m'` with noise `ν·B' + ν'·B + B·B' + B_ks`,
`B_ks = (P·Q')⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·((k + k')/2)·(1 + h)`. -/
theorem multHybridL_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * (Q * Q'))]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q * Q')
    (hR : Nat.Coprime R (topMod q))
    (hp : ∀ i, 0 < Fin.append p r i) (hcopp : Pairwise (Nat.Coprime on Fin.append p r))
    (hP : ∏ i, p i = P) (hQ' : ∏ i, r i = Q')
    {S : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * (Q * Q')) N)
    {c c' : Ct Q N} {m m' : NegacyclicRing ℝ N} {ν ν' B B' : ℝ}
    (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (multHybridL q R Q' p r (fun j => ksGen P (qHat (blockMod q) j * R)
          ((π (P * (Q * Q'))) (S ^ 2)) ((π (P * (Q * Q'))) S) (a j)
          ((π (P * (Q * Q'))) (E j))) c c')
      (m * m') (ν * ν') (ν * B' + ν' * B + B * B'
        + (((P * Q' : ℕ) : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be
          + N * ((k + k' : ℕ) / 2) * (1 + h))) := by
  obtain ⟨ε, K, hu, hε⟩ := keySwitchL_spec (q := q) (R := R) (p := p) (r := r) hq hcopq hQcop
    hQ hR hp hcopp hP hQ' (S₁ := S ^ 2) hS hE a (c.c1 * c'.c1)
  rw [show ι (S ^ 2) = ι S ^ 2 from map_pow _ _ _] at hu
  rw [multHybridL_eq]
  exact valid_tensor_relin hu hε hc hc'

end Spec

end FheSchemes.CKKS.Hybrid
